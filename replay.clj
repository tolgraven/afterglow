(require '[afterglow.control.devices.push-2 :as push]
         '[afterglow.control.model :as control]
         '[afterglow.control.parameter-edit :as edit]
         '[afterglow.control.resolution :as resolution]
         '[tolglow.compiler :as compiler]
         '[tolglow.show :as show]
         '[tolglow.showcase :as showcase])

(defn check! [expected observed subject]
  (when-not (= expected observed)
    (throw (ex-info "Capture comparison failed" {:subject subject :expected expected :observed observed}))))

(def discrepancies (atom []))

(defn expect! [expected observed subject]
  (when-not (= expected observed)
    (swap! discrepancies conj {:subject subject :expected expected :observed observed})))

(defn accepted! [rt time cmd]
  (let [reply (show/submit! rt cmd)]
    (show/tick! rt time)
    (let [ack (deref reply 5000 {:status :timeout})]
      (check! :accepted (:status ack) {:command cmd :ack ack})
      ack)))

(defn channel-bytes [universes {:keys [universe address]} offsets]
  (let [^bytes bytes (get universes universe)]
    (mapv #(bit-and 255 (aget bytes (- (+ address %) 2))) offsets)))

(defn param [key] {:op :param :key key})

(defn start-model [effect]
  (control/new-show
   {:show-id :capture-211
    :transport {:playing? false :beat 0.0 :bpm 120.0}
    :registry {:effects {:probe effect}
               :cues {:probe {:id :probe :version 1 :effect-id :probe}}}
    :rig {:fixtures [{:id :coarse :universe 1 :address 1 :channels {:dimmer 1}}
                     {:id :fine :universe 1 :address 2 :channels {:dimmer [1 2] :red [3 4] :green 5}}]}}))

(defn haze-model [effect]
  (-> (showcase/model)
      (assoc-in [:transport :playing?] false)
      (assoc-in [:registry :effects :haze] effect)
      (assoc-in [:registry :versions [:effects :haze (:version effect)]] effect)))

(defn push-turn [model id cue parameter]
  (let [profile (push/profile {})
        definition (get-in model [:instances id :definition])
        index (.indexOf (vec (edit/ordered-parameters definition)) parameter)
        selected (assoc (:initial-state profile) :ready? true :selected-instance id :selected-cue cue)
        turn (fn [state cc raw]
               ((:input profile) state {:type :control-change :controller cc :raw-value raw} model {}))
        shift (:state (turn selected 49 127))
        cmd (first (:commands (turn shift (+ 71 index) 1)))]
    (check! parameter (:param cmd) cmd)
    cmd))

(defn probe [{:keys [definition cue channels initial target-ids param-key extra-parameter]}]
  (let [plan (compiler/compile-plan definition)
        model (if (= cue :haze) (haze-model definition) (start-model definition))
        fixtures (into {} (map (juxt :id identity)) (get-in model [:rig :fixtures]))
        select-bytes (fn [universes] (into {} (map (fn [[fixture offsets]] [fixture (channel-bytes universes (fixtures fixture) offsets)])) channels))
        capture (atom nil)
        rt (show/create-runtime {:model model :workspace-options nil :recovery false
                                 :physical-now-ms (constantly 0) :workers 1
                                 :sink {:send! (fn [universes _]
                                                 (reset! capture (select-bytes universes)))}})
        read-words (fn []
                     (let [state @(:state rt) rendered (select-bytes (get-in state [:output :universes]))]
                       (check! rendered @capture {:capture :sink-vs-render :status (:status state)})
                       @capture))]
    (try
      (let [id (:instance-id (accepted! rt 0 {:op :cue/launch :cue-id cue
                                              :launch (cond-> {:mode :persistent :params {param-key initial}}
                                                        target-ids (assoc :targets target-ids))}))
            initial-model (:model @(:state rt))
            instance (get-in initial-model [:instances id])
            width (fn [parameter]
                    (resolution/parameter-bits (vals fixtures) (:definition instance) parameter (:targets instance)))
            value (fn [parameter] (get-in @(:state rt) [:model :instances id :params parameter]))
            before (read-words)
            command (push-turn initial-model id cue param-key)
            _ (accepted! rt 1 command)
            after (read-words)
            edited (value param-key)
            _ (when extra-parameter
                (accepted! rt 2 {:op :param/nudge :instance-id id :param extra-parameter :detents 1 :fine? true}))
            others (when extra-parameter {:parameter extra-parameter :bits (width extra-parameter)
                                          :stored (value extra-parameter) :bytes (read-words)})
            typed 0.123456789
            _ (accepted! rt 3 {:op :param/set :instance-id id :param param-key :value typed})
            _ (check! typed (value param-key) :raw-parameter-storage)]
        {:outputs (mapv #(select-keys % [:attribute :expression]) (:outputs plan))
         :bits (width param-key)
         :targets (:targets instance)
         :step (- edited initial)
         :before before :after after :replaced others :stored (value param-key)})
      (finally (show/stop! rt)))))

(defn block [target] {[:outputs target] {:base (param :level) :stages []}})

(defn definition [outputs target]
  {:id :probe :version 1
   :params {:level {:type :number :default 0.5 :bounds [0 1]}
            :unrouted {:type :number :default 0.4 :bounds [0 1]}}
   :outputs outputs
   :blocks (block target)})

(defn expect-step! [bits observation]
  (let [step (case bits 8 (/ 1.0 255) 16 (/ 1.0 65535) nil 0.001)]
    (when-not (< (Math/abs (- (:step observation) step)) 1.0e-13)
      (swap! discrepancies conj {:subject :step :bits bits :expected step :observation observation}))))

(defn compare! [label baseline? job configured-bits baseline-bits expected-before expected-after baseline-after]
  (let [observation (probe job)
        bits (if baseline? baseline-bits configured-bits)]
    (prn (assoc observation :case label))
    (flush)
    (expect! bits (:bits observation) [label :bits])
    (expect-step! bits observation)
    (expect! expected-before (:before observation) [label :before])
    (expect! (if baseline? baseline-after expected-after) (:after observation) [label :after])
    observation))

(defn run [baseline?]
  (let [haze (get-in (showcase/model) [:registry :effects :haze])
        zero {:op :const :value 0.0}
        original {:cue :haze :param-key :level :channels {:hazer-1 [1]} :initial (/ 127.0 255)}]
    (doseq [[label suffix] [[:ship-named :fog] [:ship-indexed 0]]]
      (let [job (assoc original :definition (assoc haze :outputs [{:attribute :fog :value zero}] :blocks (block suffix)))
            bits (if (= suffix 0) nil 8)]
        (compare! label baseline? job 8 bits {:hazer-1 [127]} {:hazer-1 [128]}
                  {:hazer-1 [(if (= suffix 0) 127 128)]}))))
  (let [zero {:op :const :value 0.0}
        base-job {:cue :probe :param-key :level :initial (/ 127.0 255)
                  :channels {:coarse [1] :fine [1 2 3 4]}}
        ordered [{:attribute :red :targets [:fine] :value zero}
                 {:attribute :dimmer :targets [:coarse] :value (param :unrouted)}]
        before {:coarse [127] :fine [255 255 0 0]}
        after {:coarse [128] :fine [255 255 0 0]}]
    (doseq [[label target] [[:ordered-named :dimmer] [:ordered-indexed 1]]]
      (let [named? (keyword? target)
            observation (compare! label baseline?
                                  (assoc base-job :definition (definition ordered target) :extra-parameter :unrouted)
                                  8 (when named? 8) before after (if named? after before))
            replaced (:replaced observation)]
        (expect! (if baseline? 8 nil) (:bits replaced) [label :replaced-bits])
        (expect! (:after observation) (:bytes replaced) [label :replaced-bytes])
        (expect! :dimmer (get-in observation [:outputs 1 :attribute]) [label :attribute])
        (expect! (assoc (param :level) :type :number) (get-in observation [:outputs 1 :expression]) [label :compiled])
        (expect-step! (if baseline? 8 nil) {:step (- (:stored replaced) 0.4)}))))
  (let [outputs [{:attribute :dimmer :targets [:coarse] :value (param :unrouted)}]
        job {:cue :probe :param-key :level :initial (/ 127.0 255)
             :channels {:coarse [1]} :extra-parameter :unrouted}
        stage {:block :lfo/saw :mode :replace :inputs {:phase (param :level)}}]
    (doseq [target [:dimmer 0] amount [nil 1.0]]
      (let [label [:replace-dry target amount]
            d (assoc (definition outputs target)
                     :blocks {[:outputs target] {:stages [(cond-> stage amount (assoc :amount amount))]}})
            named? (keyword? target)
            observation (compare! label baseline? (assoc job :definition d) 8 (when named? 8)
                                  {:coarse [127]} {:coarse [128]} {:coarse [(if named? 128 127)]})
            replaced (:replaced observation)]
        (expect! (if baseline? 8 nil) (:bits replaced) [label :replaced-bits])
        (expect! (:after observation) (:bytes replaced) [label :replaced-bytes])
        (expect-step! (if baseline? 8 nil) {:step (- (:stored replaced) 0.4)}))))
  (let [zero {:op :const :value 0.0}
        outputs [{:attribute :red :targets [:fine] :value zero}
                 {:attribute :dimmer :targets [:coarse] :value (param :level)}]
        job {:cue :probe :param-key :level :initial (/ 127.0 255)
             :channels {:coarse [1] :fine [1 2 3 4]}}
        before {:coarse [127] :fine [255 255 0 0]}
        after {:coarse [128] :fine [255 255 0 0]}]
    (doseq [kind [:unused-default :unused-coordinate]]
      (let [coordinate? (= kind :unused-coordinate)
            stage (cond-> {:block :constant}
                    coordinate? (assoc :coordinates [0.0 0.0 (param :level)]))
            template {:name "Constant"
                      :mode :replace
                      :inputs (cond-> {:active 0.0} (not coordinate?) (assoc :unused (param :level)))
                      :expression {:op :input :key :active}}
            d (assoc (definition outputs :red)
                     :prefabs {:constant template}
                     :blocks {[:outputs :red] {:stages [stage]}})
            observation (compare! kind baseline? (assoc job :definition d) 8 (if coordinate? 16 8)
                                  before after (if coordinate? before after))]
        (expect! zero (get-in observation [:outputs 0 :expression]) [kind :compiled-red]))))
  (let [zero {:op :const :value 0.0}
        job {:cue :probe :param-key :level :initial (/ 255.0 65535)
             :channels {:coarse [1] :fine [1 2]}}
        before {:coarse [1] :fine [0 255]}
        after {:coarse [1] :fine [1 0]}
        baseline-indexed-after {:coarse [1] :fine [1 65]}]
    (doseq [[label outputs target-id]
            [[:map-named (array-map :green zero :dimmer zero) :dimmer]
             [:map-indexed-reverse-insertion (array-map :green zero :dimmer zero) 0]
             [:map-indexed-sorted-insertion (array-map :dimmer zero :green zero) 0]]]
      (let [observation (compare! label baseline? (assoc job :definition (definition outputs target-id))
                                  16 (when (keyword? target-id) 16)
                                  before after (if (keyword? target-id) after baseline-indexed-after))]
        (expect! :dimmer (get-in observation [:outputs 0 :attribute]) [label :attribute])
        (expect! (assoc (param :level) :type :number) (get-in observation [:outputs 0 :expression]) [label :compiled])))
    (doseq [[label target-id] [[:mixed-named :dimmer] [:mixed-indexed 0]]]
      (let [outputs [{:attribute :dimmer :value zero}]
            d (assoc (definition outputs target-id) :targets [:coarse :fine])
            indexed? (integer? target-id)]
        (compare! label baseline? (assoc job :definition d) 16 (when-not indexed? 16)
                  before after (if indexed? baseline-indexed-after after))
        (compare! [label :instance-fine-only] baseline? (assoc job :definition d :target-ids [:fine])
                  16 (when-not indexed? 16)
                  (assoc before :coarse [0]) (assoc after :coarse [0])
                  (assoc (if indexed? baseline-indexed-after after) :coarse [0]))
        (compare! [label :instance-coarse-only] baseline?
                  (assoc job :definition d :target-ids [:coarse] :initial (/ 127.0 255))
                  8 (when-not indexed? 8) {:coarse [127] :fine [255 255]} {:coarse [128] :fine [255 255]}
                  {:coarse [(if indexed? 127 128)] :fine [255 255]})))))

(try
  (run (= "baseline" (first *command-line-args*)))
  (doseq [failure @discrepancies] (prn {:discrepancy failure}))
  (check! [] @discrepancies :replay-comparisons)
  (prn {:result :passed})
  (finally (shutdown-agents)))
