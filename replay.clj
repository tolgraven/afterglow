(require '[afterglow.control.devices.push-2 :as push]
         '[afterglow.control.model :as control]
         '[afterglow.control.parameter-edit :as edit]
         '[clojure.data.json :as json]
         '[tolglow.authoring.parameter-controls :as controls]
         '[tolglow.show :as show]
         '[tolglow.studio.parameter-precision :as precision])

(def initial (/ 127.0 255.0))
(def fixture {:id :combo :address 1 :universe 1 :channels {:fog 1 :pan [2 3]}})
(def schema {:type :number :default 0.0 :bounds [0 1]})
(def level {:op :param :key :level})

(defn check! [expected actual subject]
  (when-not (= expected actual)
    (throw (ex-info "Replay comparison failed" {:subject subject :expected expected :actual actual}))))

(defn fixture-effect [kind mode output-path]
  (let [nested {:op (if (= kind :params) :param :varying) :key :bridge}
        stage {:block :lfo/sine :mode mode :inputs {:phase 0.0}}]
    (cond-> {:id :probe :version 1 :params {:level schema :bridge schema}
             :outputs {:fog level :pan 0.5}}
      mode (assoc :outputs {:fog level :pan nested}
                  :blocks {[kind :bridge] {:base level :stages [stage]}})
      (and mode output-path)
      (-> (assoc-in [:outputs :pan] 0.0)
          (assoc-in [:blocks output-path] {:base nested :stages []})))))

(defn accepted! [runtime time command]
  (let [response (show/submit! runtime command)]
    (show/tick! runtime time)
    (let [ack (deref response 5000 {:status :timeout})]
      (check! :accepted (:status ack) {:command command :receipt ack})
      ack)))

(defn push-shift-turn [model instance-id]
  (let [profile (push/profile {})
        definition (get-in model [:instances instance-id :definition])
        index (.indexOf (edit/ordered-parameters definition) :level)
        selected (assoc (:initial-state profile) :ready? true
                        :selected-instance instance-id :selected-cue :probe)
        input (fn [state controller value]
                ((:input profile) state {:type :control-change :controller controller :raw-value value} model {}))
        shifted (:state (input selected 49 127))
        command (first (:commands (input shifted (+ 71 index) 1)))]
    (check! :level (:param command) :encoder-destination)
    command))

(defn bytes [universes]
  (let [buffer ^bytes (get universes 1)]
    (mapv #(bit-and 255 (aget buffer %)) [0 1 2])))

(defn probe [kind mode output-path]
  (let [definition (fixture-effect kind mode output-path)
        model (control/new-show {:show-id :nested-precision-replay
                                 :transport {:playing? false :beat 0.0 :bpm 120.0}
                                 :registry {:effects {:probe definition}
                                            :cues {:probe {:id :probe :version 1 :effect-id :probe}}}
                                 :rig {:fixtures [fixture]}})
        capture (atom nil)
        runtime (show/create-runtime {:model model :workers 1 :workspace-options nil :recovery false
                                      :physical-now-ms (constantly 0)
                                      :sink {:send! (fn [universes _] (reset! capture (bytes universes)))}})
        read-capture (fn []
                       (check! (bytes (get-in @(:state runtime) [:output :universes])) @capture
                               :committed-versus-sink-bytes)
                       @capture)]
    (try
      (let [id (:instance-id (accepted! runtime 0 {:op :cue/launch :cue-id :probe
                                                   :launch {:mode :persistent :params {:level initial}}}))
            model (:model @(:state runtime))
            instance (get-in model [:instances id])
            request [(:definition instance) (:targets instance)]
            control-schema (get-in (precision/model-definitions (atom nil) model) [request :params :level])
            before (read-capture)
            _ (accepted! runtime 1 (push-shift-turn model id))
            after (read-capture)
            value (get-in @(:state runtime) [:model :instances id :params :level])]
        {:binding (name kind) :mode (name (or mode :direct))
         :output (cond (nil? output-path) "ordinary" (integer? (second output-path)) "indexed" :else "named")
         :bits (:dmx-bits control-schema) :decimals (controls/decimal-places control-schema) :step (- value initial)
         :before before :after after})
      (finally (show/stop! runtime)))))

(let [[mode tolg-revision afterglow-revision] *command-line-args*
      baseline? (= "baseline" mode)
      checks (concat
              (for [kind [:params :varyings]] [kind nil nil])
              (for [kind [:params :varyings] output [nil [:outputs :pan] [:outputs 1]]
                    mode [:replace :add]]
                [kind mode output]))]
  (try
    (println (json/write-str {:case "pair" :tolglow tolg-revision :afterglow afterglow-revision :mode mode}))
    (doseq [[kind mode output] checks]
      (let [{:keys [bits step before after] :as result} (probe kind mode output)
            expected (if (or (= :add mode) (and baseline? (= :replace mode))) 16 8)
            baseline-bytes (if (= :add mode) [127 255 127] [127 128 0])
            after-bytes (cond (= :add mode) [127 255 128] (= expected 8) [128 128 0] :else [127 128 0])]
        (check! expected bits [kind mode output :precision])
        (check! baseline-bytes before [kind mode output :before])
        (check! after-bytes after [kind mode output :after])
        (when-not (< (Math/abs (- step (/ 1.0 (if (= expected 8) 255 65535)))) 1.0e-13)
          (throw (ex-info "Unexpected owner fine step" result)))
        (println (json/write-str result))))
    (println (json/write-str {:case "result" :passed (count checks)}))
    (finally (shutdown-agents))))
