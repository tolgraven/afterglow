(ns afterglow.runtime.engine-test
  (:require [afterglow.runtime.engine :as engine]
            [afterglow.runtime.reuse :as reuse]
            [afterglow.runtime.executor :as executor]
            [afterglow.control.model :as control]
            [afterglow.control.instance-order :as instance-order]
            [clojure.test :refer [deftest is testing]]))

(def definition
  {:id :pulse :version 1 :params {:level {:type :number :default 0.5}}})

(defn instance
  [id & overrides]
  (merge {:id id :cue-id :pulse :effect-id :pulse :effect-version 1
          :definition definition :params {:level 0.75} :state {:frames 0}
          :started-at-ms 0 :priority 0 :order 0 :phase :running
          :reload-policy :pinned :release-duration-ms 0}
         (apply hash-map overrides)))

(defn model
  [& instances]
  {:show-id "test-show" :epoch 3 :revision 7 :time-ms 0
   :registry {:effects {:pulse definition} :cues {} :fixtures {}}
   :instances (into {} (map (juxt :id identity) instances))
   :variables {:global 1} :master 1.0 :blackout? false
   :transport {:bpm 120 :playing? true}})

(defn compiler
  [definition]
  (fn [context]
    (let [instance (:instance context)
          time-ms (get-in context [:frame :time-ms])
          release (if (= :releasing (:phase instance))
                    (- 1.0 (/ (- time-ms (:release-at-ms instance))
                              (:release-duration-ms instance)))
                    1.0)]
      (-> context
          (update-in [:state :frames] (fnil inc 0))
          (update :assignments conj {:target-id :pixel :attribute :dimmer
                                     :value (* release (get-in instance [:params :level]))
                                     :definition-version (:version definition)
                                     :source (:id instance) :blend :replace})))))

(defn musical-show []
  (control/new-show
   {:registry {:effects {:music {:id :music :version 1 :params {}
                                :duration {:bars 1} :release-duration {:beats 1/2}}}
               :cues {:music {:id :music :version 1 :effect-id :music}}}}))

(defn control! [show payload]
  (let [result (control/apply-command show (merge {:command-id (str (:revision show))
                                                  :show-id (:show-id show) :epoch (:epoch show)
                                                  :time-ms (:time-ms show) :source {:adapter :test}}
                                                 payload))]
    (is (= :accepted (get-in result [:ack :status])))
    (:model result)))

(defn at-beat [show milliseconds beat]
  (engine/advance (assoc-in show [:transport :beat] beat) {:time-ms milliseconds}
                  (fn [_] #(update % :intents conj {:seen-phase (get-in % [:instance :phase])}))))

(deftest musical-one-shots-and-fractional-release-follow-beats-through-tempo-and-pause
  (let [launched (control! (musical-show) {:op :cue/launch :cue-id :music :launch {:mode :one-shot}})
        first-frame (at-beat launched 500 1)
        paused (at-beat (assoc-in (:model first-frame) [:transport :playing?] false) 6000 1)
        running (at-beat (update (:model paused) :transport assoc :bpm 60 :playing? true) 8000 3.75)
        release (at-beat (:model running) 8500 4.25)
        instance (first (vals (get-in release [:model :instances])))
        done (at-beat (:model release) 9000 4.5)]
    (is (= :running (-> paused :intents first :seen-phase)))
    (is (= :running (-> running :intents first :seen-phase)))
    (is (= :releasing (:phase instance)))
    (is (== 4 (:release-at-beat instance)) "Late frames retain the exact beat boundary")
    (is (= 8250.0 (:release-at-ms instance)))
    (is (== 4 (get-in instance [:release-timer :started-at])))
    (is (empty? (get-in done [:model :instances])))))

(deftest musical-meter-is-captured-and-restart-resets-the-beat-anchor
  (let [initial (-> (musical-show)
                    (assoc-in [:transport :meter] {:beats-per-bar 3 :bars-per-phrase 2}))
        launched (control! initial {:op :cue/launch :cue-id :music
                                     :launch {:mode :one-shot :reload-policy :restart}})
        id (first (keys (:instances launched)))
        _ (is (= 3 (get-in launched [:instances id :duration-timer :duration :value])))
        new-version (-> launched
                        (assoc-in [:transport :meter] {:beats-per-bar 7 :bars-per-phrase 4})
                        (assoc-in [:registry :effects :music :version] 2))
        reloaded (at-beat new-version 1000 2)
        instance (get-in reloaded [:model :instances id])
        ended (control! (:model reloaded) {:op :instance/end :instance-id id})
        done (at-beat ended 1100 2.5)]
    (is (= 2 (:started-at-beat instance)))
    (is (= 2 (get-in instance [:duration-timer :started-at])))
    (is (= 3 (get-in instance [:duration-timer :duration :value])))
    (is (= 2 (get-in ended [:instances id :release-at-beat])))
    (is (empty? (get-in done [:model :instances])))))

(deftest captured-definitions-and-current-params
  (let [show (-> (model (instance "a"))
                 (assoc-in [:registry :effects :pulse :version] 2)
                 (assoc-in [:instances "a" :params :level] 0.4))
        result (engine/advance show {:epoch 3 :time-ms 20} compiler)]
    (is (= 1 (-> result :assignments first :definition-version)))
    (is (= 0.4 (-> result :assignments first :value)))
    (is (= {:frames 1} (get-in result [:model :instances "a" :state])))
    (is (= 1 (get-in result [:model :frame-number])))
    (is (= 7 (get-in result [:model :revision])))
    (is (= 20 (get-in result [:model :last-frame-time-ms])))
    (is (= {:frames 0} (get-in show [:instances "a" :state])))
    (is (= result (engine/advance show {:epoch 3 :time-ms 20} compiler)))))

(deftest explicit-snapshot-and-elapsed-frame-time
  (let [show (assoc (model (instance "a")) :time-ms 15 :last-frame-time-ms 10)
        result (engine/advance show {:time-ms 20 :variables {:wrong true}}
                               (fn [_] #(update % :intents conj (:frame %))))
        snapshot (first (:intents result))]
    (is (= 10 (:delta-ms snapshot)))
    (is (= {:global 1} (:variables snapshot)))
    (is (= 3 (:epoch snapshot)))
    (is (= "test-show" (:show-id snapshot)))))

(deftest opaque-intents-keep-their-captured-origin-in-merge-order
  (let [done (instance "finished" :priority -1 :cue-id :one-shot :effect-id :flash :effect-version 2
                       :definition (assoc definition :id :flash :version 2) :source {:adapter :push})
        live (instance "running" :source {:adapter :studio})
        show (model live done)
        values [:spark {:type :echo}]
        finish-intent {:type :instance/finished :instance-id "finished" :reason :effect-complete}
        compile-step (fn [{:keys [id]}]
                       #(assoc % :intents values :done? (= :flash id)))
        frame {:time-ms 20}
        result (engine/advance show frame compile-step)
        reverse-order (fn [evaluate prepared] (reverse (mapv evaluate prepared)))
        flash-source {:instance-id "finished" :effect-id :flash :effect-version 2
                      :cue-id :one-shot :adapter :push}
        pulse-source {:instance-id "running" :effect-id :pulse :effect-version 1
                      :cue-id :pulse :adapter :studio}]
    (is (= #{"running"} (set (keys (get-in result [:model :instances])))))
    (is (= (into (conj values finish-intent) values) (:intents result)))
    (is (= [{:intent :spark :source flash-source} {:intent {:type :echo} :source flash-source}
            {:intent finish-intent :source flash-source}
            {:intent :spark :source pulse-source} {:intent {:type :echo} :source pulse-source}]
           (:intent-emissions result)))
    (is (= (:intent-emissions result)
           (:intent-emissions (engine/advance show frame compile-step reverse-order))))))

(deftest timed-one-shot-and-release-tail
  (let [show (model (instance "shot" :mode :one-shot :duration-ms 100
                              :release-duration-ms 50))
        running (engine/advance show {:time-ms 99} compiler)
        releasing (engine/advance (:model running) {:time-ms 125} compiler)
        finished (engine/advance (:model releasing) {:time-ms 150} compiler)]
    (is (= :running (get-in running [:model :instances "shot" :phase])))
    (is (= :releasing (get-in releasing [:model :instances "shot" :phase])))
    (is (= 100 (get-in releasing [:model :instances "shot" :release-at-ms])))
    (is (= 0.375 (-> releasing :assignments first :value)))
    (is (empty? (get-in finished [:model :instances])))
    (is (= [] (:assignments finished)))
    (is (= :release-complete (-> finished :intents last :reason)))))

(deftest no-release-tail-stops-at-the-exact-deadline
  (let [show (model (instance "timed" :duration-ms 100))
        result (engine/advance show {:time-ms 100}
                               (fn [_] (throw (ex-info "Expired instances need no compile" {}))))]
    (is (= {} (get-in result [:model :instances])))
    (is (= [] (:assignments result)))))

(deftest manual-release-and-effect-owned-completion
  (let [show (model (instance "manual" :phase :releasing :release-at-ms 10
                              :release-duration-ms 100))
        result (engine/advance show {:time-ms 20}
                               (fn [definition]
                                 (comp #(assoc % :done? true) (compiler definition))))]
    (is (= 0.675 (-> result :assignments first :value)))
    (is (= {} (get-in result [:model :instances])))
    (is (= :effect-complete (-> result :intents last :reason)))))

(deftest reload-policies-are-explicit
  (let [new-definition (assoc definition :version 2 :initial-state {:frames 20}
                              :params {:level {:type :number :default 0.1}
                                       :speed {:type :number :default 2}})
        show (-> (model (instance "pinned" :order 0)
                        (instance "preserved" :order 1 :reload-policy :preserve-state
                                  :state {:frames 5})
                        (instance "restarted" :order 2 :reload-policy :restart
                                  :state {:frames 10}))
                 (assoc-in [:registry :effects :pulse] new-definition))
        result (engine/advance show {:time-ms 40
                                     ::engine/opacity-factors {"pinned" {2 0}
                                                                "preserved" {1 0, 2 0.75}
                                                                "restarted" {1 0, 2 0.25}}} compiler)
        instances (get-in result [:model :instances])]
    (is (= [1 2 2] (mapv :definition-version (:assignments result))))
    (is (= [nil 0.75 0.25] (mapv :opacity (:assignments result))))
    (is (= {:frames 1} (get-in instances ["pinned" :state])))
    (is (= {:frames 6} (get-in instances ["preserved" :state])))
    (is (= {:frames 21} (get-in instances ["restarted" :state])))
    (is (= 0 (get-in instances ["preserved" :started-at-ms])))
    (is (= 40 (get-in instances ["restarted" :started-at-ms])))
    (is (= {:level 0.75 :speed 2} (get-in instances ["restarted" :params])))
    (is (= [:effect/reloaded :effect/reloaded] (mapv :type (:intents result))))
    (is (empty? (:intents (engine/advance (:model result) {:time-ms 41} compiler))))))

(deftest removed-registry-definition-does-not-orphan-an-instance
  (let [show (assoc-in (model (instance "a" :reload-policy :preserve-state))
                       [:registry :effects] {})]
    (is (= 1 (count (:assignments (engine/advance show {:time-ms 1} compiler)))))))

(deftest incompatible-reload-parameters-retain-the-captured-revision
  (let [show (-> (model (instance "a" :reload-policy :preserve-state))
                 (assoc-in [:registry :effects :pulse]
                           (assoc definition :version 2
                                  :params {:level {:type :boolean :default false}})))]
    (let [result (engine/advance show {:time-ms 10 ::engine/opacity-factors {"a" {1 0.5, 2 0}}} compiler)]
      (is (= 1 (get-in result [:model :instances "a" :effect-version])))
      (is (= :reload (get-in result [:model :instances "a" :reload-fault :stage])))
      (is (= 0.75 (-> result :assignments first :value)))
      (is (= 0.5 (-> result :assignments first :opacity))))
    (is (= 1 (get-in show [:instances "a" :effect-version])))))

(deftest compatible-reloads-invalidate-history-for-reintroduced-parameters
  (let [effect (assoc-in definition [:params :speed] {:type :number :default 0.25})
        show (-> (control/new-show)
                 (control! {:op :registry/publish :kind :effects :definition effect})
                 (control! {:op :cue/put :cue {:id :pulse :effect-id :pulse}})
                 (control! {:op :cue/launch :cue-id :pulse :launch {:reload-policy :preserve-state}}))
        id (first (keys (:instances show)))
        submit (fn [show payload]
                 (control/apply-command show
                                        (merge (select-keys show [:show-id :epoch :time-ms])
                                               {:command-id (str (:revision show)) :source :runtime-test}
                                               payload)
                                        {:operator-id :runtime-test}))
        edit (fn [show gesture action]
               (let [{:keys [model ack]} (submit show (merge gesture action))]
                 (is (= :accepted (:status ack)))
                 model))
        level {:instance-id id :param :level :control-id :knob-1 :gesture-id :turn-1}
        speed {:instance-id id :param :speed :control-id :knob-2 :gesture-id :turn-2}
        undo {:op :history/undo :expected-cursor 1 :expected-history-position 1}
        reload (fn [show definition time-ms]
                 (let [published (control! show {:op :registry/publish :kind :effects :definition definition})]
                   (:model (engine/advance published {:time-ms time-ms} (constantly identity)))))
        completed (-> show
                      (edit level {:op :gesture/begin})
                      (edit level {:op :gesture/sample :sequence 1 :value 0.6})
                      (edit level {:op :gesture/end :last-sequence 1}))
        preserved (reload completed (assoc effect :version 2 :name "Pulse updated") 10)
        valid-undo (submit preserved undo)
        opened (-> preserved
                   (edit speed {:op :gesture/begin})
                   (edit speed {:op :gesture/sample :sequence 1 :value 0.4}))
        removed (reload opened (assoc effect :version 3 :params {}) 20)
        restored (reload removed (assoc effect :version 4 :params {:level {:type :number :default 0.6}
                                                                   :speed {:type :number :default 0.4}}) 30)
        saved (control/edit-history-snapshot restored)
        ended (submit restored (assoc speed :op :gesture/end :last-sequence 1))
        stale-undo (submit restored undo)]
    (is (= :accepted (get-in valid-undo [:ack :status])))
    (is (= 0.5 (get-in valid-undo [:model :instances id :params :level])))
    (is (= [2 3 4] (mapv #(get-in % [:instances id :effect-version]) [preserved removed restored])))
    (is (= {} (get-in removed [:instances id :params])))
    (is (= {:level 0.6 :speed 0.4} (get-in restored [:instances id :params])))
    (is (= 1 (:cursor saved)))
    (is (= :history-conflict (get-in ended [:ack :discarded])))
    (is (empty? (get-in ended [:model :control :edit-history :open])))
    (is (= :history-conflict (get-in stale-undo [:ack :code])))
    (is (identical? restored (:model stale-undo)))))

(deftest temporary-cancel-preserves-a-value-adopted-under-narrower-bounds
  (let [effect (assoc-in definition [:params :level :bounds] [0 1])
        show (-> (control/new-show)
                 (control! {:op :registry/publish :kind :effects :definition effect})
                 (control! {:op :cue/put :cue {:id :pulse :effect-id :pulse}})
                 (control! {:op :cue/launch :cue-id :pulse :launch {:reload-policy :preserve-state}}))
        id (first (keys (:instances show)))
        target [:instance-param id :level]
        level-path [:instances id :params :level]
        history-path [:control :edit-history]
        submit (fn [model action]
                 (control/apply-command model
                   (merge (select-keys model [:show-id :epoch :time-ms])
                          {:command-id (str (:revision model)) :source :runtime-test
                           :instance-id id :param :level :control-id :encoder :gesture-id :touch}
                          action)
                   {:operator-id :runtime-test}))
        begun (submit show {:op :gesture/begin :temporary? true})
        sampled (submit (:model begun) {:op :gesture/sample :sequence 1 :value 0.8})
        reload (fn [model effect time-ms]
                 (let [published (control! model {:op :registry/publish :kind :effects :definition effect})]
                   (:model (engine/advance published {:time-ms time-ms} (constantly identity)))))
        renamed (reload (:model sampled) (assoc effect :version 2 :name "Pulse updated") 10)
        compatible-cancel (submit renamed {:op :gesture/cancel})
        narrowed (reload renamed (assoc effect :version 3
                                       :params {:level {:type :number :default 0.75 :bounds [0.75 1]}}) 20)
        canceled (submit narrowed {:op :gesture/cancel})]
    (is (= [:accepted :accepted] (mapv #(get-in % [:ack :status]) [begun sampled])))
    (is (= :accepted (get-in compatible-cancel [:ack :status])))
    (is (nil? (get-in compatible-cancel [:ack :discarded])))
    (is (= 0.5 (get-in (:model compatible-cancel) level-path)))
    (is (= 3 (get-in narrowed [:instances id :effect-version])))
    (is (= {:status :accepted :discarded :history-conflict}
           (select-keys (:ack canceled) [:status :discarded])))
    (is (= [] (:events canceled)))
    (is (= 0.8 (get-in (:model canceled) level-path)))
    (is (empty? (get-in (:model canceled) (conj history-path :open))))
    (is (= [0 0] ((juxt :cursor :position) (get-in (:model canceled) history-path))))
    (let [{saved :model settled :settled} (control/settle-temporary-gestures-for-save narrowed)]
      (is (= 0.8 (get-in saved level-path)))
      (is (= (:revision narrowed) (:revision saved)))
      (is (= #{target} (set (keys settled))))
      (is (empty? (get-in saved (conj history-path :open))))
      (is (some? (get-in narrowed (conj history-path :open target)))))))

(deftest compile-shared-definitions-once-per-frame
  (let [compiled (atom [])
        show (model (instance "a") (instance "b" :order 1))]
    (engine/advance show {:time-ms 1}
                    (fn [definition] (swap! compiled conj definition) (compiler definition)))
    (is (= [definition] @compiled))))

(deftest launch-program-narrows-a-definition-to-its-launch-targets
  (let [authored (assoc definition :targets [:a :b :c])]
    (testing "an untargeted launch keeps the definition"
      (is (identical? authored (engine/launch-program authored nil)))
      (is (identical? definition (engine/launch-program definition nil))))
    (testing "without authored targets the launch targets apply as given"
      (is (= [:c :a] (:targets (engine/launch-program definition [:c :a]))))
      (is (= [] (:targets (engine/launch-program definition []))))
      (is (= [:a :a "a"] (:targets (engine/launch-program definition [:a :a "a"])))))
    (testing "authored targets keep only the named ones, in launch order"
      (is (= [:b] (:targets (engine/launch-program authored [:b]))))
      (is (= [:c :a] (:targets (engine/launch-program authored [:c :a]))))
      (is (= [] (:targets (engine/launch-program authored [:x]))))
      (is (= [] (:targets (engine/launch-program authored []))))
      (is (= [:b :b] (:targets (engine/launch-program authored [:b "b" :b])))))
    (testing "singleton vectors keep the same compile keys as general narrowing"
      (let [authored (assoc authored :targets [:a "a" nil false :z])]
        (doseq [target [:a "a" nil false :z "z"]]
          (is (= (engine/launch-program authored [target :missing])
                 (engine/launch-program authored [target]))))))
    (testing "nothing else in the definition changes"
      (is (= (dissoc authored :targets) (dissoc (engine/launch-program authored [:b]) :targets))))))

(deftest advance-compiles-exactly-the-launch-programs
  ;; A host compiling ahead keys programs with `launch-program`; the engine
  ;; must compile the same values, one per distinct narrowed definition.
  (let [authored (assoc definition :targets [:a :b :c])
        open (assoc definition :id :open)
        instances [(instance "whole" :definition authored)
                   (instance "b" :definition authored :targets [:b] :order 1)
                   (instance "b-again" :definition authored :targets [:b :x] :order 2)
                   (instance "ca" :definition authored :targets [:c :a] :order 3)
                   (instance "none" :definition authored :targets [:x] :order 4)
                   ;; An empty launch of an untargeted definition is not untargeted.
                   (instance "empty" :effect-id :open :cue-id :open :definition open :targets [] :order 5)]
        compiled (atom [])
        show (assoc-in (apply model instances) [:registry :effects :open] open)]
    (engine/advance show {:time-ms 1}
                    (fn [program] (swap! compiled conj program) (compiler program)))
    (is (= (set (map #(engine/launch-program (:definition %) (:targets %)) instances))
           (set @compiled)))
    (is (= 5 (count @compiled)) "[:b] and [:b :x] narrow to one program")
    (is (some #{(assoc open :targets [])} @compiled)
        "an empty launch of an untargeted definition compiles with no targets, not untargeted")
    (is (= (count @compiled) (count (distinct @compiled))))))

(deftest effect-failures-preserve-input-and-isolate-attempts
  (let [show (model (instance "a") (instance "b" :order 1))]
    (let [result (engine/advance show {:time-ms 20} (fn [_] (throw (ex-info "Compile failed" {}))))]
      (is (empty? (:assignments result)))
      (is (= [:compile :compile] (mapv #(get-in % [:fault :stage]) (sort-by :id (vals (get-in result [:model :instances])))))))
    (let [result (engine/advance show {:time-ms 20}
                                 (fn [definition]
                                   (fn [context]
                                     (if (= "b" (get-in context [:instance :id]))
                                       (throw (ex-info "Step failed" {}))
                                       ((compiler definition) context)))))]
      (is (= ["a"] (mapv :source (:assignments result))))
      (is (= {:frames 0} (get-in result [:model :instances "b" :state]))))
    (is (= [{:frames 0} {:frames 0}] (mapv :state (sort-by :id (vals (:instances show))))))
    (is (= 0 (:time-ms show)))))

(deftest stale-epochs-and-time-are-rejected-before-compilation
  (let [show (assoc (model (instance "a")) :time-ms 10)
        never-compile (fn [_] (throw (AssertionError. "Compiled rejected frame")))]
    (doseq [[frame expected] [[{:time-ms 20 :epoch 2} ::engine/stale-epoch]
                              [{:time-ms 9} ::engine/stale-time]
                              [{:time-ms 20 :show-id "other"} ::engine/wrong-show]]]
      (is (= expected (try (engine/advance show frame never-compile)
                           (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))))))

(deftest threaded-evaluation-equals-serial-order-and-state
  (let [show (model (instance "high" :priority 2 :order 0)
                    (instance "later" :priority 0 :order 2)
                    (instance "early" :priority 0 :order 1))]
    (with-open [^java.io.Closeable pool (executor/create {:workers 2 :queue-size 2 :timeout-ms 1000})]
      (let [serial (engine/advance show {:time-ms 20} compiler)
            parallel (engine/advance show {:time-ms 20} compiler (executor/mapper pool))]
        (is (= serial parallel))
        (is (= ["early" "later" "high"] (mapv :source (:assignments parallel))))))))

(deftest frame-priority-overrides-reorder-one-frame-without-changing-the-model
  (let [show (model (instance "a" :priority 0 :order 0)
                    (instance "b" :priority 0 :order 1)
                    (instance "c" :priority 5 :order 2)
                    (instance "d" :priority 5 :order 3 :render-order 0))
        sources #(mapv :source (:assignments %))
        frame (fn [overrides] {:time-ms 20 ::engine/priority-overrides overrides})
        plain (engine/advance show {:time-ms 20} compiler)]
    (testing "an absent or empty override map keeps the committed order"
      (is (= ["a" "b" "d" "c"] (sources plain)))
      (is (= plain (engine/advance show (frame {}) compiler))))
    (testing "a raised layer joins its tier after explicit ranks, then by launch order"
      (let [result (engine/advance show (frame {"a" 5}) compiler)]
        (is (= ["b" "d" "a" "c"] (sources result)
               (mapv :id (instance-order/ordered-with-priorities show {"a" 5}))))
        (is (= (:instances (:model plain)) (:instances (:model result))))
        (is (not (contains? (:frame (::engine/evaluation result)) ::engine/priority-overrides)))))
    (testing "an override equal to the effective priority keeps the explicit position"
      (is (= ["a" "b" "d" "c"] (sources (engine/advance show (frame {"d" 5}) compiler)))))
    (testing "lowering a layer below every tier and ignoring ended instances"
      (is (= ["c" "a" "b" "d"] (sources (engine/advance show (frame {"c" -1 "gone" 9}) compiler))))
      (is (= ["a" "b" "d" "c"] (sources (engine/advance show (frame {"gone" ##NaN}) compiler)))))
    (testing "threaded evaluation merges by the overridden order"
      (with-open [^java.io.Closeable pool (executor/create {:workers 2 :queue-size 2 :timeout-ms 1000})]
        (is (= (engine/advance show (frame {"a" 5}) compiler)
               (engine/advance show (frame {"a" 5}) compiler (executor/mapper pool))))))
    (testing "invalid and split native-layer overrides fail before evaluation"
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"priority overrides"
            (engine/advance show (frame {"a" ##NaN}) compiler)))
      (let [layered (model (instance "m1" :order 0 :source {:native-layer {:id :L}})
                           (instance "m2" :order 1 :source {:native-layer {:id :L}})
                           (instance "x" :order 2))]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"priority overrides"
              (engine/advance layered (frame {"m1" 1 "m2" 2}) compiler)))
        (testing "exact ratios and equal values across numeric types are accepted within a layer"
          (is (= ["x" "m1" "m2"] (mapv (comp :id :instance)
                                       (get-in (engine/advance layered (frame {"m1" 1/3 "m2" 1/3}) compiler)
                                               [::engine/evaluation :results]))))
          (is (engine/advance layered (frame {"m1" 1/2 "m2" 0.5}) compiler)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"priority overrides"
              (engine/advance layered (frame {"m1" 1/3 "m2" 0.3333}) compiler)))
        (is (= ["x" "m1" "m2"] (mapv (comp :id :instance)
                                     (get-in (engine/advance layered (frame {"m1" 1}) compiler)
                                             [::engine/evaluation :results]))))))))

(defn- command
  [show id op & fields]
  (control/apply-command show
                         (merge {:command-id id :source :runtime-test :op op
                                 :show-id (:show-id show) :epoch (:epoch show)}
                                (apply hash-map fields))))

(deftest real-control-commands-drive-lifecycle-params-reload-and-restart
  (let [effect (assoc definition :envelope {:release-ms 50})
        show (control/new-show {:show-id "integration"})
        published (command show :publish :registry/publish :kind :effects :definition effect)
        cued (command (:model published) :cue :cue/put
                       :cue {:id :pulse :effect-id :pulse :reload-policy :preserve-state})
        launched (command (:model cued) :launch :cue/launch :cue-id :pulse :time-ms 0
                           :launch {:mode :one-shot :duration-ms 100})
        id (get-in launched [:ack :instance-id])
        first-frame (engine/advance (:model launched) {:time-ms 10 :epoch 0} compiler)
        adjusted (command (:model first-frame) :adjust :param/set
                           :instance-id id :param :level :value 0.2)
        republished (command (:model adjusted) :republish :registry/publish :kind :effects
                              :definition (assoc effect :version 2))
        tail (engine/advance (:model republished) {:time-ms 125 :epoch 0} compiler)
        finished (engine/advance (:model tail) {:time-ms 150 :epoch 0} compiler)
        relaunched (command (:model finished) :relaunch :cue/launch :cue-id :pulse :time-ms 150)
        restarted (command (:model relaunched) :restart :show/restart :time-ms 151)]
    (doseq [result [published cued launched adjusted republished relaunched restarted]]
      (is (= :accepted (get-in result [:ack :status]))))
    (is (= 50 (get-in launched [:model :instances id :release-duration-ms]))
        "Control preserves the declarative envelope's release tail")
    (is (= 0.1 (-> tail :assignments first :value)))
    (is (= 2 (-> tail :assignments first :definition-version)))
    (is (= :effect/reloaded (-> tail :intents first :type)))
    (is (empty? (get-in finished [:model :instances])))
    (is (empty? (get-in restarted [:model :instances])))
    (is (= ::engine/stale-epoch
           (try (engine/advance (:model restarted) {:time-ms 152 :epoch 0} compiler)
                (catch clojure.lang.ExceptionInfo e (:type (ex-data e))))))))


(deftest seven-eighth-meter-one-shot-and-release-use-quarter-note-beat-boundaries
  (let [show (assoc-in (musical-show) [:transport :meter :beats-per-bar] 3.5)
        launched (control! show {:op :cue/launch :cue-id :music :launch {:mode :one-shot}})
        id (first (keys (:instances launched)))
        released (at-beat launched 1875 3.75)
        finished (at-beat (:model released) 2000 4.0)]
    (is (= 3.5 (get-in launched [:instances id :duration-timer :duration :value])))
    (is (= :releasing (get-in released [:model :instances id :phase])))
    (is (= 3.5 (get-in released [:model :instances id :release-at-beat])))
    (is (= 1750.0 (get-in released [:model :instances id :release-at-ms])))
    (is (empty? (get-in finished [:model :instances])))))

(deftest reused-steps-observe-current-inputs-and-rebind-on-hot-reload
  (let [calls (atom [])
        step (fn [version]
               (reuse/step {:pure? true :inputs [[:frame :variables :global] [:instance :params :level]]}
                          (fn [inputs]
                            (swap! calls conj version)
                            {:assignments [{:target-id :spot :attribute :dimmer
                                            :value (* (get-in inputs [:frame :variables :global])
                                                      (get-in inputs [:instance :params :level]))
                                            :version version}]})))
        steps {1 (step 1) 2 (step 2)}
        compile #(get steps (:version %))
        start (model (instance "a" :reload-policy :preserve-state))]
    (with-open [pool (executor/create {:workers 2 :queue-size 2 :timeout-ms 2000})]
      (let [advance #(engine/advance %1 {:time-ms %2} compile (executor/mapper pool))
            first-frame (advance start 1)
            second-frame (advance (:model first-frame) 2)
            changed (advance (assoc-in (:model second-frame) [:variables :global] 0.5) 3)
            reloaded (advance (assoc-in (:model changed) [:registry :effects :pulse :version] 2) 4)]
        (is (= [1 1 2] @calls))
        (is (= [0.75 0.75 0.375 0.375]
               (mapv #(get-in % [:assignments 0 :value]) [first-frame second-frame changed reloaded])))
        (is (= 2 (get-in reloaded [:assignments 0 :version])))
        (is (= [:effect/reloaded] (mapv :type (:intents reloaded))))))))

(deftest a-host-can-hold-a-native-scope-until-its-private-release-deadline
  (let [live (instance :gate :duration-ms 100 :release-duration-ms 50
                       :system {:clock-offset-ms 20 :clock-offset-beats 0})
        show (model live)
        sample #(engine/instance-lifecycle show {:time-ms % :beat 0} live)]
    (is (= :running (get-in (sample 119) [:instance :phase])))
    (is (= :releasing (get-in (sample 125) [:instance :phase])))
    (is (== 100 (get-in (sample 125) [:instance :release-at-ms])))
    (is (false? (:expired? (sample 169))))
    (is (:expired? (sample 170)))
    (let [held (update live :system assoc :paused? true :paused-clock {:time-ms 90 :beat 0})
          frozen (engine/instance-lifecycle show {:time-ms 500 :beat 0} held)]
      (is (= :running (get-in frozen [:instance :phase])))
      (is (false? (:expired? frozen))))))

(deftest selection-gates-output-while-effect-state-and-intents-advance
  (let [base (control/new-show
              (model (instance "wash" :priority 1) (instance "accent" :priority 2)
                     (instance "modifier" :priority 3
                               :source {:native-layer {:id :compound :member 0 :targets :previous}})))
        toggle (fn [m control id]
                 (control! m {:op :effect-selection/toggle :control control :selector {:instance-ids [id]}}))
        selected (-> base (toggle :solo "wash") (toggle :mute "wash"))
        compile-step (fn [effect]
                       (fn [{:keys [effect-id] :as context}]
                         (-> ((compiler effect) context)
                             (update :intents conj {:type :frame-sample :instance-id effect-id}))))
        reverse-order (fn [f prepared] (reverse (mapv f prepared)))
        result (engine/advance selected {:time-ms 20} compile-step reverse-order)
        restored (-> (:model result) (toggle :solo "wash") (toggle :mute "wash"))
        next-frame (engine/advance restored {:time-ms 40} compile-step)]
    (is (= [] (:assignments result) (:contributions result)))
    (is (= ["wash" "accent" "modifier"] (mapv :instance-id (:intents result))))
    (is (= (:intents result) (:intents next-frame)))
    (is (= ["wash" "accent" "modifier"] (mapv #(get-in % [:source :instance-id]) (:contributions next-frame))))
    (is (= :compound (get-in next-frame [:contributions 2 :native-layer :id])))
    (doseq [id ["wash" "accent" "modifier"]]
      (is (= 1 (get-in result [:model :instances id :state :frames])))
      (is (= 2 (get-in next-frame [:model :instances id :state :frames]))))))

(deftest expired-solo-admits-the-rest-of-the-show-on-the-same-frame
  (let [shot (instance "shot" :duration-ms 100 :release-duration-ms 50)
        show (control! (control/new-show (model shot (instance "rest")))
                       {:op :effect-selection/toggle :control :solo :selector {:instance-ids ["shot"]}})
        releasing (engine/advance show {:time-ms 149} compiler)
        expired (engine/advance (:model releasing) {:time-ms 150} compiler)]
    (is (= ["shot"] (mapv :source (:assignments releasing))))
    (is (= ["rest"] (mapv :source (:assignments expired))))
    (is (= :release-complete (-> expired :intents last :reason)))
    (is (= #{"rest"} (set (keys (get-in expired [:model :instances])))))))

(deftest external-opacity-factors-are-owned-by-the-frame-and-preserve-source-order
  (let [plain (instance "plain" :system {:opacity 0.5})
        native (instance "native" :priority 1 :system {:opacity 0.5}
                         :source {:native-layer {:id :compound :member 0 :opacity 0.75}})
        show (model native plain)
        compile-step (fn [_] (fn [context]
                               (-> context
                                   (assoc :state {:opacity (get-in context [:instance :system :opacity])
                                                  :private-factor? (contains? (:frame context) ::engine/opacity-factors)})
                                   (update :assignments conj {:target-id :pixel :attribute :dimmer :value 0.8}))))
        baseline (engine/advance show {:time-ms 0} compile-step)
        unity (engine/advance show {:time-ms 0 ::engine/opacity-factors {"plain" 1, "native" 1.0}} compile-step)
        frame {:time-ms 0 ::engine/opacity-factors {"plain" 0.5, "native" 0.25}}
        mixed (engine/advance show frame compile-step)
        reversed (engine/advance show frame compile-step (fn [f prepared] (reverse (mapv f prepared))))
        [plain-block native-block] (:contributions mixed)]
    (is (= (:contributions baseline) (:contributions unity)))
    (is (= (:contributions mixed) (:contributions reversed)))
    (is (= (:model baseline) (:model mixed) (:model reversed)))
    (is (= {:opacity 0.5 :private-factor? false} (get-in mixed [:model :instances "plain" :state])))
    (is (= "plain" (get-in plain-block [:source :instance-id])))
    (is (== 0.25 (get-in plain-block [:assignments 0 :opacity])))
    (is (= "native" (get-in native-block [:source :instance-id])))
    (is (= {:id :compound :member 0 :opacity 0.75 :member-opacity 0.125} (:native-layer native-block)))
    (let [zero (engine/advance show {:time-ms 0 ::engine/opacity-factors {"plain" 0, "native" 0}} compile-step)]
      (is (= [{:id :compound :member 0 :opacity 0.75 :member-opacity 0.0}]
             (mapv :native-layer (:contributions zero)))))
    (doseq [invalid [nil {"plain" nil} {"plain" Double/NaN} {"plain" 1.01} {"gone" 0.1}
                     {"plain" {0 0.5}} {"plain" {2 Double/NaN}} {"plain" {2 -0.1}}]]
      (let [code (try (engine/advance show {:time-ms 0 ::engine/opacity-factors invalid} compile-step)
                      (catch clojure.lang.ExceptionInfo error (:type (ex-data error))))]
        (is (= ::engine/invalid-opacity-factors code))))))

(deftest a-launch-admitted-ahead-waits-for-its-start-and-then-matches-an-on-time-launch
  (let [effect (assoc definition :envelope {:release-ms 50})
        show (control/new-show {:show-id "ahead"})
        cued (-> show
                 (command :publish :registry/publish :kind :effects :definition effect) :model
                 (command :cue :cue/put :cue {:id :pulse :effect-id :pulse}) :model)
        ;; Admitted at 0 for 50, against admitted at 50: the same instance from 50 on.
        ahead (command cued :ahead :cue/launch :cue-id :pulse :time-ms 0
                       :launch {:mode :one-shot :duration-ms 100 :start-at-ms 50})
        ;; Both shows render an empty frame at 25 first, as a running show does.
        idle (:model (engine/advance cued {:time-ms 25 :epoch 0} compiler))
        on-time (command idle :ahead :cue/launch :cue-id :pulse :time-ms 50
                         :launch {:mode :one-shot :duration-ms 100})
        id (get-in ahead [:ack :instance-id])
        frames (fn [model times] (reductions (fn [result t] (engine/advance (:model result) {:time-ms t :epoch 0} compiler))
                                              {:model model} times))
        ahead-frames (rest (frames (:model ahead) [25 50 75 140 175 200]))
        on-time-frames (rest (frames (:model on-time) [50 75 140 175 200]))]
    (is (= :accepted (get-in ahead [:ack :status])))
    (is (= 50 (get-in ahead [:model :instances id :started-at-ms])))
    (testing "before its start it contributes nothing, evaluates nothing and stays in the model unchanged"
      (is (= [] (:assignments (first ahead-frames))))
      (is (= (get-in ahead [:model :instances id]) (get-in (first ahead-frames) [:model :instances id]))))
    (testing "from its start on, every frame equals the launch admitted at that time"
      (is (= (map :assignments (rest ahead-frames)) (map :assignments on-time-frames)))
      (is (= (map #(get-in % [:model :instances]) (rest ahead-frames))
             (map #(get-in % [:model :instances]) on-time-frames))))
    (testing "release and expiry follow the start, not the admission"
      (is (= :running (get-in (nth ahead-frames 3) [:model :instances id :phase])))
      (is (= :releasing (get-in (nth ahead-frames 4) [:model :instances id :phase])))
      (is (empty? (get-in (last ahead-frames) [:model :instances]))))))

(deftest a-start-must-be-from-the-command-time-to-one-second-after-it
  (let [show (-> (control/new-show {:show-id "bounds"})
                 (command :publish :registry/publish :kind :effects :definition definition) :model
                 (command :cue :cue/put :cue {:id :pulse :effect-id :pulse}) :model)
        launch (fn [id start] (get-in (command show id :cue/launch :cue-id :pulse :time-ms 100
                                               :launch {:start-at-ms start}) [:ack]))]
    (is (= :accepted (:status (launch "now" 100))))
    (is (= :accepted (:status (launch "max" 1100))))
    (doseq [[id start] [["early" 99] ["late" 1101] ["nan" ##NaN] ["text" "100"]]]
      (is (= [:rejected :invalid-launch] ((juxt :status :code) (launch id start))) id))))

(deftest a-rejected-output-keeps-the-waiting-launch
  (let [waiting (instance "waiting" :started-at-ms 500)
        show (model (instance "live") waiting)
        result (engine/advance show {:time-ms 10} compiler)
        rejected (engine/reject-output result (ex-info "bad output" {:effect-source {:instance-id "live" :effect-version 1}}))]
    (is (= waiting (get-in result [:model :instances "waiting"])))
    (is (= waiting (get-in rejected [:model :instances "waiting"])))))

(deftest a-launch-admitted-ahead-runs-its-beat-clocks-from-the-beat-at-its-start
  (let [show (-> (musical-show) (assoc :transport {:bpm 120 :playing? true :beat 0.0}))
        ;; 120 bpm: 1000 ms is beat 2. Admitted at 0 for 1000, against admitted at 1000.
        ahead (control! show {:op :cue/launch :cue-id :music :launch {:mode :one-shot :start-at-ms 1000}})
        id (first (keys (:instances ahead)))
        on-time (control! (-> show (assoc :time-ms 1000) (assoc-in [:transport :beat] 2.0))
                          {:op :cue/launch :cue-id :music :launch {:mode :one-shot}})
        at (fn [model ms beat] (:model (engine/advance (assoc-in model [:transport :beat] beat) {:time-ms ms}
                                                       (fn [_] identity))))
        started (at ahead 1000 2.0)
        on-time-started (at on-time 1000 2.0)
        ;; The frame delta differs only because the shows' previous frames do.
        strip #(-> % (dissoc :id :order) (update :system dissoc :last-delta-ms))]
    (is (= 2.0 (get-in ahead [:instances id :started-at-beat])) "projected at admission")
    (is (= (strip (get-in on-time-started [:instances (first (keys (:instances on-time)))]))
           (strip (get-in started [:instances id]))))
    (testing "a tempo that differs from the projection re-anchors to the frame's beat"
      (let [drifted (at ahead 1000 2.25)]
        (is (= 2.25 (get-in drifted [:instances id :started-at-beat])))
        (is (= 2.25 (get-in drifted [:instances id :duration-timer :started-at])))))))

(deftest a-paused-transport-holds-a-launch-admitted-ahead-until-it-plays
  (let [show (-> (musical-show) (assoc :transport {:bpm 120 :playing? true :beat 0.0}))
        ahead (control! show {:op :cue/launch :cue-id :music :launch {:mode :one-shot :start-at-ms 1000}})
        id (first (keys (:instances ahead)))
        at (fn [model ms beat playing?]
             (:model (engine/advance (update model :transport assoc :beat beat :playing? playing?) {:time-ms ms}
                                     (fn [_] identity))))
        ;; Paused at beat 1.5 before the start, the frame at 1000 holds it.
        held (at ahead 1000 1.5 false)
        ;; Resumed at 1400: it starts there, as a queued grid launch firing on
        ;; the first playing tick would.
        started (at held 1400 1.5 true)
        on-time (control! (-> show (assoc :time-ms 1400) (assoc-in [:transport :beat] 1.5))
                          {:op :cue/launch :cue-id :music :launch {:mode :one-shot}})
        on-time-started (at on-time 1400 1.5 true)
        ;; The held show rendered one frame more.
        strip #(-> % (dissoc :id :order) (update :system dissoc :last-delta-ms :last-frame-number))]
    (testing "a paused frame at its start keeps it waiting"
      (is (::control/waiting (get-in held [:instances id])))
      (is (= 1000 (get-in held [:instances id :started-at-ms]))))
    (testing "ending it while held removes it: it never starts"
      (is (nil? (get-in (control! (assoc held :time-ms 1200) {:op :instance/end :instance-id id})
                        [:instances id]))))
    (testing "the first playing frame starts it at that frame"
      (is (= 1400 (get-in started [:instances id :started-at-ms])))
      (is (= (strip (get-in on-time-started [:instances (first (keys (:instances on-time)))]))
             (strip (get-in started [:instances id])))))))

(deftest a-launch-admitted-for-a-beat-starts-on-the-first-frame-at-it-whatever-the-tempo-does
  (let [show (-> (musical-show) (assoc :transport {:bpm 120 :playing? true :beat 1.5}) (assoc :time-ms 750))
        ahead (control! show {:op :cue/launch :cue-id :music :launch {:mode :one-shot :start-at-beat 2.0}})
        id (first (keys (:instances ahead)))
        at (fn [model ms beat playing?]
             (:model (engine/advance (update model :transport assoc :beat beat :playing? playing?) {:time-ms ms}
                                     (fn [_] identity))))
        on-time-at (fn [ms beat]
                     (let [launched (control! (-> show (assoc :time-ms ms) (update :transport assoc :beat beat))
                                              {:op :cue/launch :cue-id :music :launch {:mode :one-shot}})]
                       [(at launched ms beat true) (first (keys (:instances launched)))]))
        strip #(-> % (dissoc :id :order) (update :system dissoc :last-delta-ms :last-frame-number))]
    (is (= 1000.0 (get-in ahead [:instances id :started-at-ms])) "projected at 120 bpm")
    (testing "a slower tempo: the frame at the projected time is short of the beat, so it waits"
      (let [slow (at ahead 1000 1.9 true)
            started (at slow 1050 2.02 true)
            [on-time on-id] (on-time-at 1050 2.02)]
        (is (::control/waiting (get-in slow [:instances id])))
        (is (empty? (get-in (engine/advance (update ahead :transport assoc :beat 1.9) {:time-ms 1000} compiler)
                            [:assignments])))
        (is (= (strip (get-in on-time [:instances on-id])) (strip (get-in started [:instances id]))))
        (is (= [1050 2.02] ((juxt :started-at-ms :started-at-beat) (get-in started [:instances id]))))))
    (testing "paused at the beat it waits; it starts on the first playing frame at it"
      (let [paused (at ahead 1000 2.0 false)
            started (at paused 1400 2.0 true)
            [on-time on-id] (on-time-at 1400 2.0)]
        (is (::control/waiting (get-in paused [:instances id])))
        (is (= (strip (get-in on-time [:instances on-id])) (strip (get-in started [:instances id]))))))
    (testing "a command later than the model projects from the model's beat and time"
      (let [late (fn [id beat] (control/apply-command show {:op :cue/launch :cue-id :music :command-id id
                                                             :show-id (:show-id show) :epoch (:epoch show)
                                                             :time-ms 1000 :source {:adapter :test}
                                                             :launch {:start-at-beat beat}}))
            ok (late "ok" 2.5)]
        (is (= :invalid-launch (get-in (late "passed" 1.9) [:ack :code])) "beat 2.0 at 1000")
        (is (= [1250.0 2.5] ((juxt :started-at-ms :started-at-beat)
                             (get-in ok [:model :instances (get-in ok [:ack :instance-id])]))))
        (testing "or from the transport's own time, where the host advanced it before commands"
          (let [hosted (control/apply-command (-> show (assoc :time-ms 0) (assoc-in [:transport :time-ms] 750))
                                              {:op :cue/launch :cue-id :music :command-id "hosted" :show-id (:show-id show)
                                               :epoch (:epoch show) :time-ms 750 :source {:adapter :test}
                                               :launch {:start-at-beat 2.0}})]
            (is (= 1000.0 (get-in hosted [:model :instances (get-in hosted [:ack :instance-id]) :started-at-ms])))))))
    (testing "paused before its start, its frozen clock moves to the frame that starts it"
      (let [paused (control! (assoc ahead :time-ms 800) {:op :instance/pause :instance-id id})
            started (at paused 1050 2.02 true)]
        (is (= {:time-ms 1050 :beat 2.02}
               (select-keys (get-in started [:instances id :system :paused-clock]) [:time-ms :beat])))))
    (testing "the beat must be ahead of the playing transport and reached within 1 s"
      (doseq [[label transport beat] [["behind" {:bpm 120 :playing? true :beat 1.5} 1.5]
                                      ["far" {:bpm 120 :playing? true :beat 1.5} 3.6]
                                      ["paused" {:bpm 120 :playing? false :beat 1.5} 2.0]
                                      ["text" {:bpm 120 :playing? true :beat 1.5} "2"]]]
        (is (= [:rejected :invalid-launch]
               ((juxt :status :code)
                (:ack (control/apply-command (assoc show :transport transport)
                                             {:op :cue/launch :cue-id :music :command-id label :show-id (:show-id show)
                                              :epoch (:epoch show) :time-ms 750 :source {:adapter :test}
                                              :launch {:start-at-beat beat}}))))
            label))
      (is (= :invalid-launch
             (get-in (control/apply-command show {:op :cue/launch :cue-id :music :command-id "both" :show-id (:show-id show)
                                                  :epoch (:epoch show) :time-ms 750 :source {:adapter :test}
                                                  :launch {:start-at-beat 2.0 :start-at-ms 900}})
                     [:ack :code]))))))

(deftest controls-before-a-start-act-at-the-start
  (let [show (-> (control/new-show {:show-id "early"})
                 (command :publish :registry/publish :kind :effects :definition definition) :model
                 (command :cue :cue/put :cue {:id :pulse :effect-id :pulse}) :model)
        launched (command show :held :cue/launch :cue-id :pulse :time-ms 0
                          :launch {:mode :held :start-at-ms 800})
        id (get-in launched [:ack :instance-id])]
    (testing "ending a launch before its start removes it: it never starts"
      (let [ended (command (:model launched) :end :instance/end :instance-id id :time-ms 100)]
        (is (= :accepted (get-in ended [:ack :status])))
        (is (nil? (get-in ended [:model :instances id])))
        (is (= :instance/removed (-> ended :events first :type)))))
    (testing "a pause before the start pauses it at the start"
      (let [paused (command (:model launched) :pause :instance/pause :instance-id id :time-ms 100)]
        (is (= 800 (get-in paused [:model :instances id :system :paused-clock :time-ms])))))))

(deftest a-layer-override-named-by-a-waiting-member-reaches-the-live-members
  (let [layer {:native-layer {:id "L"}}
        live (instance "live" :source layer)
        waiting (instance "waiting" :source layer :order 1 :started-at-ms 500)
        alone (instance "alone" :priority 5 :order 2)
        show (model live waiting alone)
        rekey #(#'engine/rekey-overrides {:time-ms 10 ::engine/priority-overrides %} show {"waiting" waiting})]
    (is (= {"live" 10 "alone" 1} (::engine/priority-overrides (rekey {"waiting" 10 "alone" 1}))))
    (is (= {} (::engine/priority-overrides
               (#'engine/rekey-overrides {::engine/priority-overrides {"waiting" 10}} (model waiting) {"waiting" waiting})))
        "with no live member the override waits with its layer")))

(deftest layer-transforms-wrap-an-instance's-own-output
  (let [wrap [{:attribute :dimmer :value {:op :multiply :args [{:op :field :attribute :dimmer} 0.5]}}]
        own (instance "own" :system {:opacity 0.5} :layer-transforms wrap)
        slot (instance "slot" :priority 1 :layer-transforms wrap
                       :source {:native-layer {:id :compound :member 1 :transforms [{:attribute :focus :value 1.0}]}})
        compile-step (fn [_] (fn [context] (update context :assignments conj {:target-id :pixel :attribute :dimmer :value 0.8})))
        frame (engine/advance (model own slot) {:time-ms 0} compile-step)
        [own-block slot-block] (:contributions frame)]
    (testing "an instance without a layer gets one of its own, its gain as member opacity"
      (is (= {:id [::engine/standalone "own"] :member 0 :transforms wrap :member-opacity 0.5}
             (:native-layer own-block)))
      (is (every? #(nil? (:opacity %)) (:assignments own-block))))
    (testing "in a slot they run before the slot's transforms"
      (is (= (into wrap [{:attribute :focus :value 1.0}]) (get-in slot-block [:native-layer :transforms]))))))
