(ns afterglow.control.model-test
  (:require [clojure.test :refer [deftest is testing]]
            [afterglow.control.edit-history :as edit-history]
            [afterglow.control.instance-order :as instance-order]
            [afterglow.control.model :as model]
            [afterglow.control.pages :as pages]
            [afterglow.control.params :as params]
            [afterglow.control.views :as views]
            [afterglow.runtime.engine :as engine]
            [afterglow.runtime.events :as events]))

(def effect
  {:id :wash :version 1 :duration-ms 500 :envelope {:release-ms 100}
   :params {:level {:type :number :default 0.5 :bounds [0 1]}
            :color {:type :color :default [1 0 0]}
            :enabled {:type :boolean :default true}
            :count {:type :integer :default 2 :bounds [1 8]}
            :shape {:type :enum :default :sine :values [:sine :triangle]}}
   :outputs {:dimmer {:op :param :key :level}}})

(defn command [show operation]
  (merge {:show-id (:show-id show) :epoch (:epoch show) :source :test
          :command-id (str "cmd-" (:epoch show) "-" (:revision show))
          :time-ms (:time-ms show)} operation))

(defn apply! [show operation]
  (let [result (model/apply-command show (command show operation))]
    (when-not (= :accepted (get-in result [:ack :status]))
      (throw (ex-info "Test command rejected" (:ack result))))
    (:model result)))

(defn configured
  ([] (configured {}))
  ([options]
   (-> (model/new-show options)
       (apply! {:op :registry/publish :kind :effects :definition effect})
       (apply! {:op :cue/put :cue {:id :red :effect-id :wash :params {:level 0.6}}}))))

(deftest effect-selection-publishes-one-ordered-receipt-and-replays-safely
  (let [launch {:op :cue/launch :cue-id :red}
        show (-> (configured)
                 (apply! launch)
                 (apply! (assoc launch :launch {:params {:level 0.3}}))
                 (apply! launch)
                 (apply! {:op :instance/move-after :instance-id "0:1" :after-instance-id "0:3"}))
        cmd (command show {:op :effect-selection/toggle :control :solo
                           :selector {:categories [:intensity] :instance-ids ["0:1" "0:2"]}
                           :expected-revision (:revision show)})
        {:keys [model ack events]} (model/apply-command show cmd)
        ids ["0:2" "0:1"]
        change {:control :solo :mode :exclusive :instance-ids ids
                :changed-instance-ids ids :selected-instance-ids ids}
        selection (:effect-selection (views/snapshot model))]
    (is (= :accepted (:status ack)))
    (is (= (inc (:revision show)) (:revision ack) (:revision model)))
    (is (= change (select-keys ack (keys change))))
    (is (= [(assoc change :type :effect-selection/changed)] events))
    (is (= ["0:2" "0:3" "0:1"] (mapv :id (:instances selection))))
    (is (= ids (:included-instance-ids selection)))
    (is (= (mapv :params (:instances (views/snapshot show)))
           (mapv :params (:instances (views/snapshot model)))))
    (is (= {:model model :ack ack :events []} (model/apply-command model cmd)))
    (doseq [[submitted code] [[(assoc cmd :additive? true) :command-id-conflict]
                              [(assoc cmd :command-id :stale) :stale-revision]
                              [(assoc cmd :command-id :previous-show :epoch 1) :stale-epoch]
                              [(command model {:op :effect-selection/toggle :control :mute
                                               :selector {:instance-ids ["0:2" "0:99"]}}) :unknown-instance]]]
      (let [result (model/apply-command model submitted)]
        (is (= :rejected (get-in result [:ack :status])))
        (is (= code (get-in result [:ack :code])))
        (is (identical? model (:model result)))
        (is (empty? (:events result)))))))

(defn- selected-ids [model field]
  (into [] (comp (filter field) (map :id)) (:instances (:effect-selection (views/snapshot model)))))

(defn- toggle-result [model operation]
  (model/apply-command model (command model (merge {:op :effect-selection/toggle} operation))))

(deftest effect-selection-mode-overrides-the-configured-mode-for-one-toggle
  (let [launch {:op :cue/launch :cue-id :red}
        running (-> (configured) (apply! launch) (apply! launch) (apply! launch) (apply! launch))
        additive (-> running
                     (apply! {:op :effect-selection/configure :modes {:solo :additive :mute :additive}})
                     (apply! {:op :effect-selection/toggle :control :solo :selector {:instance-ids ["0:1" "0:3"]}})
                     (apply! {:op :effect-selection/toggle :control :mute :selector {:instance-ids ["0:4"]}}))
        stored-modes (get-in additive [:settings :effect-selection])]
    (testing "an exclusive toggle replaces an additive selection in one commit"
      (let [{:keys [model ack events]} (toggle-result additive {:control :solo :mode :exclusive
                                                                :selector {:instance-ids ["0:2"]}})
            change {:control :solo :mode :exclusive :instance-ids ["0:2"]
                    :changed-instance-ids ["0:1" "0:2" "0:3"] :selected-instance-ids ["0:2"]}]
        (is (= :accepted (:status ack)))
        (is (= (inc (:revision additive)) (:revision ack) (:revision model)) "One revision, one commit")
        (is (= change (select-keys ack (keys change))))
        (is (= [(assoc change :type :effect-selection/changed)] events) "One event for the whole replacement")
        (is (= ["0:2"] (selected-ids model :soloed?)))
        (is (= ["0:4"] (selected-ids model :muted?)) "An exclusive Solo leaves Mute alone")
        (is (= ["0:2"] (get-in (views/snapshot model) [:effect-selection :included-instance-ids])))
        (is (= stored-modes (get-in model [:settings :effect-selection])
               (get-in (views/snapshot model) [:effect-selection :modes]))
            "The override does not change the stored modes")
        (testing "a later toggle without a mode uses the stored additive mode"
          (is (= ["0:2" "0:3"] (selected-ids (apply! model {:op :effect-selection/toggle :control :solo
                                                           :selector {:instance-ids ["0:3"]}})
                                             :soloed?))))
        (testing "repeating it on exactly the selected targets clears the control"
          (let [cleared (toggle-result model {:control :solo :mode :exclusive :selector {:instance-ids ["0:2"]}})]
            (is (= [] (get-in cleared [:ack :selected-instance-ids])))
            (is (= [] (selected-ids (:model cleared) :soloed?)))))
        (testing "a target already selected among others keeps only the targets"
          (let [kept (toggle-result additive {:control :solo :mode :exclusive :selector {:instance-ids ["0:3"]}})]
            (is (= ["0:1"] (get-in kept [:ack :changed-instance-ids])))
            (is (= ["0:3"] (selected-ids (:model kept) :soloed?)))))))
    (testing "an additive toggle adds while the configured mode is exclusive"
      (let [soloed (apply! running {:op :effect-selection/toggle :control :solo :selector {:instance-ids ["0:3"]}})
            {:keys [model ack]} (toggle-result soloed {:control :solo :mode :additive :selector {:instance-ids ["0:1"]}})]
        (is (= :additive (:mode ack)))
        (is (= ["0:1" "0:3"] (selected-ids model :soloed?)))
        (is (= {:solo :exclusive :mute :exclusive} (get-in (views/snapshot model) [:effect-selection :modes])))
        (is (= ["0:3"] (selected-ids (apply! model {:op :effect-selection/toggle :control :solo
                                                   :selector {:instance-ids ["0:3"]}})
                                     :soloed?))
            "The next toggle without a mode is exclusive again")))
    (testing ":additive? keeps its meaning alone, and false defers to :mode"
      (let [soloed (apply! running {:op :effect-selection/toggle :control :solo :selector {:instance-ids ["0:3"]}})
            outcome (fn [operation]
                      (let [{:keys [model ack]} (toggle-result soloed (merge {:control :solo :selector {:instance-ids ["0:1"]}}
                                                                             operation))]
                        [(:mode ack) (selected-ids model :soloed?)]))]
        (is (= [:additive ["0:1" "0:3"]] (outcome {:additive? true}) (outcome {:mode :additive})
               (outcome {:mode :additive :additive? true}) (outcome {:mode :additive :additive? false}))
            ":additive? false means no modifier, so :mode decides")
        (is (= [:exclusive ["0:1"]] (outcome {}) (outcome {:additive? false}) (outcome {:mode :exclusive})
               (outcome {:mode :exclusive :additive? false})))))
    (testing "nothing matching leaves the selection unchanged"
      (let [{:keys [model ack events]} (toggle-result additive {:control :solo :mode :exclusive
                                                                :selector {:categories [:movement]}})]
        (is (= :accepted (:status ack)))
        (is (= [] (:instance-ids ack) (:changed-instance-ids ack)))
        (is (= ["0:1" "0:3"] (:selected-instance-ids ack) (selected-ids model :soloed?)))
        (is (empty? events))))
    (testing "invalid or contradictory modes are rejected without a change"
      (doseq [[operation code] [[{:mode :exclusive :additive? true} :invalid-value]
                                [{:mode :replace} :invalid-value]
                                [{:mode "exclusive"} :invalid-value]
                                [{:mode nil} :invalid-value]
                                [{:mode :exclusive :selector {:instance-ids ["0:2" "0:99"]}} :unknown-instance]]]
        (let [result (toggle-result additive (merge {:control :solo :selector {:instance-ids ["0:2"]}} operation))]
          (is (= :rejected (get-in result [:ack :status])) (pr-str operation))
          (is (= code (get-in result [:ack :code])) (pr-str operation))
          (is (identical? additive (:model result)))
          (is (empty? (:events result))))))))

(deftest effect-selection-reads-only-supported-defaults-from-previous-show-settings
  (doseq [[settings expected] [["legacy setting" {:solo :exclusive :mute :exclusive}]
                               [{:solo :additive :mute :unknown :unused :value}
                                {:solo :additive :mute :exclusive}]]]
    (let [show (model/new-show {:settings {:effect-selection settings}})]
      (is (= expected (get-in (views/snapshot show) [:effect-selection :modes]))))))

(deftest reorder-uses-captured-launch-ids-and-preserves-chronology
  (let [launch {:op :cue/launch :cue-id :red}
        show (-> (configured)
                 (apply! launch)
                 (apply! (assoc launch :launch {:params {:level 0.7}}))
                 (apply! launch)
                 (apply! (assoc launch :launch {:priority 10})))
        move {:op :instance/move-after :instance-id "0:1" :after-instance-id "0:3"
              :expected-revision (:revision show)}
        cmd (command show move)
        result (model/apply-command show cmd)
        moved (:model result)
        ids ["0:2" "0:3" "0:1" "0:4"]]
    (is (= :accepted (get-in result [:ack :status])))
    (is (= ids (get-in result [:ack :instance-ids])))
    (is (= [{:type :instances/reordered :instance-ids ids}] (:events result)))
    (is (= ids (mapv :id (:instances (views/snapshot moved)))))
    (is (= ["0:1" "0:2" "0:3" "0:4"] (:instances (views/cue-view moved :red))))
    (is (= (:instances show) (update-vals (:instances moved) #(dissoc % :render-order))))
    (is (identical? (get-in show [:instances "0:4"]) (get-in moved [:instances "0:4"])))
    (is (= {:model moved :ack (:ack result) :events []} (model/apply-command moved cmd)))
    (is (= ["0:2" "0:3" "0:1" "0:5" "0:4"]
           (mapv :id (:instances (views/snapshot (apply! moved launch))))))
    (is (= ids (mapv :id (:instances (views/snapshot (model/new-show moved))))))
    (let [after-release (apply! moved {:op :instance/end :instance-id "0:3"})
          relaunched (-> after-release (apply! {:op :instance/remove :instance-id "0:3"}) (apply! launch))]
      (doseq [[m op expected] [[moved move :stale-revision]
                               [after-release (dissoc move :expected-revision) :instance-not-running]
                               [relaunched (dissoc move :expected-revision) :unknown-instance]]]
        (let [rejected (model/apply-command m (command m op))]
          (is (= expected (get-in rejected [:ack :code])))
          (is (identical? m (:model rejected)))
          (is (empty? (:events rejected))))))))

(deftest standalone-cross-tier-reorder-preserves-authored-priority-and-accepts-an-existing-position
  (let [launch (fn [show priority]
                 (apply! show {:op :cue/launch :cue-id :red :launch {:priority priority}}))
        show (reduce launch (configured) [0 0 10 10 20])
        move (fn [model source target]
               (model/apply-command model (command model {:op :instance/move-after
                                                          :instance-id source :after-instance-id target})))
        adjacent (move show "0:3" "0:2")
        up (move show "0:1" "0:3")
        moved (:model up)
        down (move moved "0:1" "0:2")]
    (is (= :accepted (get-in adjacent [:ack :status])))
    (is (empty? (:events adjacent)))
    (is (identical? (:instances show) (get-in adjacent [:model :instances])))
    (is (= ["0:2" "0:3" "0:1" "0:4" "0:5"] (get-in up [:ack :instance-ids])))
    (is (= (assoc (get-in show [:instances "0:1"]) :render-priority 10 :render-order 1)
           (get-in moved [:instances "0:1"])))
    (is (identical? (get-in show [:instances "0:5"]) (get-in moved [:instances "0:5"])))
    (is (= ["0:2" "0:3" "0:1" "0:4" "0:6" "0:5"]
           (mapv :id (:instances (views/snapshot (launch moved 10))))))
    (is (= ["0:2" "0:1" "0:3" "0:4" "0:5"] (get-in down [:ack :instance-ids])))
    (is (nil? (get-in down [:model :instances "0:1" :render-priority])))))

(deftest setting-active-priority-appends-in-the-destination-tier-and-keeps-launch-state
  (let [launch (fn [show priority]
                 (apply! show {:op :cue/launch :cue-id :red :launch {:priority priority}}))
        show (-> (reduce launch (configured) [-5 10 10 20])
                 (apply! {:op :instance/move-after :instance-id "0:2" :after-instance-id "0:3"})
                 (assoc-in [:instances "0:1" :state] {:ticks 17}))
        op {:op :instance/set-priority :instance-id "0:1" :priority 10.0}
        cmd (command show op)
        up (model/apply-command show cmd)
        moved (:model up)
        ids ["0:3" "0:2" "0:1" "0:4"]]
    (is (= {:status :accepted :instance-id "0:1" :render-priority 10.0 :instance-ids ids}
           (select-keys (:ack up) [:status :instance-id :render-priority :instance-ids])))
    (is (= [{:type :instances/reordered :instance-ids ids}] (:events up)))
    (is (= (get-in show [:instances "0:1"])
           (dissoc (get-in moved [:instances "0:1"]) :render-priority :render-order)))
    (is (= ids (mapv :id (instance-order/ordered (model/new-show moved)))))
    (is (every? instance-order/valid-render-position? (vals (:instances moved))))
    (is (= ["0:3" "0:2" "0:1" "0:5" "0:4"]
           (mapv :id (instance-order/ordered (launch moved 10)))))
    (is (= {:model moved :events [] :ack (:ack up)} (model/apply-command moved cmd)))
    (let [same-position (model/apply-command moved (command moved (assoc op :instance-id "0:4" :priority 30)))]
      (is (= ids (get-in same-position [:ack :instance-ids])))
      (is (= 30 (get-in same-position [:ack :render-priority])))
      (is (= [{:type :instances/reordered :instance-ids ids}] (:events same-position))))
    (let [same (model/apply-command moved (command moved (assoc op :priority 10)))
          down (apply! moved (assoc op :priority -5))]
      (is (identical? (:instances moved) (get-in same [:model :instances])))
      (is (empty? (:events same)))
      (is (= ["0:1" "0:3" "0:2" "0:4"] (mapv :id (instance-order/ordered down))))
      (is (not (contains? (get-in down [:instances "0:1"]) :render-priority))))))

(deftest mixed-numeric-priorities-share-command-view-and-render-order
  (let [launch (fn [show priority]
                 (apply! show {:op :cue/launch :cue-id :red :launch {:priority priority}}))
        set-priority (fn [show priority]
                       (apply! show {:op :instance/set-priority :instance-id "0:1" :priority priority}))
        show (-> (configured) (launch 0.25M) (set-priority 1/3))
        mixed (reduce launch show [0.333333333333333333M 0.5M 1/2 0.5 1/3 0.3333333333333333])
        view (views/snapshot mixed)
        moved (apply! mixed {:op :instance/move-after :instance-id "0:3" :after-instance-id "0:5"})
        restored (model/new-show moved)
        compile-effect (fn [_]
                         #(update % :assignments conj {:target-id :pixel :attribute :dimmer
                                                       :value 0.5 :blend :replace}))
        frame (engine/advance restored {:time-ms 0}
                              compile-effect
                              (fn [f prepared] (reverse (mapv f prepared))))
        cleared (set-priority restored 1/4)]
    (is (= 1/3 (get-in show [:instances "0:1" :render-priority])))
    (is (= ["0:7" "0:2" "0:1" "0:6" "0:3" "0:4" "0:5"] (mapv :id (:instances view))))
    (is (= ["0:1" "0:7" "0:2" "0:6" "0:3" "0:4" "0:5"]
           (get-in view [:cues 0 :instances])
           (get-in view [:groups 0 :instance-ids])))
    (is (= ["0:7" "0:2" "0:1" "0:6" "0:4" "0:5" "0:3"]
           (mapv :id (instance-order/ordered restored))
           (mapv #(get-in % [:source :instance-id]) (:contributions frame))))
    (is (not (contains? (get-in moved [:instances "0:3"]) :render-priority)))
    (is (= 0.25M (get-in cleared [:instances "0:1" :priority])))
    (is (not (contains? (get-in cleared [:instances "0:1"]) :render-priority)))
    (is (= ["0:1" "0:7" "0:2" "0:6" "0:4" "0:5" "0:3"] (mapv :id (instance-order/ordered cleared))))))

(deftest setting-active-priority-moves-the-native-unit-and-rejects-invalid-targets
  (let [launch (fn [show priority source]
                 (apply! show {:op :cue/launch :cue-id :red :launch {:priority priority} :source source}))
        show (-> (configured)
                 (launch 0 {:adapter :test :native-layer {:id :macro :member 0}})
                 (launch 1 :test)
                 (launch 2 {:adapter :test :native-layer {:id :macro :member 1}})
                 (apply! {:op :instance/end :instance-id "0:1"}))
        op {:op :instance/set-priority :instance-id "0:3" :priority 7/2}
        up (model/apply-command show (command show op))
        moved (:model up)]
    (is (= :accepted (get-in up [:ack :status])))
    (is (= ["0:2" "0:1" "0:3"] (mapv :id (instance-order/ordered moved))))
    (doseq [id ["0:1" "0:3"]]
      (let [instance (get-in moved [:instances id])]
        (is (= 7/2 (:render-priority instance)))
        (is (= (get-in show [:instances id]) (dissoc instance :render-priority :render-order)))))
    (doseq [[payload code] [[{:instance-id "0:1"} :instance-not-running]
                            [{:instance-id "0:99"} :unknown-instance]
                            [{:epoch 1} :stale-epoch]
                            [{:expected-revision (dec (:revision show))} :stale-revision]
                            [{:priority nil} :invalid-priority]
                            [{:priority "3"} :invalid-priority]
                            [{:priority Double/NaN} :invalid-priority]
                            [{:priority Double/POSITIVE_INFINITY} :invalid-priority]]]
      (let [rejected (model/apply-command show (command show (merge op payload)))]
        (is (= code (get-in rejected [:ack :code])))
        (is (identical? show (:model rejected)))
        (is (empty? (:events rejected)))))))

(deftest seeded-shuffle-preserves-priorities-and-pins-releasing-and-layer-slots
  (let [launch {:op :cue/launch :cue-id :red}
        show (-> (reduce (fn [m priority] (apply! m (assoc launch :launch {:priority priority})))
                         (configured) [0 0.0 0 0 0 0 0 3 3 3])
                 (apply! {:op :instance/end :instance-id "0:3"})
                 (assoc-in [:instances "0:5" :source] {:adapter :test :native-layer {:id :macro :member 0}}))
        shuffled (fn [seed] (model/apply-command show (command show {:op :instances/shuffle :seed seed})))
        result (shuffled 31)
        ids (get-in result [:ack :instance-ids])]
    (is (= :accepted (get-in result [:ack :status])))
    (is (= result (shuffled 31)))
    (is (not= ids (get-in (shuffled 37) [:ack :instance-ids])))
    (is (= ["0:3" "0:5"] (mapv ids [2 4])))
    (is (= #{"0:8" "0:9" "0:10"} (set (subvec ids 7))))
    (is (= (:instances show) (update-vals (get-in result [:model :instances]) #(dissoc % :render-order))))
    (is (= :invalid-seed (get-in (shuffled 9223372036854775808N) [:ack :code])))))

(deftest reorder-rejects-ambiguous-compound-positions-atomically
  (let [launch {:op :cue/launch :cue-id :red}
        show (-> (configured)
                 (apply! (assoc launch :source {:adapter :test :native-layer {:id :a :member 0}}))
                 (apply! launch)
                 (apply! (assoc launch :source {:adapter :test :native-layer {:id :a :member 1}}))
                 (apply! launch))
        mixed (assoc-in show [:instances "0:3" :priority] 1)]
    (doseq [[m source target code] [[show "0:1" "0:3" :same-render-unit]
                                    [show "0:4" "0:1" :interleaved-native-layer]
                                    [mixed "0:4" "0:1" :priority-mismatch]]]
      (let [result (model/apply-command m (command m {:op :instance/move-after
                                                       :instance-id source :after-instance-id target}))]
        (is (= code (get-in result [:ack :code])))
        (is (identical? m (:model result)))
        (is (empty? (:events result)))))))

(deftest construction-is-inert-and-validates-basic-shape
    (is (= {:bpm 120 :playing? true :beat 0.0 :meter {:beats-per-bar 4 :bars-per-phrase 4}}
           (:transport (model/new-show))))
  (is (= {} (:instances (model/new-show))))
  (doseq [options [{:history-limit 0} {:epoch -1} {:revision 0.5} {:time-ms Double/NaN}
                   {:master 2} {:blackout? :yes} {:instances []} {:show-id nil}]]
    (is (thrown? clojure.lang.ExceptionInfo (model/new-show options)))))

(deftest publication-captures-versions-and-validates-cues
  (let [first-show (configured)
        second-show (apply! first-show {:op :registry/publish :kind :effects
                                       :definition (assoc effect :version 2)})]
    (is (= effect (get-in second-show [:registry :versions [:effects :wash 1]])))
    (is (= 2 (get-in second-show [:registry :effects :wash :version])))
    (is (= 3 (get-in second-show [:registry :revision])))
    (is (= 3 (get-in (apply! second-show {:op :registry/publish :kind :effects
                                         :definition (assoc effect :version 2)})
                     [:registry :revision])))
    (is (= 1 (get-in second-show [:registry :cues :red :version])))
    (is (= :unknown-effect
           (get-in (model/apply-command second-show
                       (command second-show {:op :cue/put :cue {:id :bad :effect-id :missing}})) [:ack :code])))
    (is (= :stale-definition-version
           (get-in (model/apply-command second-show
                       (command second-show {:op :registry/publish :kind :effects :definition effect})) [:ack :code])))
    (is (= 2 (get-in (apply! first-show {:op :cue/put :cue {:id :red :effect-id :wash}})
                     [:registry :cues :red :version])))))

(defn- publish-code [show definition]
  (get-in (model/apply-command show (command show {:op :registry/publish :kind :effects :definition definition}))
          [:ack :status]))

(deftest publication-advances-past-every-archived-version-however-the-archive-changed
  ;; tolgraven/tolglow#784: the archive's latest versions are indexed once and
  ;; reused while :versions is the same map, so each check must still see
  ;; archives other code replaced, emptied or extended.
  (let [v3 (-> (configured)
               (apply! {:op :registry/publish :kind :effects :definition (assoc effect :version 2)})
               (apply! {:op :registry/publish :kind :effects :definition (assoc effect :version 3)}))
        changed (fn [version] (assoc effect :version version :duration-ms 600))]
    (testing "the index describes the archive it was built from"
      (let [{:keys [versions latest]} (::model/version-index (meta (:registry v3)))]
        (is (identical? (get-in v3 [:registry :versions]) versions))
        (is (= 3 (get latest [:effects :wash])))
        (is (= 1 (get latest [:cues :red])))))
    (testing "a current revision set back by hand still leaves its archive"
      (let [show (assoc-in v3 [:registry :effects :wash] effect)]
        (is (= :rejected (publish-code show (changed 3))))
        (is (= :accepted (publish-code show (changed 4))))))
    (testing "an archive emptied by hand frees its versions"
      (let [show (-> v3
                     (assoc-in [:registry :effects :wash] (assoc effect :version 2))
                     (update-in [:registry :versions] dissoc [:effects :wash 3]))]
        (is (= :accepted (publish-code show (changed 3))))))
    (testing "an archive extended by hand is respected"
      (let [show (assoc-in v3 [:registry :versions [:effects :wash 9]] (assoc effect :version 9))]
        (is (= :rejected (publish-code show (changed 5))))
        (is (= :accepted (publish-code show (changed 10))))))
    (testing "a registry built without the index"
      (let [show (update v3 :registry #(with-meta % nil))]
        (is (= :rejected (publish-code show (changed 3))))
        (is (= :accepted (publish-code show (changed 4))))))
    (testing "an unversioned cue takes the version after its archive"
      (let [show (-> v3
                     (assoc-in [:registry :versions [:cues :red 6]] {:id :red :version 6 :effect-id :wash})
                     (apply! {:op :cue/put :cue {:id :red :effect-id :wash}}))]
        (is (= 7 (get-in show [:registry :cues :red :version])))))))

(deftest malformed-input-is-a-rejection-not-an-exception-or-partial-update
  (let [show (configured)]
    (doseq [operation [{:op :cue/launch :cue-id :red :launch {:params 3}}
                       {:op :cue/launch :cue-id :red :launch []}
                       {:op :cue/put :cue 5}
                       {:op :registry/publish :kind :bogus :definition effect}
                       {:op :registry/publish :kind :effects :definition (assoc effect :version 2 :params {:x {:type :enum :default 1 :values 7}})}
                       {:op :master/set :value Double/NaN}
                       {:op :master/set :value 2}
                       {:op :blackout/set :value 1}
                       {:op :transport/set :transport {:other :value}}
                       {:op :transport/set :transport {:bpm 0}}]]
      (let [result (model/apply-command show (command show operation))]
        (is (= :rejected (get-in result [:ack :status])) (str operation))
        (is (identical? show (:model result)))
        (is (empty? (:events result))))))
  (is (= :invalid-command (get-in (model/apply-command (model/new-show) nil) [:ack :code]))))

(deftest effect-edits-preserve-dependent-cue-presets
  (let [pin {:id :pinned :effect-id :wash :effect-version 1 :saved-params {:level 0.9}}
        show (-> (configured)
                 (apply! {:op :cue/put :cue pin})
                 (apply! {:op :cue/put :cue {:id :saved :effect-id :wash :saved-params {:level 0.8}}})
                 (apply! {:op :cue/launch :cue-id :red}))
        edit {:op :registry/publish :kind :effects
              :definition (-> effect (assoc :version 2) (assoc-in [:params :level :bounds] [0 0.5]))}
        rejected (model/apply-command show (command show edit))
        repaired (-> show
                     (apply! {:op :cue/put :cue {:id :red :effect-id :wash :params {:level 0.4}}})
                     (apply! {:op :cue/delete :cue-id :saved})
                     (apply! edit))
        launch (model/apply-command repaired (command repaired {:op :cue/launch :cue-id :pinned}))]
    (is (= :incompatible-cue-presets (get-in rejected [:ack :code])))
    (is (= #{[:cues :red :params :level] [:cues :saved :saved-params :level]}
           (set (map :path (get-in rejected [:ack :details :errors])))))
    (is (identical? show (:model rejected)))
    (is (empty? (:events rejected)))
    (is (= 2 (get-in repaired [:registry :effects :wash :version])))
    (is (= 0.9 (get-in launch [:model :instances (get-in launch [:ack :instance-id]) :params :level])))))

(deftest narrowing-color-component-bounds-checks-the-cue-preset
  (let [show (apply! (configured) {:op :cue/put :cue {:id :accent :effect-id :wash
                                                       :effect-version false
                                                       :saved-params {:color [0.7 0.2 0.1]}}})
        revised (-> effect (assoc :version 2)
                    (assoc-in [:params :color] {:type :color :bounds [0 0.5] :default [0.5 0 0]}))
        result (model/apply-command show (command show {:op :registry/publish :kind :effects
                                                        :definition revised}))]
    (is (= [[:cues :accent :saved-params :color]] (mapv :path (get-in result [:ack :details :errors]))))
    (is (identical? show (:model result)))))

(deftest launch-uses-defaults-overrides-and-captured-version
  (let [show (configured)
        result (model/apply-command show
                 (command show {:op :cue/launch :cue-id :red :time-ms 10
                                :gesture-id "press-1"
                                :launch {:mode :one-shot :params {:level 0.8}}}))
        id (get-in result [:ack :instance-id])
        instance (get-in result [:model :instances id])]
    (is (string? id))
    (is (= {:level 0.8 :color [1 0 0] :enabled true :count 2 :shape :sine} (:params instance)))
    (is (= effect (:definition instance)))
    (is (= 1 (:effect-version instance)))
    (is (= 500 (:duration-ms instance)))
    (is (= 100 (:release-duration-ms instance)))
    (is (= 10 (:started-at-ms instance)))
    (is (= :pinned (:reload-policy instance)))
    (is (= "press-1" (:gesture-id instance)))
    (is (= :test (:source instance)))
    (is (= :running (:phase instance)))
    (is (= 3 (get-in result [:ack :revision])))
    (is (= result (model/apply-command show (command show {:op :cue/launch :cue-id :red :time-ms 10
                                                         :gesture-id "press-1" :launch {:mode :one-shot :params {:level 0.8}}}))))))

(deftest persistent-and-held-cues-do-not-inherit-expiry
  (doseq [mode [:persistent :held]]
    (let [show (apply! (configured) {:op :cue/launch :cue-id :red :launch {:mode mode}})
          instance (first (vals (:instances show)))]
      (is (not (contains? instance :duration-ms)))
      (is (= mode (:launch-mode instance))))))

(deftest timed-launch-and-reload-options-are-validated
  (let [show (-> (model/new-show)
                 (apply! {:op :registry/publish :kind :effects :definition (dissoc effect :duration-ms)})
                 (apply! {:op :cue/put :cue {:id :red :effect-id :wash}}))]
    (doseq [launch [{:mode :one-shot} {:mode :timed :duration-ms -1}
                   {:mode :wat} {:reload-policy :wat} {:release-duration-ms -1}]]
      (is (= :rejected (get-in (model/apply-command show (command show {:op :cue/launch :cue-id :red :launch launch})) [:ack :status]))))
    (is (= 200 (:duration-ms (first (vals (:instances (apply! show {:op :cue/launch :cue-id :red :launch {:mode :timed :duration-ms 200}})))))))))

(deftest parameter-writes-use-captured-schema-and-reject-invalid-values
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        updated (apply! show {:op :param/set :instance-id id :param :level :value 0.9})]
    (is (= 0.9 (get-in updated [:instances id :params :level])))
    (doseq [[param value] [[:level 2] [:count 1.5] [:shape :square] [:enabled :yes]
                          [:color [1 0 0 1]] [:missing 0] [:level Double/NaN]]]
      (let [result (model/apply-command show (command show {:op :param/set :instance-id id :param param :value value}))]
        (is (= :invalid-params (get-in result [:ack :code])))
        (is (= show (:model result)))))))

(def ^:private studio-operator {:operator-id "studio-panel"})

(defn- operator-command [show {:keys [op] :as operation}]
  (command show (if (#{:history/undo :history/redo :history/select} op)
                  (merge {:expected-history-position (get-in show [:control :edit-history :position] 0)} operation)
                  operation)))

(defn- operator! [show operation]
  (let [{:keys [model ack]} (model/apply-command show (operator-command show operation) studio-operator)]
    (when-not (= :accepted (:status ack))
      (throw (ex-info "Operator command rejected" ack)))
    model))

(defn- knob [id param gesture-id]
  {:instance-id id :param param :control-id :knob :gesture-id gesture-id})

(defn- turn! [show gesture value]
  (-> show
      (operator! (assoc gesture :op :gesture/begin))
      (operator! (assoc gesture :op :gesture/sample :sequence 1 :value value))
      (operator! (assoc gesture :op :gesture/end :last-sequence 1))))

(deftest operator-edits-use-separate-authority-and-existing-receipts
  (let [show (events/begin (apply! (configured) {:op :cue/launch :cue-id :red}))
        id (first (keys (:instances show)))
        gesture (assoc (knob id :level :gesture-a)
                       :source {:adapter :forged :operator-id "studio-panel"} :actor "forged")
        begin-command (command show (assoc gesture :op :gesture/begin))
        forged (model/apply-command show begin-command)
        started (operator! show (assoc gesture :op :gesture/begin))
        value-command (command started (assoc gesture :op :gesture/sample :sequence 1 :value 0.8))
        {:keys [model ack] :as sampled} (model/apply-command started value-command studio-operator)
        duplicate (model/apply-command model value-command studio-operator)
        replay-forged (model/apply-command model value-command)
        replay-other (model/apply-command model value-command {:operator-id "other-panel"})
        ended (operator! model (assoc gesture :op :gesture/end :last-sequence 1
                                     :target-display {:cue-id :forged :cue-label "Forged"}))
        undone (operator! ended {:op :history/undo :expected-cursor 1})
        ordinary (apply! show (assoc gesture :op :param/set :value 0.7))]
    (is (= :operator-required (get-in forged [:ack :code])))
    (is (identical? show (:model forged)))
    (is (= 0.8 (get-in model [:instances id :params :level])))
    (is (= 0 (get-in model [:control :edit-history :cursor])))
    (is (= [{:type :param/changed :instance-id id :param :level :value 0.8}] (:events sampled)))
    (is (= {:kind :command :id "studio-panel"} (:emitter (last (events/pending model)))))
    (is (= ack (:ack duplicate)))
    (is (identical? model (:model duplicate)))
    (is (empty? (:events duplicate)))
    (is (= :operator-required (get-in replay-forged [:ack :code])))
    (is (= :command-id-conflict (get-in replay-other [:ack :code])))
    (is (= "studio-panel" (get-in ended [:control :edit-history :nodes 1 :actor])))
    (is (= {:cue-id :red :cue-label "red" :effect-id :wash :effect-label "wash"}
           (get-in ended [:control :edit-history :nodes 1 :target-display])))
    (is (= 0.6 (get-in undone [:instances id :params :level])))
    (is (= 0.7 (get-in ordinary [:instances id :params :level])))
    (is (nil? (get-in ordinary [:control :edit-history])))))

(deftest unrelated-parameters-undo-after-an-external-aba-write
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        target [:instance-param id :level]
        edits (-> show (turn! (knob id :level :gesture-a) 0.8)
                       (turn! (knob id :count :gesture-b) 4))
        repeated (apply! edits {:op :param/set :instance-id id :param :level :value 0.8})
        automated (-> repeated
                      (apply! {:op :param/set :instance-id id :param :level :value 0.7})
                      (apply! {:op :param/set :instance-id id :param :level :value 0.8}))
        separate-undo (operator! automated {:op :history/undo :expected-cursor 2})
        conflict (model/apply-command separate-undo
                   (operator-command separate-undo {:op :history/undo :expected-cursor 1}) studio-operator)]
    (is (= 0 (get-in repeated [:control :edit-history :generations target])))
    (is (= 2 (get-in automated [:control :edit-history :generations target])))
    (is (= 2 (get-in separate-undo [:instances id :params :count])))
    (is (= 0.8 (get-in separate-undo [:instances id :params :level])))
    (is (= :history-conflict (get-in conflict [:ack :code])))
    (is (= "A parameter changed after this edit was recorded. History kept the current value."
           (get-in conflict [:ack :message])))
    (is (= target (get-in conflict [:ack :details :target])))
    (is (identical? separate-undo (:model conflict)))
    (is (empty? (:events conflict)))))

(deftest canceled-edits-preserve-redo-and-validate-samples
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        target [:instance-param id :count]
        undone (-> show (turn! (knob id :count :gesture-a) 4)
                   (operator! {:op :history/undo :expected-cursor 1}))
        gesture (knob id :count :gesture-b)
        open (operator! undone (assoc gesture :op :gesture/begin))
        sample (assoc gesture :op :gesture/sample :sequence 1 :value 3)
        invalid (model/apply-command open (command open (assoc sample :value 3.5)) studio-operator)
        other (model/apply-command open (command open sample) {:operator-id "other-panel"})
        sampled (operator! open sample)
        canceled (model/apply-command sampled (command sampled (assoc gesture :op :gesture/cancel))
                                      studio-operator)
        redone (operator! (:model canceled) {:op :history/redo :expected-cursor 0 :node-id 1})]
    (is (= :invalid-params (get-in invalid [:ack :code])))
    (is (identical? open (:model invalid)))
    (is (= :unknown-gesture (get-in other [:ack :code])))
    (is (identical? open (:model other)))
    (is (= 3 (get-in sampled [:instances id :params :count])))
    (is (= [{:type :param/changed :instance-id id :param :count :value 2}] (:events canceled)))
    (is (nil? (get-in canceled [:model :control :edit-history :open target])))
    (is (= 0 (get-in canceled [:ack :history-cursor])))
    (is (= 4 (get-in redone [:instances id :params :count])))
    (is (= 1 (get-in redone [:control :edit-history :cursor])))))

(deftest history-travel-validates-all-final-writes-before-commit
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        edits (-> show (turn! (knob id :level :gesture-a) 0.8)
                       (turn! (knob id :count :gesture-b) 4))
        selection {:op :history/select :expected-cursor 2 :node-id 0}
        valid (model/apply-command edits (operator-command edits selection) studio-operator)
        reloaded (assoc-in edits [:instances id :definition :params :level :bounds] [0.7 1.0])
        invalid (model/apply-command reloaded (operator-command reloaded selection) studio-operator)]
    (is (= :accepted (get-in valid [:ack :status])))
    (is (= [:count :level] (mapv :param (:events valid))))
    (is (= 0 (get-in valid [:model :control :edit-history :cursor])))
    (is (= :invalid-params (get-in invalid [:ack :code])))
    (is (identical? reloaded (:model invalid)))
    (is (empty? (:events invalid)))
    (is (= 4 (get-in (:model invalid) [:instances id :params :count])))
    (is (= 2 (get-in (:model invalid) [:control :edit-history :cursor])))))

(deftest temporary-gestures-validate-native-values-and-project-an-owned-restoration
  (let [cases [[:color {:type :color} [1 0 0] [0.2 0.3 0.4] [2 0 0]]
               [:position {:type :vector :size 3 :bounds [-1 1]} [0 0 0] [0.3 0.4 -0.2] [0 1]]
               [:span {:type :range :bounds [0 1]} [0.2 0.8] [0.3 0.8] [0.8 0.3]]
               [:shape {:type :enum :values [{:signal :sine} nil]} {:signal :sine} nil :other]
               [:enabled {:type :boolean} true false :yes]
               [:count {:type :integer :bounds [1 8]} 2 4 4.5]
               [:period {:type :number :bounds [0 2]} 1/3 5/11 :fraction]]
        schemas (into {} (map (fn [[param schema baseline]] [param (assoc schema :default baseline)])) cases)
        show (-> (model/new-show)
                 (apply! {:op :registry/publish :kind :effects :definition (update effect :params merge schemas)})
                 (apply! {:op :cue/put :cue {:id :red :effect-id :wash}})
                 (apply! {:op :cue/launch :cue-id :red}))
        id (first (keys (:instances show)))
        propose (fn [model op] (model/apply-command model (command model op) studio-operator))]
    (doseq [[param {:keys [type]} baseline live invalid] cases]
      (testing (name type)
        (let [gesture (knob id param :temporary)
              begin (assoc gesture :op :gesture/begin)
              sample (assoc gesture :op :gesture/sample :sequence 1 :value live)
              cancel (assoc gesture :op :gesture/cancel)
              target [:instance-param id param]
              path [:instances id :params param]
              started (operator! show (assoc begin :temporary? true))
              sampled (operator! started sample)
              rejected (propose started (assoc sample :value invalid))
              saved (model/settle-temporary-gestures-for-save sampled)
              canceled (operator! sampled cancel)]
          (when-not (#{:number :integer} type)
            (is (= :target-unavailable (get-in (propose show begin) [:ack :code]))))
          (is (= :invalid-value (get-in rejected [:ack :code])))
          (is (identical? started (:model rejected)))
          (is (= :invalid-value (get-in (propose started (dissoc sample :value)) [:ack :code])))
          (is (= live (get-in sampled path)))
          (is (= :temporary-gesture (get-in (propose sampled (assoc gesture :op :gesture/end :last-sequence 1)) [:ack :code])))
          (is (= baseline (get-in (:model saved) path) (get-in canceled path)))
          (is (= live (get-in sampled path)))
          (is (= baseline (get-in saved [:settled target :before])))
          (is (empty? (get-in canceled [:control :edit-history :open])))
          (is (= {0 {:parent nil}} (:nodes (model/edit-history-snapshot sampled))
                                 (get-in canceled [:control :edit-history :nodes]))))))))

(deftest temporary-color-owns-the-whole-value-generation
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        gesture (knob id :color :temporary)
        path [:instances id :params :color]
        target [:instance-param id :color]
        varied [0.4 0 0]
        live (-> show (operator! (assoc gesture :op :gesture/begin :temporary? true))
                 (operator! (assoc gesture :op :gesture/sample :sequence 1 :value varied)))
        changed (apply! live {:op :param/set :instance-id id :param :color :value [0.4 0 0.1]})
        repeated (apply! changed {:op :param/set :instance-id id :param :color :value varied})
        evolved (model/track-parameter-generations live (assoc-in live path [0.4 0.1 0]))
        canceled (model/apply-command repeated (command repeated (assoc gesture :op :gesture/cancel)) studio-operator)]
    (is (= 2 (get-in repeated [:control :edit-history :generations target])))
    (is (= 1 (get-in evolved [:control :edit-history :generations target])))
    (is (= :history-conflict (get-in canceled [:ack :discarded])))
    (is (= varied (get-in (:model (model/settle-temporary-gestures-for-save repeated)) path)))
    (is (= varied (get-in (:model canceled) path)))
    (is (empty? (get-in canceled [:model :control :edit-history :open])))))

(deftest history-generations-follow-retention-and-clear-on-restart
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        first-edit (turn! show (knob id :level :gesture-a) 0.8)
        pruned (turn! (assoc-in first-edit [:control :edit-history :limit] 2)
                      (knob id :count :gesture-b) 4)
        open (operator! pruned (assoc (knob id :level :gesture-c) :op :gesture/begin))
        late-sample (command open (assoc (knob id :level :gesture-c) :op :gesture/sample
                                        :sequence 1 :value 0.9))
        restart (apply! open {:op :show/restart})
        rejected (model/apply-command restart late-sample studio-operator)
        root-undo (model/apply-command restart (operator-command restart {:op :history/undo :expected-cursor 0})
                                       studio-operator)]
    (is (= {[:instance-param id :count] 0} (get-in pruned [:control :edit-history :generations])))
    (is (seq (get-in open [:control :edit-history :open])))
    (is (nil? (get-in restart [:control :edit-history])))
    (is (= :stale-epoch (get-in rejected [:ack :code])))
    (is (= :at-history-root (get-in root-undo [:ack :code])))
    (is (identical? restart (:model root-undo)))))

(deftest an-evicted-undo-cannot-replay-after-redo-returns-to-the-same-tip
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        edited (turn! show (knob id :level :gesture-a) 0.8)
        undo (operator-command edited {:op :history/undo :expected-cursor 1})
        undone (model/apply-command edited undo studio-operator)
        redone (operator! (:model undone) {:op :history/redo :expected-cursor 0 :node-id 1})
        cached (model/apply-command redone undo studio-operator)
        evicted (reduce (fn [model _] (apply! model {:op :master/set :value 0.9})) redone (range 1024))
        replayed (model/apply-command evicted undo studio-operator)
        fresh (operator-command evicted {:op :history/undo :expected-cursor 1})
        incomplete (model/apply-command evicted (dissoc fresh :expected-history-position) studio-operator)
        disengaged (model/apply-command evicted fresh studio-operator)]
    (is (= 2 (get-in undone [:ack :history-position])))
    (is (= (:ack undone) (:ack cached)))
    (is (identical? redone (:model cached)))
    (is (nil? (get-in evicted [:control :history (:command-id undo)])))
    (is (= [1 3] ((juxt :cursor :position) (get-in evicted [:control :edit-history]))))
    (is (= 0.8 (get-in evicted [:instances id :params :level])))
    (doseq [result [replayed incomplete]]
      (is (= :stale-history-position (get-in result [:ack :code])))
      (is (identical? evicted (:model result)))
      (is (empty? (:events result))))
    (is (= [:accepted 0 4] ((juxt :status :history-cursor :history-position) (:ack disengaged))))
    (is (= 0.6 (get-in disengaged [:model :instances id :params :level])))))

(deftest releases-address-instance-and-do-not-reset-release-clock
  (let [show (-> (configured) (apply! {:op :cue/launch :cue-id :red})
                 (apply! {:op :cue/launch :cue-id :red}))
        [a b] (sort (keys (:instances show)))
        released (apply! show {:op :instance/end :instance-id a :time-ms 50})
        repeated (apply! released {:op :instance/end :instance-id a :time-ms 60})
        forced (apply! repeated {:op :instance/end :instance-id a :time-ms 70 :force? true})]
    (is (= :releasing (get-in released [:instances a :phase])))
    (is (= 50 (get-in repeated [:instances a :release-at-ms])))
    (is (= :running (get-in repeated [:instances b :phase])))
    (is (= #{b} (set (keys (:instances forced)))))
    (is (= :unknown-instance (get-in (model/apply-command forced (command forced {:op :instance/end :instance-id a})) [:ack :code])))))

(deftest retries-conflicts-and-bounded-history
  (let [show (configured {:history-limit 2})
        launch (command show {:op :cue/launch :cue-id :red})
        first-result (model/apply-command show launch)
        retry (model/apply-command (:model first-result) launch)
        conflict (model/apply-command (:model first-result) (assoc launch :cue-id :other))
        more (-> (:model first-result)
                 (apply! {:op :master/set :value 0.8})
                 (apply! {:op :master/set :value 0.7}))]
    (is (= (:ack first-result) (:ack retry)))
    (is (identical? (:model first-result) (:model retry)))
    (is (= [] (:events retry)))
    (is (= :command-id-conflict (get-in conflict [:ack :code])))
    (is (= 2 (count (get-in more [:control :history]))))
    (is (nil? (get-in more [:control :history (:command-id launch)])))))

(deftest history-holds-the-newest-receipts-across-many-trims
  ;; The order is trimmed as a view over its vector (afterglow.control.bounded),
  ;; so it must still be exactly the newest receipts, with the map to match.
  (let [limit 16
        show (configured {:history-limit limit})
        results (reductions (fn [m i] (apply! m {:op :master/set :value (/ (mod i 10) 10.0)})) show (range 200))
        final (last results)
        order (get-in final [:control :history-order])
        ids (fn [m] (mapv #(get-in m [:control :history % :command :command-id]) (get-in m [:control :history-order])))]
    (is (vector? order))
    (is (= limit (count order) (count (get-in final [:control :history]))))
    (is (= (set order) (set (keys (get-in final [:control :history])))))
    (is (= order (ids final)))
    (is (every? #(<= (count (get-in % [:control :history])) limit) results))
    (testing "a retry of an evicted receipt is a new command; one still held is a retry"
      (let [held (get-in final [:control :history (first order) :command])]
        (is (identical? final (:model (model/apply-command final held))))))))

(deftest revision-epoch-source-and-time-guards
  (let [show (configured)]
    (doseq [[change code] [[{:show-id :other} :wrong-show]
                           [{:epoch 9} :stale-epoch]
                           [{:expected-revision 0} :stale-revision]
                           [{:source nil} :invalid-command]
                           [{:time-ms -1} :invalid-time]]]
      (let [result (model/apply-command show (merge (command show {:op :master/set :value 0.5}) change))]
        (is (= code (get-in result [:ack :code])))
        (is (identical? show (:model result)))))
    (is (= :invalid-time (get-in (model/apply-command show (dissoc (command show {:op :cue/launch :cue-id :red}) :time-ms)) [:ack :code])))))

(deftest restart-invalidates-old-work-but-retains-authored-content
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        old-command (command show {:op :master/set :value 0.5})
        restarted (apply! show {:op :show/restart :time-ms 100})
        next-show (apply! restarted {:op :cue/launch :cue-id :red})]
    (is (= 1 (:epoch restarted)))
    (is (= {} (:instances restarted)))
    (is (= (:registry show) (:registry restarted)))
    (is (= :stale-epoch (get-in (model/apply-command restarted old-command) [:ack :code])))
    (is (= #{"1:1"} (set (keys (:instances next-show)))))))

(deftest pages-and-deletion-preserve-running-captured-definitions
  (let [show (-> (configured)
                 (apply! {:op :page/put :page {:id :main :cells {[0 0] :red [1 1] :red}}})
                 (apply! {:op :cue/launch :cue-id :red}))
        deleted (apply! show {:op :cue/delete :cue-id :red})]
    (is (= {} (get-in deleted [:pages :main :cells])))
    (is (= (:instances show) (:instances deleted)))
    (is (nil? (get-in deleted [:registry :cues :red])))
    (is (= :unknown-cue (get-in (model/apply-command deleted (command deleted {:op :cue/launch :cue-id :red})) [:ack :code])))
    (let [restored (apply! deleted {:op :cue/put :cue {:id :red :effect-id :wash :params {:level 0.2}}})]
      (is (= 2 (get-in restored [:registry :cues :red :version])))
      (is (= 0.6 (get-in restored [:registry :versions [:cues :red 1] :params :level]))))))

(deftest checked-page-cell-rejects-overlapping-edits-from-one-projection
  (let [show (-> (configured)
                 (apply! {:op :cue/put :cue {:id "red" :effect-id :wash}})
                 (apply! {:op :page/create :page {:id :main :cells {[0 0] :red}}})
                 (apply! {:op :page/create :page {:id "main" :cells {[0 0] :red}}}))
        edit {:op :page/set-cell :page-id :main :x 0 :y 0 :expected-cue-id :red}
        assign (command show (assoc edit :command-id :assign :source :studio :cue-id "red"))
        clear (command show (assoc edit :command-id :clear :source :push :cue-id nil))
        assigned (model/apply-command show assign)
        latest (:model assigned)
        rejected (model/apply-command latest clear)]
    (is (= :accepted (get-in assigned [:ack :status])))
    (is (= [{:type :page/changed :page-id :main}] (:events assigned)))
    (is (= "red" (pages/cue-id-at latest :main [0 0])))
    (is (= :red (pages/cue-id-at latest "main" [0 0])))
    (is (= :rejected (get-in rejected [:ack :status])))
    (is (= :stale-page-cell (get-in rejected [:ack :code])))
    (is (= {:page-id :main :x 0 :y 0 :expected-cue-id :red :actual-cue-id "red"}
           (get-in rejected [:ack :details])))
    (is (identical? latest (:model rejected)))
    (is (empty? (:events rejected)))
    (is (= {:model latest :ack (:ack assigned) :events []}
           (model/apply-command latest assign)))))

(deftest checked-page-cell-keeps-disjoint-edits-and-current-page-metadata
  (let [page {:id :main :name "Original" :configuration {:offset [0 1]}
              :cells {[0 0] :red [2 3] :red}}
        show (-> (configured)
                 (apply! {:op :cue/put :cue {:id :blue :effect-id :wash}})
                 (apply! {:op :page/create :page page}))
        edit {:op :page/set-cell :page-id :main}
        assign (command show (assoc edit :command-id :assign :source :studio
                                    :x 1 :y 0 :expected-cue-id nil :cue-id :blue))
        clear (command show (assoc edit :command-id :clear :source :push
                                   :x 0 :y 0 :expected-cue-id :red :cue-id nil))
        renamed (assoc page :name "Updated" :configuration {:offset [0 2]})
        latest (apply! show {:op :page/put :page renamed})
        assigned (model/apply-command latest assign)
        cleared (model/apply-command (:model assigned) clear)]
    (is (= :accepted (get-in assigned [:ack :status]) (get-in cleared [:ack :status])))
    (is (= [{:type :page/changed :page-id :main}] (:events assigned) (:events cleared)))
    (is (= (+ 2 (:revision latest)) (get-in cleared [:model :revision])))
    (is (= (assoc renamed :cells {[1 0] :blue [2 3] :red})
           (get-in cleared [:model :pages :main])))))

(deftest sorted-initial-pages-and-cues-support-mixed-identities
  (let [registry (:registry (configured))
        show (model/new-show {:pages (sorted-map :main {:id :main :cells {}})
                              :registry (update registry :cues #(into (sorted-map) %))})
        edit (command show {:op :page/set-cell :page-id :main :x 0 :y 0
                            :expected-cue-id nil :cue-id :red})
        created (apply! show {:op :page/create :page {:id "main" :cells {[0 0] :red}}})]
    (doseq [[change code] [[{:page-id "main"} :unknown-page] [{:cue-id "red"} :unknown-cue]]]
      (let [result (model/apply-command show (merge edit change))]
        (is (= code (get-in result [:ack :code])))
        (is (identical? show (:model result)))))
    (is (= :red (pages/cue-id-at created "main" [0 0])))
    (is (nil? (pages/cue-id-at created :main [0 0])))))

(deftest checked-edits-also-honor-typed-ids-in-already-built-models
  (doseq [index [(sorted-map) (sorted-map-by #(compare (name %1) (name %2)))]]
    (let [show (-> (configured)
                   (assoc :pages (assoc index :main {:id :main :cells {}}))
                   (update-in [:registry :cues] #(into index %)))
          edit (command show {:op :page/set-cell :page-id :main :x 0 :y 0
                              :expected-cue-id nil :cue-id :red})]
      (doseq [[change code] [[{:page-id "main"} :unknown-page] [{:cue-id "red"} :unknown-cue]]]
        (let [result (model/apply-command show (merge edit change))]
          (is (= code (get-in result [:ack :code])))
          (is (identical? show (:model result)))))
      (let [created (apply! show {:op :page/create :page {:id "main" :cells {[0 0] :red}}})]
        (is (= :red (pages/cue-id-at created "main" [0 0])))
        (is (nil? (pages/cue-id-at created :main [0 0])))))))

(deftest checked-page-cell-validates-its-payload-before-writing
  (let [show (apply! (configured) {:op :page/create :page {:id :main}})
        edit (command show {:op :page/set-cell :page-id :main :x 0 :y 0
                            :expected-cue-id nil :cue-id :red})]
    (doseq [[payload code] [[(dissoc edit :expected-cue-id) :invalid-command]
                            [(dissoc edit :cue-id) :invalid-command]
                            [(assoc edit :expected-cue-id false) :invalid-command]
                            [(assoc edit :cue-id "") :invalid-command]
                            [(assoc edit :cue-id 7) :invalid-command]
                            [(assoc edit :cue-id :missing) :unknown-cue]
                            [(dissoc edit :page-id) :unknown-page]
                            [(assoc edit :page-id :missing) :unknown-page]
                            [(assoc edit :page-id pages/recent-page-id) :unknown-page]
                            [(dissoc edit :x) :invalid-page]
                            [(assoc edit :x "0") :invalid-page]
                            [(assoc edit :x -1) :invalid-page]
                            [(assoc edit :y 0.5) :invalid-page]]]
      (let [{:keys [model ack events]} (model/apply-command show payload)]
        (is (= :rejected (:status ack)) (pr-str payload))
        (is (= code (:code ack)) (pr-str payload))
        (is (identical? show model))
        (is (empty? events))))))

(deftest sorted-cell-sets-are-not-page-maps
  (let [show (configured)]
    (doseq [op [:page/put :page/create]
            page [(sorted-set "main") {:id :new :cells (sorted-set :red)}
                  {:id :new :cells (sorted-set [[0 0] :red])}]]
      (let [result (model/apply-command show (command show {:op op :page page}))]
        (is (= :invalid-page (get-in result [:ack :code])))
        (is (identical? show (:model result)))))))

(deftest page-retry-compares-both-coordinate-axes
  (let [show (configured)
        cells (sorted-map-by #(compare (first %1) (first %2)) [0 0] :red)
        create (command show {:op :page/create :page {:id :main :cells cells}})
        accepted (model/apply-command show create)
        retry (model/apply-command (:model accepted) (assoc-in create [:page :cells] {[0 1] :red}))]
    (is (= :accepted (get-in accepted [:ack :status])))
    (is (= :command-id-conflict (get-in retry [:ack :code])))
    (is (identical? (:model accepted) (:model retry)))))

(deftest page-create-rejects-a-duplicate-id-and-page-put-can-replace-it
  (let [show (configured)
        page {:id :main :name "First" :cells {[0 0] :red}}
        replacement {:id :main :name "Second"}
        first-create (command show {:op :page/create :command-id :first :page page})
        second-create (command show {:op :page/create :command-id :second :page replacement})
        created (model/apply-command show first-create)
        latest (:model created)
        rejected (model/apply-command latest second-create)
        replaced (model/apply-command latest (command latest {:op :page/put :page replacement}))]
    (is (= :accepted (get-in created [:ack :status]) (get-in replaced [:ack :status])))
    (is (= [{:type :page/changed :page-id :main}] (:events created) (:events replaced)))
    (is (= :rejected (get-in rejected [:ack :status])))
    (is (= :page-exists (get-in rejected [:ack :code])))
    (is (= {:page-id :main} (get-in rejected [:ack :details])))
    (is (identical? latest (:model rejected)))
    (is (empty? (:events rejected)))
    (is (= page (get-in latest [:pages :main])))
    (is (= (assoc replacement :cells {}) (get-in replaced [:model :pages :main])))))

(defn- recent-cue-ids [show]
  (mapv (comp :id :cue) (:cells (views/page-view show pages/recent-page-id))))

(deftest recent-page-holds-the-last-64-distinct-launches-in-grid-order
  (let [ids (mapv #(str "cue-" %) (range 66))
        launch (fn [show id] (apply! show {:op :cue/launch :cue-id id}))
        authored (configured {:history-limit 2})
        published (reduce (fn [show id] (apply! show {:op :cue/put :cue {:id id :effect-id :wash}}))
                          authored ids)
        show (reduce launch published ids)
        page (views/page-view show pages/recent-page-id)
        expected (vec (reverse (drop 2 ids)))
        revisited (launch show (peek expected))
        stale (update-in show [:registry :cues] dissoc (first expected))]
    (is (empty? (recent-cue-ids published)))
    (is (= {:id pages/recent-page-id :name "Recent cues" :columns 8 :rows 8}
           (dissoc page :cells)))
    (is (= (for [y (range 7 -1 -1) x (range 8)] [x y])
           (map (juxt :x :y) (:cells page))))
    (is (= expected (recent-cue-ids show)))
    (is (= expected
           (mapv (fn [{:keys [x y]}] (pages/cue-id-at show pages/recent-page-id [x y])) (:cells page))))
    (is (= (into [(peek expected)] (pop expected)) (recent-cue-ids revisited)))
    (is (= (recent-cue-ids revisited) (recent-cue-ids (launch revisited (peek expected)))))
    (is (= (into [(first ids)] (rest expected)) (recent-cue-ids (launch stale (first ids)))))
    (is (identical? (:pages authored) (:pages revisited)))
    (is (= page (peek (:pages (views/snapshot show)))))))

(deftest recent-page-records-only-new-successful-cue-launches
  (let [show (-> (configured)
                 (apply! {:op :cue/put :cue {:id :blue :effect-id :wash}}))
        red (command show {:op :cue/launch :cue-id :red})
        launched (:model (model/apply-command show red))
        latest (apply! launched {:op :cue/launch :cue-id :blue})]
    (doseq [[operation error] [[{:op :cue/launch :cue-id :missing} :unknown-cue]
                               [{:op :cue/launch :cue-id :red :launch {:params {:level 10}}} :invalid-params]]]
      (let [result (model/apply-command latest (command latest operation))]
        (is (= error (get-in result [:ack :code])))
        (is (identical? latest (:model result)))))
    (let [retry (model/apply-command latest red)]
      (is (identical? latest (:model retry)))
      (is (empty? (:events retry))))
    (is (= [:blue :red] (recent-cue-ids latest)
           (recent-cue-ids (apply! latest {:op :effect/launch :effect-id :wash}))
           (recent-cue-ids (apply! latest {:op :show/restart}))))))

(deftest recent-page-resolves-live-cue-edits-and-forgets-deleted-cues
  (let [launch {:op :cue/launch :cue-id :red}
        original (-> (configured)
                     (apply! {:op :cue/put :cue {:id :blue :effect-id :wash}})
                     (apply! {:op :cue/launch :cue-id :blue})
                     (apply! launch))
        replace {:op :cue/put :cue {:id :red :effect-id :wash :name "Updated red"}}
        updated (apply! original replace)
        stale (update-in updated [:registry :cues] dissoc :red)
        deleted (apply! updated {:op :cue/delete :cue-id :red})
        restored (apply! deleted replace)]
    (is (= "Updated red" (get-in (views/page-view updated pages/recent-page-id) [:cells 0 :cue :name])))
    (is (nil? (pages/cue-id-at stale pages/recent-page-id [0 7])))
    (is (= [:blue] (recent-cue-ids stale) (recent-cue-ids (apply! stale replace))
           (recent-cue-ids deleted) (recent-cue-ids restored)))
    (is (= :blue (pages/cue-id-at deleted pages/recent-page-id [0 7])))
    (is (= [:red :blue] (recent-cue-ids (apply! restored launch))))))

(deftest recent-page-id-cannot-conflict-with-an-authored-page
  (let [string-id (first pages/recent-page-id)
        keyword-id (keyword string-id)
        original (configured)
        show (reduce (fn [show id] (apply! show {:op :page/put :page {:id id :cells {[0 0] :red}}}))
                     original [string-id keyword-id])]
    (doseq [[page-id embedded-id] [[pages/recent-page-id :main] [:main pages/recent-page-id]]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"generated recent page ID"
                            (model/new-show {:pages {page-id {:id embedded-id}}}))))
    (let [authored (sorted-map :main {:id :main :cells {}})
          sorted-show (model/new-show {:pages authored})
          result (model/apply-command sorted-show
                                     (command sorted-show {:op :page/delete :page-id pages/recent-page-id}))]
      (is (= authored (:pages sorted-show)))
      (is (= :unknown-page (get-in result [:ack :code])))
      (is (identical? sorted-show (:model result))))
    (is (= [keyword-id string-id pages/recent-page-id] (pages/page-ids show)))
    (doseq [[operation expected-error]
            [[{:op :page/put :page {:id pages/recent-page-id}} :invalid-page]
             [{:op :page/create :page {:id pages/recent-page-id}} :invalid-page]
             [{:op :page/delete :page-id pages/recent-page-id} :unknown-page]]]
      (let [result (model/apply-command show (command show operation))]
        (is (= expected-error (get-in result [:ack :code])))
        (is (identical? show (:model result)))))
    (doseq [id [string-id keyword-id]]
      (is (= :red (pages/cue-id-at show id [0 0]))))))

(deftest restored-instances-do-not-collide-with-new-ids-or-launch-order
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        restored (model/new-show (select-keys show [:registry :instances]))
        next-show (apply! restored {:op :cue/launch :cue-id :red})]
    (is (= 2 (count (:instances next-show))))
    (is (= [0 1] (sort (map :order (vals (:instances next-show))))))))

(deftest vector-range-and-enum-parameter-contract
  (is (params/valid-schema? {:type :vector :size 3 :default [0 0 0] :bounds [-1 1]}))
  (is (false? (params/valid-schema? {:type :vector :default [0 0]})))
  (is (params/valid-value? {:type :range :bounds [0 10]} [2 7]))
  (is (not (params/valid-value? {:type :range :bounds [0 10]} [7 2])))
  (is (not (params/valid-value? {:type :enum :values 8} :a))))

(deftest gradient-parameter-contract
  (let [red {:position 0 :color [1 0 0]}
        blue {:position 1.0 :color [0 0 1]}
        schema {:type :gradient :default [red blue]}
        valid? #(params/valid-value? schema %)]
    (is (params/valid-schema? schema))
    (is (true? (valid? [red blue])))
    (is (true? (valid? [blue])) "a single stop is a solid color")
    (is (true? (valid? [red {:position 0.25 :color [0.5 0.5 0.5]} blue])))
    (doseq [invalid [nil [] '() (list red blue) red [1] [nil]
                     [blue red] [red red]
                     [red (assoc blue :position 1.5)] [(assoc red :position -0.1) blue]
                     [(assoc red :position Double/NaN) blue]
                     [red (assoc blue :position Double/POSITIVE_INFINITY)]
                     [(assoc red :position nil) blue]
                     [(assoc red :color [1 0]) blue] [red (assoc blue :color [0 -1 1])]
                     [red (assoc blue :color [0 0 1.5])] [red (assoc blue :color '(0 0 1))]
                     [(assoc red :alpha 1) blue] [(dissoc red :color) blue] [(dissoc red :position)]]]
      (is (false? (valid? invalid)) (pr-str invalid)))
    (is (false? (params/valid-schema? (assoc schema :default []))))
    (is (false? (params/valid-schema? (assoc schema :default [blue red]))))
    (is (false? (params/valid-schema? (assoc schema :bounds [0 1])))
        "bounds would silently apply to stop colors only")
    (is (false? (params/valid-schema? (assoc schema :size 2))))
    (is (true? (params/valid-value? (assoc schema :bounds [0 0.5]) [blue]))
        "stop colors stay linear RGB in [0,1] regardless of stray bounds")))

(deftest gradient-parameters-launch-and-accept-only-valid-param-set-values
  (let [red {:position 0 :color [1 0 0]}
        blue {:position 1 :color [0 0 1]}
        definition (assoc-in effect [:params :wash] {:type :gradient :default [red blue]})
        show (-> (model/new-show {})
                 (apply! {:op :registry/publish :kind :effects :definition definition})
                 (apply! {:op :cue/put :cue {:id :fade :effect-id :wash :params {:wash [blue]}}})
                 (apply! {:op :cue/launch :cue-id :fade}))
        id (first (keys (:instances show)))
        teal [{:position 0 :color [0 0.5 0.5]} {:position 0.5 :color [0 1 1]} blue]]
    (is (= [blue] (get-in show [:instances id :params :wash])))
    (is (= teal (get-in (apply! show {:op :param/set :instance-id id :param :wash :value teal})
                        [:instances id :params :wash])))
    (doseq [value [[] [blue red] [red red] 0.42 [(assoc red :alpha 1)] [(assoc red :color [0 0 2])]]]
      (let [result (model/apply-command show (command show {:op :param/set :instance-id id :param :wash :value value}))]
        (is (= :invalid-params (get-in result [:ack :code])) (pr-str value))
        (is (= show (:model result)))))
    (is (= :rejected (get-in (model/apply-command
                              (-> (model/new-show {})
                                  (apply! {:op :registry/publish :kind :effects :definition definition}))
                              (command show {:op :cue/put :cue {:id :bad :effect-id :wash :params {:wash 0.42}}}))
                             [:ack :status])))))

(deftest invalid-default-in-trusted-initial-registry-still-rejects-launch
  (let [show (-> (configured)
                 (assoc-in [:registry :effects :wash :params :level :default] 2)
                 (assoc-in [:registry :cues :red :params] {}))
        result (model/apply-command show (command show {:op :cue/launch :cue-id :red}))]
    (is (= :invalid-params (get-in result [:ack :code])))
    (is (identical? show (:model result)))
    (is (= [] (:events result)))))

(deftest cue-saved-parameters-are-versioned-portable-launch-defaults
  (let [started (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances started)))
        changed (-> started (apply! {:op :param/set :instance-id id :param :level :value 0.9})
                    (apply! {:op :param/set :instance-id id :param :color :value [0 1 0]}))
        command (command changed {:op :cue/save-params :cue-id :red :instance-id id :expected-version 1})
        result (model/apply-command changed command)
        saved (:model result)
        restarted (apply! saved {:op :show/restart})
        relaunched (apply! restarted {:op :cue/launch :cue-id :red})
        overridden (apply! restarted {:op :cue/launch :cue-id :red :launch {:params {:level 0.1}}})
        cleared (apply! saved {:op :cue/clear-saved-params :cue-id :red :expected-version 2})
        fresh (-> cleared (apply! {:op :show/restart}) (apply! {:op :cue/launch :cue-id :red}))]
    (is (= :accepted (get-in result [:ack :status])))
    (is (= 2 (get-in saved [:registry :cues :red :version])))
    (is (= 0.6 (get-in saved [:registry :cues :red :params :level])) "authored defaults remain separate")
    (is (= 0.9 (get-in saved [:registry :cues :red :saved-params :level])))
    (is (= (:instances changed) (:instances saved)))
    (is (= [:registry/published :cue/params-saved] (mapv :type (:events result))))
    (is (= (:ack result) (:ack (model/apply-command saved command))))
    (is (= 2 (get-in (:model (model/apply-command saved command)) [:registry :cues :red :version])))
    (is (= {:saved? true :color [0 1 0]}
           (select-keys (views/cue-view restarted :red) [:saved? :color])))
    (is (= 0.9 (:level (:params (first (vals (:instances relaunched)))))))
    (is (= 0.1 (:level (:params (first (vals (:instances overridden)))))))
    (is (= 3 (get-in cleared [:registry :cues :red :version])))
    (is (nil? (get-in cleared [:registry :cues :red :saved-params])))
    (is (= 0.9 (get-in cleared [:registry :versions [:cues :red 2] :saved-params :level])))
    (is (= (:instances saved) (:instances cleared)))
    (is (= 0.6 (:level (:params (first (vals (:instances fresh)))))))))

(deftest cue-preset-rejections-preserve-state-and-captured-schema-boundaries
  (let [show (-> (configured)
                 (apply! {:op :cue/put :cue {:id :other :effect-id :wash}})
                 (apply! {:op :cue/launch :cue-id :red}))
        id (first (keys (:instances show)))]
    (doseq [[operation code] [[{:op :cue/save-params :cue-id :other :instance-id id} :wrong-cue-instance]
                              [{:op :cue/save-params :cue-id :red :instance-id "missing"} :unknown-instance]
                              [{:op :cue/save-params :cue-id :missing :instance-id id} :unknown-cue]
                              [{:op :cue/save-params :cue-id :red :instance-id id :expected-version 9} :stale-definition-version]
                              [{:op :cue/clear-saved-params :cue-id :red :expected-version 9} :stale-definition-version]
                              [{:op :cue/put :cue {:id :bad :effect-id :wash :saved-params {:level 4}}} :invalid-params]]]
      (let [result (model/apply-command show (command show operation))]
        (is (= code (get-in result [:ack :code])))
        (is (identical? show (:model result)))
        (is (= [] (:events result)))))
    (let [without-override (apply! show {:op :cue/put :cue {:id :red :effect-id :wash}})
          changed (apply! without-override {:op :registry/publish :kind :effects
                               :definition (-> effect (assoc :version 2) (update :params dissoc :level))})
          result (model/apply-command changed (command changed {:op :cue/save-params :cue-id :red :instance-id id}))]
      (is (= :invalid-params (get-in result [:ack :code]))))
    (let [invalid (assoc-in show [:registry :cues :red :saved-params :level] 99)
          result (model/apply-command invalid (command invalid {:op :cue/launch :cue-id :red}))]
      (is (= :invalid-params (get-in result [:ack :code])))
      (is (identical? invalid (:model result))))))

(deftest launch-registered-effect-without-any-cue-or-grid-cell
  (let [show (assoc-in (configured) [:registry :cues] {})
        result (model/apply-command show (command show {:op :effect/launch :effect-id :wash
                                                       :launch {:mode :one-shot :duration {:beats 1/2}}}))
        id (get-in result [:ack :instance-id])
        instance (get-in result [:model :instances id])]
    (is (= :accepted (get-in result [:ack :status])))
    (is (nil? (:cue-id instance)))
    (is (= :wash (:effect-id instance)))
    (is (= {:beats 1/2} (:duration instance)))
    (is (= (:registry show) (get-in result [:model :registry])))
    (is (= :unknown-effect (get-in (model/apply-command show (command show {:op :effect/launch :effect-id :absent})) [:ack :code])))))

(deftest only-accepted-reducer-events-join-the-frame-batch
  (let [base (configured)
        cmd (command base {:op :cue/launch :cue-id :red})
        first-result (model/apply-command (events/begin base) cmd)
        repeated (model/apply-command (:model first-result) cmd)
        bad (model/apply-command (:model repeated) (command base {:op :cue/launch :cue-id :missing}))]
    (is (= (map :event (events/pending (:model bad))) (:events first-result)))
    (is (seq (:events first-result)))
    (is (= (events/finish (:model bad)) (:model (model/apply-command base cmd))))
    (is (empty? (events/pending base)))))

(deftest launch-restricts-an-instance-without-changing-its-published-effect
  (let [m (configured)
        result (apply! m {:op :cue/launch :cue-id :red :launch {:targets [:left "right"]}})
        i (first (vals (:instances result)))]
    (is (= [:left "right"] (:targets i)))
    (is (= effect (:definition i) (get-in result [:registry :effects :wash])))
    (doseq [targets [nil 1 [:left :left] [:left nil]]]
      (is (= :invalid-targets (get-in (model/apply-command m (command m {:op :effect/launch :effect-id :wash
                                                                        :launch {:targets targets}})) [:ack :code]))))))

(deftest domain-command-uses-the-shared-receipts-and-event-batch
  (let [base (events/begin (model/new-show))
        cmd (command base {:op :example/set :value 1 :expected-revision 0})
        changed {:type :example/changed :value 1}
        operation (fn [m {:keys [value]}]
                    (when (neg? value)
                      (throw (ex-info "Invalid value" {:control/error :invalid-value})))
                    {:model (assoc-in m [:settings :example] value)
                     :events [changed] :result {:value value}})
        result (model/apply-domain-command base cmd operation)
        updated (:model result)
        duplicate (model/apply-domain-command updated cmd operation)]
    (is (= {:status :accepted :revision 1 :value 1}
           (select-keys (:ack result) [:status :revision :value])))
    (is (= 1 (get-in updated [:settings :example])))
    (is (= [changed] (mapv :event (events/pending updated))))
    (is (= (:ack result) (:ack duplicate)))
    (is (identical? updated (:model duplicate)))
    (is (= [] (:events duplicate)))
    (doseq [[code m c] [[:wrong-show base (assoc cmd :show-id :other)]
                        [:stale-epoch base (assoc cmd :epoch 1)]
                        [:stale-revision updated (assoc cmd :command-id :new)]
                        [:command-id-conflict updated (assoc cmd :value 2)]
                        [:invalid-value base (assoc cmd :value -1)]]]
      (let [rejected (model/apply-domain-command m c operation)]
        (is (= code (get-in rejected [:ack :code])))
        (is (identical? m (:model rejected)))))))

(deftest host-domain-admission-preserves-an-open-operator-gesture
  (let [show (apply! (configured) {:op :cue/launch :cue-id :red})
        id (first (keys (:instances show)))
        gesture (knob id :level :interleaved)
        started (operator! show (assoc gesture :op :gesture/begin))
        cmd (command started {:op :example/set :value 0.5})
        operation (fn [m {:keys [value]}] {:model (assoc-in m [:settings :example] value)})
        mixed (model/apply-domain-command started cmd operation)
        mixed-model (:model mixed)
        sample (operator-command mixed-model
                                 (assoc gesture :op :gesture/sample :sequence 1 :value 0.8
                                        :source {:adapter :guest :operator-id "studio-panel"}))
        forged (model/apply-domain-command
                 mixed-model sample
                 (fn [& _] (throw (AssertionError. "Reserved history operations must use owner admission"))))
        sampled (model/apply-command mixed-model sample studio-operator)
        ended (operator! (:model sampled) (assoc gesture :op :gesture/end :last-sequence 1))
        undo (operator! ended {:op :history/undo :expected-cursor 1})]
    (is (= :accepted (get-in mixed [:ack :status])))
    (is (= 0.5 (get-in mixed-model [:settings :example])))
    (is (= (get-in started [:control :edit-history])
           (get-in mixed-model [:control :edit-history])))
    (is (= :operator-required (get-in forged [:ack :code])))
    (is (identical? mixed-model (:model forged)))
    (is (= :accepted (get-in sampled [:ack :status])))
    (is (= 0.8 (get-in ended [:instances id :params :level])))
    (is (= 0.6 (get-in undo [:instances id :params :level])))
    (is (= 0.5 (get-in undo [:settings :example])))
    (is (= (:ack mixed) (:ack (model/apply-domain-command undo cmd operation))))))

(def ^:private staged-hooks
  "A host target kind holding staged values at [:settings :staged id param]."
  {:staged-param
   {:cell (fn [m [_ id param]]
            (when-let [value (get-in m [:settings :staged id param])]
              {:value value :schema (get-in effect [:params param])}))
    :write (fn [m [_ id param] value]
             {:model (assoc-in m [:settings :staged id param] value)
              :events [{:type :staged/changed :stage-id id :param param :value value}]})
    :display (fn [_ [_ id]] {:cue-id :red :cue-label (str "Staged " id)})}})

(deftest host-edit-targets-share-the-history-without-instance-events
  (let [authority (assoc studio-operator ::model/edit-targets staged-hooks)
        host! (fn [show operation]
                (let [{:keys [model ack events]} (model/apply-command show (operator-command show operation) authority)]
                  (when-not (= :accepted (:status ack)) (throw (ex-info "Host command rejected" ack)))
                  (vary-meta model assoc ::events events)))
        target [:staged-param "s" :level]
        gesture {:edit-target target :control-id :knob :gesture-id "stage-1"}
        show (-> (apply! (configured) {:op :cue/launch :cue-id :red})
                 (assoc-in [:settings :staged "s"] {:level 0.5 :shape :sine}))
        id (first (keys (:instances show)))
        sampled (-> show
                    (host! (assoc gesture :op :gesture/begin))
                    (host! (assoc gesture :op :gesture/sample :sequence 1 :value 0.8)))
        staged (host! sampled (assoc gesture :op :gesture/end :last-sequence 1))
        mixed (turn! staged (knob id :level :after-stage) 0.9)]
    (testing "a host gesture records one step labelled by its display hook"
      (is (= 0.8 (get-in staged [:settings :staged "s" :level])))
      (is (= {:parent 0 :target target :actor "studio-panel" :control-id :knob :before 0.5 :after 0.8
              :generation 0 :target-display {:cue-id :red :cue-label "Staged s"}}
             (get-in staged [:control :edit-history :nodes 1])))
      (is (= [{:type :staged/changed :stage-id "s" :param :level :value 0.8}] (::events (meta sampled)))))
    (testing "travel across host and instance steps writes each through its own path"
      (let [undone (host! (host! mixed {:op :history/undo :expected-cursor 2}) {:op :history/undo :expected-cursor 1})]
        (is (= [0.5 0.6] [(get-in undone [:settings :staged "s" :level]) (get-in undone [:instances id :params :level])]))
        (is (= [{:type :staged/changed :stage-id "s" :param :level :value 0.5}] (::events (meta undone))))))
    (testing "without the hooks a host target is unavailable and its gesture is refused"
      (let [instance-undone (operator! mixed {:op :history/undo :expected-cursor 2})]
        (is (= :target-unavailable
               (get-in (model/apply-command instance-undone
                                            (operator-command instance-undone {:op :history/undo :expected-cursor 1})
                                            studio-operator)
                       [:ack :code]))
            "the instance's newer edit undoes; the staged edit behind it cannot be crossed"))
      (let [{:keys [ack]} (model/apply-command staged (operator-command staged (assoc gesture :op :gesture/begin
                                                                                      :gesture-id "stage-2"))
                                               studio-operator)]
        (is (= :invalid-gesture (:code ack)))))
    (testing "a non-numeric host cell has no history step; a malformed target is refused"
      (is (= :target-unavailable
             (get-in (model/apply-command staged (operator-command staged {:op :gesture/begin :edit-target [:staged-param "s" :shape]
                                                                         :control-id :knob :gesture-id "shape"})
                                          authority) [:ack :code])))
      (is (= :invalid-gesture
             (get-in (model/apply-command staged (operator-command staged {:op :gesture/begin :edit-target [:staged-param "s"]
                                                                         :control-id :knob :gesture-id "short"})
                                          authority) [:ack :code]))))
    (testing "an outside host write advances the generation, so undo conflicts"
      (let [touched (-> staged (assoc-in [:settings :staged "s" :level] 0.3) (model/touch-edit-target target))]
        (is (= 1 (get-in touched [:control :edit-history :generations target])))
        (is (= :history-conflict
               (get-in (model/apply-command touched (operator-command touched {:op :history/undo :expected-cursor 1}) authority)
                       [:ack :code])))))
    (testing "retargeting hands the steps to an instance; removing splices them out"
      (let [launched (-> (apply! staged {:op :cue/launch :cue-id :red :launch {:params {:level 0.8}}}))
            new-id (last (sort (keys (:instances launched))))
            moved (model/retarget-edit-history launched target [:instance-param new-id :level])
            undone (operator! moved {:op :history/undo :expected-cursor 1})
            removed (model/remove-edit-history-targets staged [target])]
        (is (= 0.5 (get-in undone [:instances new-id :params :level])))
        (is (= {0 {:parent nil}} (get-in removed [:control :edit-history :nodes])))
        (is (= 0 (get-in removed [:control :edit-history :cursor])))
        (is (empty? (get-in removed [:control :edit-history :generations])))))
    (testing "a save closes an open host gesture without a cell"
      (let [open (host! staged (assoc gesture :op :gesture/begin :gesture-id "stage-3"))]
        (is (= (get-in staged [:control :edit-history :nodes]) (:nodes (model/edit-history-snapshot open))))
        (is (nil? (:open (model/edit-history-snapshot open))))))))

(deftest a-retarget-conflict-inside-a-domain-reducer-is-a-structured-rejection
  (let [authority (assoc studio-operator ::model/edit-targets staged-hooks)
        target [:staged-param "s" :level]
        gesture {:edit-target target :control-id :knob :gesture-id "stage-1"}
        host! (fn [show operation]
                (let [{:keys [model ack]} (model/apply-command show (operator-command show operation) authority)]
                  (when-not (= :accepted (:status ack)) (throw (ex-info "Host command rejected" ack)))
                  model))
        show (-> (apply! (configured) {:op :cue/launch :cue-id :red})
                 (assoc-in [:settings :staged "s"] {:level 0.5}))
        id (first (keys (:instances show)))
        destination [:instance-param id :level]
        edited (-> show
                   (host! (assoc gesture :op :gesture/begin))
                   (host! (assoc gesture :op :gesture/sample :sequence 1 :value 0.8))
                   (host! (assoc gesture :op :gesture/end :last-sequence 1))
                   (turn! (knob id :level :tracked) 0.9))
        hand-over (fn [m {:keys [to]}] {:model (model/retarget-edit-history m target to)
                                        :events [{:type :staged/launched}]})
        conflict (model/apply-domain-command edited (command edited {:op :stage/launch :to destination}) hand-over)
        free [:instance-param "untracked" :level]
        accepted (model/apply-domain-command edited (command edited {:op :stage/launch :to free}) hand-over)]
    (is (= :rejected (get-in conflict [:ack :status])))
    (is (= :history-target-conflict (get-in conflict [:ack :code])))
    (is (= {:from target :to destination} (get-in conflict [:ack :details])))
    (is (identical? edited (:model conflict)))
    (is (= [] (:events conflict)))
    (testing "a free destination is accepted and takes the steps"
      (is (= :accepted (get-in accepted [:ack :status])))
      (is (= [free destination]
             (mapv (comp :target val) (sort (dissoc (get-in accepted [:model :control :edit-history :nodes]) 0))))))
    (testing "the kernel and model wrapper carry the same code outside admission"
      (is (= :history-target-conflict
             (:control/error (ex-data (try (model/retarget-edit-history edited target destination)
                                           (catch clojure.lang.ExceptionInfo e e)))))))))

(deftest host-hooks-are-read-only-from-the-trusted-authority
  (let [target [:staged-param "s" :level]
        begin {:op :gesture/begin :edit-target target :control-id :knob :gesture-id "stage-1"}
        show (assoc-in (configured) [:settings :staged "s"] {:level 0.5})
        attempt (fn [operation authority] (model/apply-command show (operator-command show operation) authority))]
    (testing "hooks inside the command payload enable nothing"
      (let [{:keys [model ack]} (attempt (assoc begin ::model/edit-targets staged-hooks) studio-operator)]
        (is (= :invalid-gesture (:code ack)))
        (is (identical? show model))))
    (testing "hooks in the authority still need a trusted operator"
      (let [{:keys [model ack]} (attempt begin {::model/edit-targets staged-hooks})]
        (is (= :operator-required (:code ack)))
        (is (identical? show model))))
    (testing "a domain reducer has no authority, so it cannot reach history or hooks"
      (let [{:keys [model ack]} (model/apply-domain-command
                                  show (operator-command show begin)
                                  (fn [& _] (throw (AssertionError. "History operations are owner-admitted"))))]
        (is (= :operator-required (:code ack)))
        (is (identical? show model))))
    (testing "hooks and operator in the authority open the host gesture"
      (is (= :accepted (get-in (attempt begin (assoc studio-operator ::model/edit-targets staged-hooks))
                               [:ack :status]))))))

(deftest a-save-leaves-host-temporary-gestures-to-the-host
  (let [authority (assoc studio-operator ::model/edit-targets staged-hooks)
        target [:staged-param "s" :level]
        gesture {:edit-target target :control-id :knob :gesture-id "preview"}
        host! (fn [show operation]
                (let [{:keys [model ack]} (model/apply-command show (operator-command show operation) authority)]
                  (when-not (= :accepted (:status ack)) (throw (ex-info "Host command rejected" ack)))
                  model))
        show (assoc-in (configured) [:settings :staged "s"] {:level 0.5})
        previewing (-> show
                       (host! (assoc gesture :op :gesture/begin :temporary? true))
                       (host! (assoc gesture :op :gesture/sample :sequence 1 :value 0.9)))
        {settled-model :model settled :settled} (model/settle-temporary-gestures-for-save previewing)
        snapshot (model/edit-history-snapshot previewing)]
    (testing "the save projection neither rolls back nor reports the host preview"
      (is (= {} settled))
      (is (= 0.9 (get-in settled-model [:settings :staged "s" :level])))
      (is (= {0 {:parent nil}} (:nodes snapshot)))
      (is (nil? (:open snapshot))))
    (testing "the host settles it on the save projection, leaving the live preview open"
      (let [owner (get (edit-history/open-gestures (get-in settled-model [:control :edit-history])) target)
            cancelled (host! settled-model (merge gesture (select-keys owner [:control-id :gesture-id])
                                                  {:op :gesture/cancel}))]
        (is (= 0.5 (get-in cancelled [:settings :staged "s" :level])))
        (is (= {} (get-in cancelled [:control :edit-history :open])))
        (is (= 0.9 (get-in previewing [:settings :staged "s" :level])))
        (is (contains? (get-in previewing [:control :edit-history :open]) target))))))

(deftest affiliations-publish-and-version-like-other-definitions
  (let [show (configured)
        washes {:id :washes :version 1 :name "Washes" :affiliations [:house]
                :params {:level 0.8} :cue {:priority 10} :middleware []}
        show (apply! show {:op :registry/publish :kind :affiliations :definition washes})
        reject (fn [kind definition]
                 (get-in (model/apply-command show (command show {:op :registry/publish :kind kind :definition definition}))
                         [:ack :code]))]
    (is (= washes (get-in show [:registry :affiliations :washes])))
    (is (= washes (get-in show [:registry :versions [:affiliations :washes 1]])))
    (is (= :stale-definition-version (reject :affiliations (assoc washes :name "Other"))))
    (testing "shape checks; what an affiliation means is the host's business"
      (is (= :invalid-definition (reject :affiliations (assoc washes :version 2 :affiliations [:washes]))))
      (is (= :invalid-definition (reject :affiliations (assoc washes :version 2 :affiliations [:a :a]))))
      (is (= :invalid-definition (reject :affiliations (assoc washes :version 2 :params [:level]))))
      (is (= :invalid-definition (reject :affiliations (assoc washes :version 2 :middleware {})))))
    (testing "a cue names its affiliations as a vector of distinct IDs"
      (is (= :invalid-definition (reject :cues {:id :blue :version 1 :effect-id :wash :affiliations :washes})))
      (is (some? (get-in (apply! show {:op :cue/put :cue {:id :blue :effect-id :wash :affiliations [:washes]}})
                         [:registry :cues :blue]))))
    (is (= :invalid-kind (reject :bogus washes)))))
