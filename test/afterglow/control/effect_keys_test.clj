(ns afterglow.control.effect-keys-test
  "Legacy effect keys (tolgraven/tolglow#1522): a cue's :effect-key and
  :end-keys end running cues on launch."
  (:require [clojure.test :refer [deftest is testing]]
            [afterglow.control.model :as model]))

(defn- command [show payload]
  (merge {:op :cue/launch :source :test :show-id (:show-id show) :epoch (:epoch show)
          :command-id (str (:epoch show) "/" (:revision show) "/" (hash payload)) :time-ms (:time-ms show)} payload))

(defn- apply! [show payload]
  (let [result (model/apply-command show (command show payload))]
    (when-not (= :accepted (get-in result [:ack :status])) (throw (ex-info "Rejected test command" (:ack result))))
    result))

(defn- show [cues]
  (reduce (fn [show cue] (:model (apply! show {:op :cue/put :cue (assoc cue :effect-id :glow)})))
          (:model (apply! (model/new-show) {:op :registry/publish :kind :effects
                                            :definition {:id :glow :version 1 :params {} :outputs {:dimmer 1}}}))
          cues))

(defn- launch [show cue-id]
  (let [{m :model :keys [events]} (apply! show {:op :cue/launch :cue-id cue-id})]
    [m events]))

(defn- phases [show]
  (into {} (map (juxt :cue-id :phase)) (vals (:instances show))))

(deftest a-shared-effect-key-ends-the-running-cue
  (let [s (show [{:id :sparkle-a :effect-key :sparkle} {:id :sparkle-b :effect-key :sparkle} {:id :wash}])
        [s _] (launch s :wash)
        [s _] (launch s :sparkle-a)
        [s events] (launch s :sparkle-b)]
    (is (= {:wash :running :sparkle-a :releasing :sparkle-b :running} (phases s)))
    (is (= [:instance/released :instance/launched] (mapv :type events)) "ended first, in the same transaction")
    (testing "a relaunch of the same keyed cue replaces its earlier instance"
      (let [[s _] (launch s :sparkle-b)]
        (is (= [:releasing :running] (map :phase (sort-by :order (filter #(= :sparkle-b (:cue-id %)) (vals (:instances s)))))))))))

(deftest end-keys-end-other-keys-one-way
  (let [s (show [{:id :movement :effect-key :movement}
                 {:id :move-moving :effect-key :move-moving :end-keys #{:movement}}])
        [s _] (launch s :movement)
        [s _] (launch s :move-moving)]
    (is (= {:movement :releasing :move-moving :running} (phases s)))
    (let [[s _] (launch s :movement)]
      (is (= :running (get-in (phases s) [:move-moving])) "movement lists no end key, so move-moving keeps running"))))

(deftest cues-without-keys-stack
  (let [s (show [{:id :a} {:id :b}])
        [s _] (launch s :a)
        [s events] (launch s :b)]
    (is (= {:a :running :b :running} (phases s)))
    (is (= [:instance/launched] (mapv :type events)))))

(deftest the-key-is-the-one-launched-with
  (let [s (show [{:id :old :effect-key :sparkle} {:id :new :effect-key :sparkle}])
        [s _] (launch s :old)
        s (:model (apply! s {:op :cue/delete :cue-id :old}))
        {s :model :keys [events ack]} (apply! s {:op :cue/launch :cue-id :new})]
    (is (= {:old :releasing :new :running} (phases s)) "a deleted cue's instance still ends by key")
    (is (= (:id (first (filter #(= :new (:cue-id %)) (vals (:instances s))))) (:instance-id ack)
           (:id (:instance (last events)))))))

(deftest releasing-and-effect-launches
  (let [s (show [{:id :a :effect-key :sparkle} {:id :b :effect-key :sparkle} {:id :c :effect-key :sparkle}])
        [s _] (launch s :a)
        [s _] (launch s :b)
        [s events] (launch s :c)]
    (is (= {:a :releasing :b :releasing :c :running} (phases s)))
    (is (= [:instance/released :instance/launched] (mapv :type events)) "a releasing instance is left alone")
    (let [{s :model :keys [events]} (apply! s {:op :effect/launch :effect-id :glow})]
      (is (= [:instance/launched] (mapv :type events)) "an effect launch has no key"))))

(deftest a-waiting-launch-is-removed
  (let [s (show [{:id :a :effect-key :sparkle} {:id :b :effect-key :sparkle}])
        s (:model (apply! s {:op :cue/launch :cue-id :a :launch {:start-at-ms (+ 500 (:time-ms s))}}))
        [s events] (launch s :b)]
    (is (= {:b :running} (phases s)))
    (is (= [:instance/removed :instance/launched] (mapv :type events)))))

(deftest malformed-keys-are-rejected
  (doseq [cue [{:id :x :effect-id :glow :end-keys :uv} {:id :x :effect-id :glow :end-keys ["uv"]}
               {:id :x :effect-id :glow :effect-key "sparkle"} {:id :x :effect-id :glow :end-keys {:a :b}}]]
    (let [result (model/apply-command (show []) (command (show []) {:op :cue/put :cue cue}))]
      (is (= :rejected (get-in result [:ack :status])) (pr-str cue)))))

(deftest a-launch-may-name-the-keys-a-host-resolved
  (let [s (show [{:id :wash-a} {:id :wash-b} {:id :plain}])
        {s :model} (apply! s {:op :cue/launch :cue-id :wash-a :launch {:effect-key :washes}})
        {s :model} (apply! s {:op :cue/launch :cue-id :plain})
        {s :model} (apply! s {:op :cue/launch :cue-id :wash-b :launch {:effect-key :washes}})]
    (is (= {:wash-a :releasing :plain :running :wash-b :running} (phases s)))
    (is (= :washes (:effect-key (some #(when (= :wash-b (:cue-id %)) %) (vals (:instances s))))))
    (testing "launch end keys replace the cue's"
      (let [{s :model} (apply! s {:op :cue/launch :cue-id :plain :launch {:end-keys [:washes]}})]
        (is (= :releasing (get (phases s) :wash-b)))))
    (testing "malformed launch keys are refused"
      (is (= :invalid-launch (get-in (model/apply-command s (command s {:op :cue/launch :cue-id :plain
                                                                        :launch {:effect-key "x"}}))
                                     [:ack :code])))
      (is (= :invalid-launch (get-in (model/apply-command s (command s {:op :cue/launch :cue-id :plain
                                                                        :launch {:end-keys {:a 1}}}))
                                     [:ack :code]))))
    (testing "a nil launch key leaves the cue's own"
      (let [s (show [{:id :keyed :effect-key :own}])
            {s :model} (apply! s {:op :cue/launch :cue-id :keyed :launch {:effect-key nil}})]
        (is (= :own (:effect-key (first (vals (:instances s))))))))))
