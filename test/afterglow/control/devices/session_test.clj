(ns afterglow.control.devices.session-test
  (:require [clojure.test :refer [deftest is testing]]
            [afterglow.control.model :as model]
            [afterglow.control.devices.encoder-gesture :as gesture]
            [afterglow.control.devices.session :as session]
            [afterglow.control.devices.push-2 :as push]
            [afterglow.control.devices.push-3 :as push-3]
            [afterglow.control.devices.generic :as generic]
            [afterglow.control.codecs.push-2 :as codec]))

(defn initial-model []
  (model/new-show
    {:registry {:effects {:wash {:id :wash :version 1 :params {:level {:type :number :default 0.5 :bounds [0 1]}}}}
                :cues {:held {:id :held :version 1 :effect-id :wash :held true :color [1 0 0]}
                       :latched {:id :latched :version 1 :effect-id :wash :color [0 0 1]}}}
     :pages {:main {:id :main :cells {[0 0] :held [1 0] :latched}}}}))

(defn harness
  ([] (harness {}))
  ([overrides] (harness overrides nil))
  ([overrides authority]
   (let [show (atom (initial-model)) now (atom 0) log (atom []) callbacks (atom [])
         display-count (atom 0)
         midi {:open! (fn [f] (swap! callbacks conj f) (swap! log conj [:midi/open]) (Object.))
               :send! (fn [_ messages] (swap! log into (map #(vector :midi/send %) messages)))
               :close! (fn [_] (swap! log conj [:midi/close]))}
         display {:open! #(do (swap! display-count inc) (swap! log conj [:display/open]) (Object.))
                  :render! (fn [_ view] (swap! log conj [:display/render view]))
                  :close! (fn [_] (swap! log conj [:display/close]))}
         options (merge {:session-id "device-a" :model! #(deref show) :now-ms! #(deref now)
                         :dispatch! (fn [command]
                                      (locking show
                                        (swap! log conj [:command command])
                                        (let [result (model/apply-command @show command authority)]
                                          (reset! show (:model result)) result)))
                         :midi midi :display display :profile (push/profile {})} overrides)]
     {:show show :now now :log log :callbacks callbacks :display-count display-count
      :options options :session (session/create options)})))

(defn palette! [h index]
  ((last @(:callbacks h)) (assoc (codec/palette-write 0 index [index 0 0 31]) 6 4)))

(defn ready! [h]
  (session/open! (:session h))
  (doseq [index (range 128)] (palette! h index))
  h)

(defn led-ack! [h] ((last @(:callbacks h)) [0xf0 0 0x21 0x1d 0 1 9 100 0xf7]))

(deftest typed-device-gesture-keeps-its-target-through-a-detached-release
  (let [target model/master-edit-target
        begin (gesture/start {:touches {8 true}} :fader {:encoder 8 :edit-target target}
                             {:command-id "first" :show-id :show :epoch 0} false)
        first-command (first (:commands begin))
        accepted (:state (gesture/acknowledge (:state begin) first-command {:status :accepted}))
        sample (gesture/edit accepted (gesture/active accepted :fader) (constantly {:commands [{:value 0.6}]}))
        detached (:command (first (gesture/detached-terminals
                                    (assoc-in accepted [:encoder-gestures :fader :final-sample]
                                              {:sequence 1 :value 0.6}))))
        next-begin (gesture/start {:touches {8 true}} :fader {:encoder 8 :edit-target target}
                                  {:command-id "next" :show-id :show :epoch 0} false)
        waiting (:state (gesture/acknowledge (:state next-begin) (first (:commands next-begin))
                                            {:status :rejected :code :gesture-end-pending :detached-gesture detached}))
        show (assoc-in (initial-model) [:control :edit-history :open target] {:control-id :fader :gesture-id "first"})]
    (is (= target (:edit-target first-command) (:edit-target (first (:commands sample))) (:edit-target detached)))
    (is (= {:sequence 1 :value 0.6} (:final-sample detached)))
    (is (nil? (gesture/resume-begins waiting show #{} nil)))
    (is (= target (:edit-target (first (:commands (gesture/resume-begins waiting (initial-model) #{} nil))))))))

(def ^:private grid-captures
  {:push-2 {:held [0x90 36] :latched [0x90 37] :blackout [0xb0 85 127]
            :profile push/profile}
   :push-3 {:held [0x93 12] :latched [0x93 13] :blackout [0xb4 22 127]
            :profile #(push-3/profile (merge {:layout {:pads {[0 0] {:channel 3 :note 12}
                                                             [1 0] {:channel 3 :note 13}}
                                                       :buttons {:blackout {:channel 4 :controller 22}}}
                                              :user-mode? true :expression-mode :poly-aftertouch
                                              :button-bindings {:blackout :blackout}} %))}
   :push-3-mpe {:held [0x91 40] :blackout [0xb4 22 127]
                :profile #(push-3/profile (merge {:layout {:buttons {:blackout {:channel 4 :controller 22}}}
                                                  :user-mode? true :expression-mode :mpe
                                                  :zone {:manager-channel 0 :member-channels [1 2]}
                                                  :mpe-note-cells {40 [0 0]}
                                                  :button-bindings {:blackout :blackout}} %))}})

(defn- grid-capture
  ([kind] (grid-capture kind {} nil))
  ([kind options authority]
   (let [receipts (atom {}) calls (atom [])
         capture (get grid-captures kind)
         profile ((:profile capture) (assoc options :launch-grid {:beats 1/2}
                                                    :launch-receipt (fn [_ id] (get @receipts id))))
         h (harness {:profile profile} authority)
         apply! (get-in h [:options :dispatch!])
         dispatch! (fn [{:keys [op command-id launch-command-id] :as command}]
                     (swap! calls conj command)
                     (cond
                       (contains? command :grid) (get (swap! receipts assoc command-id {:status :pending}) command-id)
                       (= :cue/cancel-launch op)
                       (if-let [instance-id (get-in @receipts [launch-command-id :instance-id])]
                         (apply! (assoc command :op :instance/end :instance-id instance-id))
                         (get (swap! receipts assoc launch-command-id {:status :cancelled}) launch-command-id))
                       :else (apply! command)))
         device (session/create (assoc (:options h) :dispatch! dispatch!))]
     (assoc h :session device :capture capture :calls calls :receipts receipts :apply! apply!))))

(deftest captured-grid-holds-use-one-owner-through-queue-fire-and-teardown
  (doseq [kind [:push-2 :push-3 :push-3-mpe]]
    (testing (name kind)
      (let [{:keys [session capture calls receipts callbacks show now apply!] :as h} (grid-capture kind)]
        (try
          (if (= kind :push-2) (ready! h) (session/open! session))
          (let [receive (last @callbacks)
                down (conj (:held capture) 127) up (conj (:held capture) 0)
                release-for (fn [launch release]
                              (is (= {:op :cue/cancel-launch :reason :held-release
                                      :launch-command-id (:command-id launch) :source (:source launch)}
                                     (select-keys release [:op :reason :launch-command-id :source]))))]
            (reset! now 25)
            (receive down)
            (let [launch (last @calls)]
              (is (= {:beats 1/2} (:grid launch)))
              (is (= {:time-ms 25} (:raw launch)))
              (is (= (:command-id launch) (:gesture-id launch)))
              (is (empty? (:instances @show)))
              (receive up)
              (release-for launch (last @calls))
              (is (= :cancelled (get-in @receipts [(:command-id launch) :status]))))
            (receive down)
            (let [launch (last @calls)
                  _ (receive (:blackout capture))
                  result (apply! (dissoc launch :grid :raw))
                  id (get-in result [:ack :instance-id])]
              (is (= :blackout/set (:op (last @calls))))
              (is (nil? (:grid (last @calls))))
              (is (true? (:blackout? @show)))
              (swap! receipts assoc (:command-id launch) {:status :fired :instance-id id})
              (session/refresh! session)
              (let [local (:local (session/snapshot session))]
                (is (= id (if (= kind :push-3-mpe) (get-in local [:mpe :selected-instance]) (:selected-instance local)))))
              (receive up)
              (release-for launch (last @calls))
              (is (= :releasing (get-in @show [:instances id :phase]))))
            (receive down)
            (let [launch (last @calls)]
              (session/close! session true)
              (release-for launch (last @calls))
              (is (empty? (:errors (session/snapshot session))))))
          (finally (session/close! session true)))))))

(defn- fire-captured-launch! [{:keys [session receipts apply!]} launch]
  (let [{:keys [status instance-id]} (:ack (apply! (dissoc launch :grid :raw)))]
    (is (= :accepted status))
    (swap! receipts assoc (:command-id launch) {:status :fired :instance-id instance-id})
    (session/refresh! session)
    instance-id))

(deftest push-2-keeps-grid-pad-receipts-and-encoder-edits-independent
  (let [{:keys [session callbacks show calls receipts] :as h}
        (grid-capture :push-2 {:operator-gestures? true} {:operator-id :push-operator})]
    (try
      (ready! h)
      (let [receive (last @callbacks)]
        (receive [0x90 36 127])
        (let [held (last @calls)
              held-id (fire-captured-launch! h held)]
          (receive [0x90 37 127])
          (let [latched (last @calls)]
            (receive [0x90 0 127])
            (receive [0xb0 71 1])
            (is (= [:cue/launch :cue/launch :gesture/begin :gesture/sample] (mapv :op @calls)))
            (is (every? #(not (contains? % :grid)) (take-last 2 @calls)))
            (is (= :pending (get-in @receipts [(:command-id latched) :status])))
            (let [latched-id (fire-captured-launch! h latched)]
              (is (= latched-id (get-in (session/snapshot session) [:local :selected-instance])))
              (receive [0xb0 71 1])
              (receive [0xb0 59 127])
              (let [[end release] (take-last 2 @calls)
                    history (get-in @show [:control :edit-history])]
                (is (= :suspended (:status (session/snapshot session))))
                (is (= {:op :gesture/end :last-sequence 2 :instance-id held-id}
                       (select-keys end [:op :last-sequence :instance-id])))
                (is (= :cue/cancel-launch (:op release)))
                (is (= (:command-id held) (:launch-command-id release)))
                (is (= :releasing (get-in @show [:instances held-id :phase])))
                (is (= :running (get-in @show [:instances latched-id :phase])))
                (is (= 0.5 (get-in @show [:instances latched-id :params :level])))
                (is (= {:target [:instance-param held-id :level] :actor :push-operator :before 0.5 :after 0.52}
                       (select-keys (get-in history [:nodes 1]) [:target :actor :before :after])))
                (is (empty? (:open history)))
                (is (empty? (:errors (session/snapshot session)))))))))
      (finally (session/close! session true)))))

(deftest push-2-suspends-with-all-pad-holds-and-encoder-edits
  (let [{:keys [session callbacks show calls] :as h}
        (grid-capture :push-2 {:operator-gestures? true} {:operator-id :push-operator})
        parameters (mapv #(keyword (str "value-" %)) (range 8))
        schema {:type :number :default 0.5 :bounds [0 1]}]
    (try
      (swap! show (fn [show]
                    (-> show
                        (assoc-in [:registry :effects :wash :param-order] parameters)
                        (assoc-in [:registry :effects :wash :params] (zipmap parameters (repeat schema)))
                        (assoc-in [:pages :main :cells]
                                  (into {} (for [x (range 8) y (range 8)] [[x y] :held]))))))
      (ready! h)
      (let [receive (last @callbacks)]
        (receive [0x90 36 127])
        (fire-captured-launch! h (last @calls))
        (doseq [note (range 37 100)] (receive [0x90 note 127]))
        (doseq [index (range 8)]
          (receive [0x90 index 127])
          (receive [0xb0 (+ 71 index) 1]))
        (let [launch-ids (into #{} (keep (fn [command]
                                          (when (= :cue/launch (:op command)) (:command-id command)))) @calls)
              prior-count (count @calls)]
          (receive [0xb0 59 127])
          (let [teardown (drop prior-count @calls)]
            (is (= 64 (count launch-ids)))
            (is (= {:gesture/end 8 :cue/cancel-launch 64} (frequencies (map :op teardown))))
            (is (= launch-ids (set (keep :launch-command-id teardown))))
            (is (= 8 (get-in @show [:control :edit-history :cursor])))
            (is (empty? (get-in @show [:control :edit-history :open])))
            (is (= :suspended (:status (session/snapshot session))))
            (is (empty? (:errors (session/snapshot session)))))))
      (finally (session/close! session true)))))

(deftest grid-release-does-not-wait-for-a-launch-receipt
  (doseq [[kind {:keys [profile held]}] grid-captures]
    (testing (name kind)
      (let [profile (profile {:launch-grid {:bars 1}})
            state (assoc (:initial-state profile) :ready? true)
            show (initial-model)
            input (fn [state raw id]
                    ((:input profile) state ((:decode profile) raw) show
                     {:command-id id :show-id :show :epoch 1 :source {:adapter (:id profile) :session-id "grid"}}))
            pressed (input state (conj held 127) "press")
            released (input (:state pressed) (conj held 0) "release")
            repressed (input (:state released) (conj held 127) "next-press")
            launch (first (:commands pressed))
            late ((:ack profile) (:state repressed) launch {:status :fired :instance-id "old-instance"})]
        (is (= (:command-id launch) (:launch-command-id (first (:commands released)))))
        (is (= (:source launch) (:source (first (:commands released)))))
        (is (= :cue/cancel-launch (:op (first (:commands released)))))
        (is (nil? (:selected-instance (:state late))))
        (is (nil? (get-in (:state late) [:mpe :selected-instance])))
        (is (empty? (:commands late)))))))

(deftest captured-grid-leaves-latched-stop-immediate-and-discards-a-previous-epoch
  (doseq [kind [:push-2 :push-3]]
    (testing (name kind)
      (let [{:keys [session capture calls callbacks show apply!] :as h} (grid-capture kind)]
        (try
          (if (= kind :push-2) (ready! h) (session/open! session))
          (let [receive (last @callbacks)
                instance (apply! {:command-id "latched" :source {:adapter :test} :time-ms 0
                                  :epoch (:epoch @show) :show-id (:show-id @show)
                                  :op :cue/launch :cue-id :latched})
                id (get-in instance [:ack :instance-id])]
            (receive (conj (:latched capture) 127))
            (is (= {:op :instance/end :instance-id id}
                   (select-keys (last @calls) [:op :instance-id :grid])))
            (is (= :releasing (get-in @show [:instances id :phase])))
            (receive (conj (:held capture) 127))
            (let [before @calls]
              (swap! show #(-> % (update :epoch inc) (assoc :instances {})))
              (receive (conj (:held capture) 0))
              (is (= before @calls))
              (receive (conj (:held capture) 127))
              (is (not= (:command-id (last before)) (:command-id (last @calls))))
              (is (= (:epoch @show) (:epoch (last @calls))))))
          (finally (session/close! session true)))))))

(deftest invalid-push-grid-is-rejected-before-transport-acquisition
  (doseq [[_ {:keys [profile]}] grid-captures, grid [nil {} {:ms 500} {:beats 0} {:bars 1 :beats 1}]]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Push launch grid" (profile {:launch-grid grid})))))

(deftest a-push-2-answering-with-its-own-device-id-becomes-ready
  ;; Requests go out with a configured ID 0; the hardware answers as 1.
  (let [h (harness {:profile (push/profile {:device-id 0})}) device (:session h)
        reply! (fn [message] ((last @(:callbacks h)) message))]
    (session/open! device)
    (doseq [index (range 128)]
      (reply! (assoc (codec/palette-write 1 index [index 0 0 31]) 6 4)))
    (is (true? (get-in (session/snapshot device) [:local :ready?])))
    (is (= 8 (count (get-in (session/snapshot device) [:local :last-leds]))))
    (dotimes [_ 8] (reply! [0xf0 0 0x21 0x1d 1 1 9 100 0xf7]))
    (is (= 64 (count (get-in (session/snapshot device) [:local :last-leds]))) "LED acks from ID 1 count")
    (session/close! device)))

(deftest opens-explicitly-queries-palettes-in-order-and-diffs-output
  (let [h (harness) device (:session h)]
    (is (= [] @(:log h)))
    (session/open! device)
    (is (= :active (:status (session/snapshot device))))
    (is (= (codec/palette-request 1 0) (second (first (filter #(= :midi/send (first %)) @(:log h))))))
    (palette! h 5)
    (is (= {} (get-in (session/snapshot device) [:local :palettes])))
    (doseq [index (range 128)] (palette! h index))
    (is (true? (get-in (session/snapshot device) [:local :ready?])))
    (is (= 128 (count (get-in (session/snapshot device) [:local :palettes]))))
    (is (some #(= [:midi/send (codec/sysex 1 [10 1])] %) @(:log h)))
    (is (some #(= [:midi/send (codec/sysex 1 [30 1])] %) @(:log h)))
    (is (= 8 (count (get-in (session/snapshot device) [:local :last-leds]))))
    (dotimes [_ 8] (led-ack! h))
    (is (= 64 (count (get-in (session/snapshot device) [:local :last-leds]))))
    (let [before @(:log h)]
      (session/refresh! device)
      (is (= before @(:log h)) "unchanged views produce no MIDI/display sends"))
    (session/close! device)))

(deftest held-and-latching-cues-use-real-shared-model
  (let [h (ready! (harness)) receive (last @(:callbacks h)) device (:session h)]
    (receive [0x90 36 100])
    (let [id (first (keys (:instances @(:show h))))]
      (is (= :held (get-in @(:show h) [:instances id :launch-mode])))
      (is (= {:adapter :push-2 :session-id "device-a"} (get-in @(:show h) [:instances id :source])))
      (receive [0xb0 71 10])
      (is (= 0.6 (get-in @(:show h) [:instances id :params :level])))
      (receive [0x80 36 0])
      (is (= :releasing (get-in @(:show h) [:instances id :phase]))))
    (receive [0x90 37 127])
    (let [id (get-in (session/snapshot device) [:local :selected-instance])]
      (receive [0x80 37 0])
      (is (= :running (get-in @(:show h) [:instances id :phase])))
      (receive [0x90 37 127])
      (is (= :releasing (get-in @(:show h) [:instances id :phase])))
      (receive [0x90 37 127])
      (is (nil? (get-in @(:show h) [:instances id]))))
    (session/close! device)))

(deftest user-mode-handoff-restores-palettes-and-reopens-display
  (let [h (ready! (harness)) receive (last @(:callbacks h)) device (:session h)]
    (receive [0x90 36 127])
    (receive [0xb0 59 127])
    (is (= :suspended (:status (session/snapshot device))))
    (is (= 1 (count (filter #(= [:display/close] %) @(:log h)))))
    (is (every? #(= :releasing (:phase %)) (vals (:instances @(:show h)))))
    (is (some #(= [:midi/send (codec/palette-write 1 36 [36 0 0 31])] %) @(:log h)))
    (let [before (:revision @(:show h))]
      (receive [0x90 37 127])
      (is (= before (:revision @(:show h)))))
    (receive [0xb0 59 127])
    (is (= :active (:status (session/snapshot device))))
    (is (= 2 @(:display-count h)))
    (is (false? (get-in (session/snapshot device) [:local :ready?])))
    (session/close! device)
    (session/close! device)
    (is (= 1 (count (filter #(= [:midi/close] %) @(:log h)))))))

(deftest disconnect-releases-holds-skips-restoration-and-rejects-stale-callbacks
  (let [h (ready! (harness)) old-receive (first @(:callbacks h)) device (:session h)]
    (old-receive [0x90 36 127])
    (let [before (count (filter #(= :midi/send (first %)) @(:log h)))]
      (session/close! device true)
      (is (= before (count (filter #(= :midi/send (first %)) @(:log h))))))
    (is (every? #(= :releasing (:phase %)) (vals (:instances @(:show h)))))
    (session/open! device)
    (let [before (session/snapshot device)]
      (old-receive [0x90 37 127])
      (is (= before (session/snapshot device))))
    (session/close! device)))

(deftest partial-open-failure-closes-acquired-midi
  (let [h (harness {:display {:open! #(throw (ex-info "display failed" {}))}})]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"display failed" (session/open! (:session h))))
    (is (= :failed (:status (session/snapshot (:session h)))))
    (is (= 1 (count (filter #(= [:midi/close] %) @(:log h)))))))

(deftest missing-native-library-also-cleans-up-acquired-midi
  (let [h (harness {:display {:open! #(throw (UnsatisfiedLinkError. "native unavailable"))}})]
    (is (thrown? UnsatisfiedLinkError (session/open! (:session h))))
    (is (= :failed (:status (session/snapshot (:session h)))))
    (is (= 1 (count (filter #(= [:midi/close] %) @(:log h)))))))

(deftest independent-sessions-cannot-close-or-change-each-other
  (let [a (ready! (harness)) b (ready! (harness {:session-id "device-b"}))]
    ((last @(:callbacks a)) [0x90 36 127])
    ((last @(:callbacks b)) [0x90 37 127])
    (let [before-b @(:log b)]
      (session/close! (:session a))
      (is (= before-b @(:log b)))
      (is (= :active (:status (session/snapshot (:session b)))))
      (is (= :running (:phase (first (vals (:instances @(:show b))))))))
    (session/close! (:session b))))

(deftest palette-and-led-timeouts-do-not-invent-capabilities-or-flood
  (let [h (harness {:profile (push/profile {:timeout-ms 100})})]
    (session/open! (:session h))
    (reset! (:now h) 101)
    (session/refresh! (:session h))
    (is (= :palette-timeout (get-in (session/snapshot (:session h)) [:failure :code])))
    (is (= :failed (:status (session/snapshot (:session h)))))
    (is (= 1 (count (filter #(= :midi/send (first %)) @(:log h)))))
    (session/close! (:session h)))
  (let [h (ready! (harness {:profile (push/profile {:timeout-ms 100})}))]
    (doseq [time [101 202 303]] (reset! (:now h) time) (session/refresh! (:session h)))
    (is (= :led-timeout (get-in (session/snapshot (:session h)) [:failure :code])))
    (is (= :failed (:status (session/snapshot (:session h)))))
    (let [before @(:log h)]
      (session/refresh! (:session h))
      (is (= before @(:log h))))
    (session/close! (:session h))))

(deftest generic-midi-osc-and-sensor-use-same-command-path
  (doseq [[profile messages expected]
          [[(generic/profile {:kind :midi :bindings [{:event {:type :control-change :controller 7}
                                                      :command {:op :master/set} :output-range [0 1]}]})
            [[0xb0 7 127]] 1.0]
           [(generic/profile {:kind :osc :mappings {"/master" {:op :master/set}}})
            [{:path "/master" :args [0.3]}] 0.3]
           [(generic/profile {:kind :sensor :bindings [{:event {:control :distance}
                                                        :command {:op :master/set}
                                                        :input-range [0 100] :output-range [0 1]}]})
            [{:control :distance :value 25}] 0.25]]]
    (let [h (harness {:profile profile :display nil})]
      (session/open! (:session h))
      (doseq [message messages] ((last @(:callbacks h)) message))
      (is (== expected (:master @(:show h))))
      (session/close! (:session h)))))

(deftest generic-note-holds-ignore-pressure-and-release-on-close
  (let [profile (generic/profile {:bindings [{:event {:type :note-on :note 60} :cue-id :held}]})
        h (harness {:profile profile :display nil})]
    (session/open! (:session h))
    ((last @(:callbacks h)) [0xa0 60 127])
    (is (= {} (:instances @(:show h))))
    ((last @(:callbacks h)) [0x90 60 127])
    (is (= 1 (count (:instances @(:show h)))))
    (session/close! (:session h))
    (is (= :releasing (:phase (first (vals (:instances @(:show h)))))))))

(deftest scheduling-is-owned-and-old-ticks-cannot-affect-resumed-session
  (let [ticks (atom []) cancellations (atom 0)
        h (harness {:schedule! (fn [tick] (swap! ticks conj tick) #(swap! cancellations inc))})
        device (:session h)]
    (session/open! device)
    (is (= 1 (count @ticks)))
    (session/suspend! device)
    (is (= 1 @cancellations))
    (session/resume! device)
    (is (= 2 (count @ticks)))
    (let [before (session/snapshot device)]
      ((first @ticks))
      (is (= before (session/snapshot device))))
    (session/close! device)
    (is (= 2 @cancellations))))

(deftest transport-failure-closes-owned-resources-and-releases-holds
  (let [h (ready! (harness)) device (:session h) receive (last @(:callbacks h))]
    (receive [0x90 36 127])
    ;; Replacement transport fails only when feedback next writes. The session
    ;; still owns the acquired handles and must release them exactly once.
    (let [midi-closed (promise)
          failing (-> device
                      (assoc-in [:options :midi :send!] (fn [_ _] (throw (ex-info "unplugged" {}))))
                      (update-in [:options :midi :close!]
                                 (fn [close!]
                                   (fn [handle]
                                     (close! handle)
                                     (deliver midi-closed true)))))]
      (try
        (session/receive! failing [0xf0 0 0x21 0x1d 0 1 9 100 0xf7])
        (is (= :failed (:status (session/snapshot failing))))
        (is (every? #(= :releasing (:phase %)) (vals (:instances @(:show h)))))
        (is (= 1 (count (filter #(= [:display/close] %) @(:log h)))))
        (is (true? (deref midi-closed 2000 false)) "The failed callback hands off MIDI close")
        (finally (session/close! failing true)))
      (is (= 1 (count (filter #(= [:midi/close] %) @(:log h))))))))

(deftest model-epoch-change-clears-gestures-but-retains-physical-palette-ownership
  (let [h (ready! (harness)) receive (last @(:callbacks h)) device (:session h)]
    (receive [0x90 36 127])
    (reset! (:show h) (model/new-show (assoc (dissoc @(:show h) :control) :epoch 1 :instances {})))
    (session/refresh! device)
    (is (= {} (get-in (session/snapshot device) [:local :holds])))
    (is (= 128 (count (get-in (session/snapshot device) [:local :palettes]))))
    (receive [0x80 36 0])
    (is (= {} (:instances @(:show h))))
    (session/close! device)))

(deftest sensor-thresholds-have-edge-semantics
  (let [profile (generic/profile {:kind :sensor
                                  :bindings [{:id :duck-motion :event {:control :motion}
                                              :cue-id :held :threshold 0.6}]})
        h (harness {:profile profile :display nil})]
    (session/open! (:session h))
    (doseq [value [0.2 0.7 0.8 0.9]] ((last @(:callbacks h)) {:control :motion :value value}))
    (is (= 1 (count (:instances @(:show h)))))
    ((last @(:callbacks h)) {:control :motion :value 0.1})
    (is (= :releasing (:phase (first (vals (:instances @(:show h)))))))
    (session/close! (:session h))))

(deftest idle-device-watchdog-detects-disconnection-and-releases-held-cues
  (let [h (ready! (harness {:profile (push/profile {:timeout-ms 100})}))
        device (:session h) receive (last @(:callbacks h))]
    (dotimes [_ 8] (led-ack! h))
    (receive [0x90 36 127])
    (dotimes [_ 2] (led-ack! h))
    (reset! (:now h) 51)
    (session/refresh! device)
    (is (= [:midi/send (codec/sysex 1 [9])] (last (filter #(= :midi/send (first %)) @(:log h)))))
    (doseq [time [152 253 354]] (reset! (:now h) time) (session/refresh! device))
    (is (= :failed (:status (session/snapshot device))))
    (is (every? #(= :releasing (:phase %)) (vals (:instances @(:show h)))))
    (is (= 1 (count (filter #(= [:midi/close] %) @(:log h)))))))

(deftest simultaneous-devices-share-one-authoritative-dispatcher-without-lost-commands
  (let [profile (generic/profile {:bindings [{:event {:type :control-change :controller 7}
                                             :command {:op :master/set} :output-range [0 1]}]})
        a (harness {:profile profile :display nil})
        b (harness {:session-id "device-b" :profile profile :display nil
                    :model! (get-in a [:options :model!])
                    :dispatch! (get-in a [:options :dispatch!])})
        gate (promise)]
    (session/open! (:session a))
    (session/open! (:session b))
    (let [jobs (mapv (fn [h]
                       (future @gate
                               (dotimes [n 50] ((last @(:callbacks h)) [0xb0 7 n])))) [a b])]
      (try
        (deliver gate true)
        (is (every? #(not= ::timeout (deref % 5000 ::timeout)) jobs))
        (is (= 100 (:revision @(:show a))))
        (let [commands (map second (filter #(= :command (first %)) @(:log a)))]
          (is (= 100 (count (set (map :command-id commands)))))
          (is (= #{"device-a" "device-b"} (set (map #(get-in % [:source :session-id]) commands)))))
        (finally
          (doseq [job jobs] (future-cancel job))
          (session/close! (:session a))
          (session/close! (:session b)))))))

(deftest closing-resources-does-not-depend-on-host-model-availability
  (let [h (harness) device (:session h)]
    (session/open! device)
    (session/close! (assoc-in device [:options :model!]
                             #(throw (ex-info "host stopped" {}))))
    (is (= :closed (:status (session/snapshot device))))
    (is (= 1 (count (filter #(= [:midi/close] %) @(:log h)))))
    (is (= 1 (count (filter #(= [:display/close] %) @(:log h)))))
    (is (some #{"host stopped"} (:errors (session/snapshot device))))))

(deftest visualization-feedback-owns-only-its-mounted-session
  (let [model (initial-model)
        operations (atom []) seen-input (atom nil)
        source {:open! #(do (swap! operations conj :open) :surface)
                :project! (fn [_ _ m] (assoc m :projected true))
                :close! (fn [_] (swap! operations conj :close))}
        profile {:id :test :input (fn [state _ m _] (reset! seen-input m) {:state state})
                 :feedback (fn [state m _] (swap! operations conj (:projected m)) {:state state})}
        device (session/create {:session-id "display" :profile profile :feedback-source source
                                :model! (constantly model) :now-ms! (constantly 0) :dispatch! identity})]
    (session/open! device)
    (session/receive! device :press)
    (is (identical? model @seen-input))
    (session/suspend! device)
    (let [before @operations]
      (session/refresh! device)
      (is (= before @operations)))
    (session/resume! device)
    (session/close! device)
    (is (= [:open true true :close :open true :close] @operations))))

(deftest continuously-moving-pad-colors-share-the-midi-budget
  (let [red (atom 0)
        h (harness {:feedback-source
                    {:open! #(Object.) :close! (fn [_])
                     :project! (fn [_ _ m]
                                 (assoc m :afterglow.control.views/pad-colors
                                        {:held [(/ (mod (swap! red inc) 15) 15.0) 0.0 0.0]}))}})
        coords (for [x (range 8) y (range 8)] [x y])]
    (swap! (:show h) assoc-in [:pages :main :cells] (zipmap coords (repeat :held)))
    (try
      (ready! h)
      (dotimes [_ 7] (led-ack! h))
      (is (= (set coords) (set (keys (get-in (session/snapshot (:session h)) [:local :last-leds])))))
      (finally (session/close! (:session h))))))

(deftest closing-midi-waits-for-an-in-flight-input-without-deadlock
  ;; CoreMIDI's disconnect blocks until a running input callback returns, and
  ;; that callback takes the session lock in receive!. Closing the port while
  ;; holding the lock froze a Push 3 disconnect on hardware.
  (let [finished (promise)
        h (harness)
        callback (fn [] (last @(:callbacks h)))
        midi (assoc (get-in h [:options :midi])
                    :close! (fn [_]
                              (let [input (Thread. #((callback) [0x90 36 127]))]
                                (.start input)
                                (.join input 2000)
                                (deliver finished (not (.isAlive input))))))
        h (assoc h :session (session/create (assoc (:options h) :midi midi)))]
    (ready! h)
    (session/close! (:session h))
    (is (true? (deref finished 3000 :timeout)))
    (is (= :closed (:status (session/snapshot (:session h)))))))

;; Interleavings from the review of afterglow#251: simulated transports only.

(defn- await! [p]
  (let [result (deref p 5000 ::timeout)]
    (is (not= ::timeout result))
    result))

(defn- in-background [operation]
  (let [result (promise)]
    (doto (Thread. ^Runnable #(deliver result (try (operation) (catch Throwable error error))))
      (.setDaemon true)
      (.start))
    result))

(defn- bare-session [options]
  (session/create (merge {:session-id :interleaving
                          :model! (constantly {:show-id "show" :epoch 0})
                          :dispatch! (constantly {:status :accepted})
                          :now-ms! (constantly 0)
                          :profile {:id :interleaving}}
                         options)))

(deftest midi-closes-only-after-every-enclosing-lock-acquisition-unwinds
  ;; A profile disconnect from receive!, a failed MIDI send during input or a
  ;; refresh, and a failed startup refresh all close from inside an outer
  ;; locked call. The close still has to run with the monitor free.
  (doseq [mode [:direct :disconnect :input-error :refresh-error :startup-refresh-error]]
    (testing mode
      (let [held-during-close (promise)
            device (promise)
            callback (atom nil)
            fail? (atom (= mode :startup-refresh-error))
            profile (case mode
                      :disconnect {:input (fn [& _] {:lifecycle :disconnect})}
                      :input-error {:input (fn [& _] {:midi [[144 36 127]]})}
                      (:refresh-error :startup-refresh-error) {:feedback (fn [& _] {:midi [[144 36 127]]})}
                      {})
            midi {:open! (fn [receive] (reset! callback receive) :handle)
                  :send! (fn [& _] (when @fail? (throw (Exception. "send failed"))))
                  :close! (fn [_] (deliver held-during-close (Thread/holdsLock (:lock @device))))}]
        (deliver device (bare-session {:profile profile :midi midi}))
        (try
          (session/open! @device)
          (reset! fail? true)
          (case mode
            :direct (session/close! @device)
            (:disconnect :input-error) (@callback :event)
            :refresh-error (session/refresh! @device))
          (catch Exception _))
        (is (false? (await! held-during-close)))
        (is (#{:closed :failed} (:status (session/snapshot @device))))))))

(deftest a-reopen-waits-for-the-previous-midi-teardown
  ;; Java Sound can hand the same provider device to the next open. If the old
  ;; close finished after the reopen, the new session would hold a closed port.
  (doseq [mode [:close :startup-failure]]
    (testing mode
      (let [close-started (promise)
            allow-close (promise)
            endpoint-open (atom false)
            first-display? (atom true)
            closes (atom 0)
            opens (atom 0)
            midi {:open! (fn [_] (swap! opens inc) {:owned? (compare-and-set! endpoint-open false true)})
                  :close! (fn [{:keys [owned?]}]
                            (when (= 1 (swap! closes inc))
                              (deliver close-started true)
                              (await! allow-close))
                            (when owned? (reset! endpoint-open false)))}
            display (when (= mode :startup-failure)
                      {:open! (fn [] (if (compare-and-set! first-display? true false)
                                       (throw (Exception. "first display fails"))
                                       :display))
                       :render! (fn [& _])
                       :close! (fn [_])})
            device (bare-session (cond-> {:midi midi} display (assoc :display display)))]
        (when (= mode :close) (session/open! device))
        (let [first-result (in-background #(if (= mode :close) (session/close! device) (session/open! device)))]
          (await! close-started)
          (let [reopen (in-background #(session/open! device))]
            (Thread/sleep 50)
            (is (not (realized? reopen)) "the reopen waits for the old close")
            (is (= 1 @opens) "no second open while the old port is closing")
            (deliver allow-close true)
            (await! first-result)
            (is (map? (await! reopen)))
            (is (= :active (:status (session/snapshot device))))
            (is (true? @endpoint-open))
            (is (true? (:owned? (:midi @(:resources device)))))))))))

(deftest a-late-close-error-keeps-the-new-generation
  (let [message-read (promise)
        allow-message (promise)
        opens (atom 0)
        midi {:open! (fn [_] (swap! opens inc))
              :close! (fn [_]
                        (throw (proxy [IllegalStateException] []
                                 (getMessage []
                                   (deliver message-read true)
                                   (await! allow-message)
                                   "old MIDI close failed"))))}
        device (session/open! (bare-session {:midi midi}))
        closing (in-background #(session/close! device))]
    (await! message-read)
    (let [reopen (in-background #(session/open! device))]
      (Thread/sleep 50)
      (deliver allow-message true)
      (await! closing)
      (is (map? (await! reopen)))
      (let [state (session/snapshot device)]
        (is (= :active (:status state)))
        (is (= 3 (:generation state)))
        (is (some #{"old MIDI close failed"} (:errors state))))
      (is (= 2 (:midi @(:resources device)))))))

(deftest an-explicit-close-waits-for-a-callback-disconnect-teardown
  ;; An input-triggered disconnect closes the port on another thread, so the
  ;; callback can return. A later explicit close must still wait for that
  ;; close before a fresh session takes the same endpoint.
  (let [close-started (promise)
        allow-close (promise)
        endpoint (atom nil)
        callback (atom nil)
        midi {:open! (fn [receive] (reset! callback receive) (let [h (Object.)] (reset! endpoint h) h))
              :close! (fn [h]
                        (deliver close-started true)
                        (await! allow-close)
                        (compare-and-set! endpoint h nil))}
        options {:profile {:id :interleaving :input (fn [& _] {:lifecycle :disconnect})} :midi midi}
        old (session/open! (bare-session options))]
    (@callback :event)
    (is (true? (await! close-started)) "the callback returned while its port closes elsewhere")
    (let [closing (in-background #(session/close! old))]
      (Thread/sleep 50)
      (is (not (realized? closing)) "the explicit close waits outside the lock")
      (is (map? (session/snapshot old)) "the monitor is free meanwhile")
      (deliver allow-close true)
      (is (map? (await! closing))))
    (let [fresh (session/open! (bare-session options))]
      (is (= :active (:status (session/snapshot fresh))))
      (is (some? @endpoint) "the old close did not take the fresh session's endpoint"))))

(defn- shared-endpoint
  "A simulated Java Sound endpoint: the first open owns it, closing the owner
  frees it. :owned? on a session's handle says whether it really holds it."
  []
  (let [open (atom nil)]
    {:open open
     :acquire! (fn [] (let [h (Object.)] {:handle h :owned? (compare-and-set! open nil h)}))
     :release! (fn [{:keys [handle]}] (compare-and-set! open handle nil))}))

(defn- owns-endpoint? [{:keys [open]} device]
  (let [{:keys [handle owned?]} (:midi @(:resources device))]
    (boolean (and owned? (identical? handle @open)))))

(deftest a-teardown-that-reenters-its-own-session-never-takes-the-endpoint-early
  ;; A transport whose close re-enters the session must not wait on itself,
  ;; and a reopen from there would borrow the port it is about to close.
  (let [{:keys [acquire! release!] :as endpoint} (shared-endpoint)
        device (promise)
        reentry (promise)
        midi {:open! (fn [_] (acquire!))
              :close! (fn [h]
                        (session/close! @device)
                        (deliver reentry (try (session/open! @device) :reopened
                                              (catch clojure.lang.ExceptionInfo e (ex-message e))))
                        (release! h))}]
    (deliver device (session/open! (bare-session {:midi midi})))
    (is (map? (await! (in-background #(session/close! @device)))))
    (is (= "A session cannot reopen from its own MIDI teardown" (await! reentry)))
    (is (nil? @(:open endpoint)) "the port is closed, not lent to a replacement")
    (session/open! @device)
    (is (owns-endpoint? endpoint @device) "a later reopen owns the port")))

(deftest a-teardown-of-one-session-waits-for-another-sessions-teardown
  ;; From A's port close, close B (whose callback teardown is blocked) and open
  ;; B's replacement on the shared port: the replacement must wait for B's
  ;; old close and then own the port.
  (let [{:keys [acquire! release!] :as endpoint} (shared-endpoint)
        b-close-started (promise)
        allow-b-close (promise)
        b-callback (atom nil)
        replacement (promise)
        b-midi {:open! (fn [receive] (reset! b-callback receive) (acquire!))
                :close! (fn [h] (deliver b-close-started true) (await! allow-b-close) (release! h))}
        b-options {:profile {:id :b :input (fn [& _] {:lifecycle :disconnect})} :midi b-midi}
        b (session/open! (bare-session b-options))
        a (session/open! (bare-session {:midi {:open! (fn [_] :a)
                                                :close! (fn [_]
                                                          (session/close! b)
                                                          (deliver replacement
                                                                   (session/open! (bare-session b-options))))}}))]
    (@b-callback :event)
    (await! b-close-started)
    (let [closing-a (in-background #(session/close! a))]
      (Thread/sleep 50)
      (is (not (realized? replacement)) "the replacement waits for B's old close")
      (deliver allow-b-close true)
      (is (map? (await! closing-a)))
      (let [fresh (await! replacement)]
        (is (= :active (:status (session/snapshot fresh))))
        (is (owns-endpoint? endpoint fresh))))))

(deftest a-future-started-inside-a-teardown-waits-like-any-other-caller
  ;; A binding would follow the future; the teardown marker must not.
  (let [{:keys [acquire! release!] :as endpoint} (shared-endpoint)
        allow-close (promise)
        device (promise)
        replacement (promise)
        options (fn options [] {:midi {:open! (fn [_] (acquire!))
                               :close! (fn [h]
                                         (future (session/close! @device)
                                                 (deliver replacement (session/open! (bare-session (options)))))
                                         (await! allow-close)
                                         (release! h))}})]
    (deliver device (session/open! (bare-session (options))))
    (let [closing (in-background #(session/close! @device))]
      (Thread/sleep 50)
      (is (not (realized? replacement)) "the future's close waits for the old port close")
      (deliver allow-close true)
      (is (map? (await! closing)))
      (let [fresh (await! replacement)]
        (is (= :active (:status (session/snapshot fresh))))
        (is (owns-endpoint? endpoint fresh))
        (session/close! fresh)))))

(deftest nested-teardowns-of-two-sessions-on-one-thread-never-wait-on-themselves
  ;; A's port close closes B; B's port close closes A again. Both are this
  ;; thread's own enclosing teardowns.
  (let [a (promise) b (promise)
        closes (atom [])
        midi (fn [id other] {:open! (fn [_] id)
                             :close! (fn [_] (swap! closes conj id) (session/close! @other))})]
    (deliver a (session/open! (bare-session {:midi (midi :a b)})))
    (deliver b (session/open! (bare-session {:midi (midi :b a)})))
    (is (map? (await! (in-background #(session/close! @a)))))
    (is (= [:a :b] @closes))
    (is (= :closed (:status (session/snapshot @a)) (:status (session/snapshot @b))))))

(defn- counting-session [extra]
  (let [show (atom (initial-model)) now (atom 0) runs (atom 0)
        profile {:feedback (fn [local _ _] (swap! runs inc) {:state (update local :shown (fnil inc 0))})
                 :decode identity
                 :input (fn [local event _ _] {:state (assoc local :last-event event)})}
        s (session/create (merge {:session-id "idle" :profile profile :model! #(deref show) :now-ms! #(deref now)
                                  :dispatch! (fn [_] nil)} extra))]
    (session/open! s)
    {:session s :show show :now now :runs runs}))

(deftest idle-scheduled-refreshes-skip-feedback-until-something-changes
  (let [{s :session :keys [show now runs]} (counting-session {:idle-feedback-ms 40})
        refresh-runs #(do (reset! runs 0) (session/refresh! s) @runs)]
    (is (pos? @runs) "open runs feedback")
    (is (= 0 (refresh-runs)) "same model and local state: skipped")
    (reset! now 39)
    (is (= 0 (refresh-runs)))
    (reset! now 40)
    (is (= 1 (refresh-runs)) "the clock may matter again after idle-feedback-ms")
    (is (= 0 (refresh-runs)))
    (swap! show assoc :touched true)
    (is (= 1 (refresh-runs)) "a new model runs feedback at once")
    (reset! runs 0)
    (session/receive! s [:press])
    (is (= 1 @runs) "input always runs feedback")
    (is (= 0 (refresh-runs)) "and counts as the last feedback")
    (session/suspend! s)
    (session/resume! s)
    (is (pos? @runs) "resume starts over")
    (is (= 0 (refresh-runs))))
  (let [{s :session :keys [runs]} (counting-session {})]
    (reset! runs 0)
    (dotimes [_ 3] (session/refresh! s))
    (is (= 3 @runs) "without the option every refresh runs feedback"))
  (let [{s :session :keys [now runs]} (counting-session {:idle-feedback-ms 40})]
    (reset! now 1000) (session/refresh! s)
    (reset! now 10) (reset! runs 0) (session/refresh! s)
    (is (= 1 @runs) "a clock that went back runs feedback"))
  (let [{s :session :keys [runs]} (counting-session {:idle-feedback-ms 40
                                                     :feedback-source {:open! (constantly :h) :project! (fn [_ _ m] m)
                                                                       :close! (fn [_])}})]
    (reset! runs 0)
    (dotimes [_ 3] (session/refresh! s))
    (is (= 3 @runs) "a feedback source may read more than the model: never skipped"))
  (is (thrown? clojure.lang.ExceptionInfo (counting-session {:idle-feedback-ms 0})))
  (is (thrown? clojure.lang.ExceptionInfo (counting-session {:idle-feedback-ms ##Inf}))))
