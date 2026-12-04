(ns afterglow.control.devices.held-pad-overlay-test
  (:require [afterglow.control.devices.push-2 :as push-2]
            [afterglow.control.devices.push-3 :as push-3]
            [afterglow.control.devices.push-3-test :as push-3-test]
            [afterglow.control.devices.session :as session]
            [afterglow.control.devices.session-test :as fixture]
            [afterglow.control.display :as display]
            [clojure.test :refer [deftest is testing]]))

(defn overlay [button calls]
  {:host-button button
   :project (fn [draft _ _]
              {:view draft :display {:title (if (:staged? draft) "Choice staged" "Held parameter")
                                     :cells [{:position [0 0]}]}
               :colors {[0 0] (if (:staged? draft) [20 255 50] [255 255 255])}})
   :input (fn [draft {:keys [action position] :as event} _ context]
            (let [{:keys [presented held-targets pad-positions]} context
                  [encoder target] (first held-targets)]
              (cond
                (= :host/overlay-toggle action)
                (do (swap! calls conj [event held-targets pad-positions])
                    (cond
                      (nil? draft) {:state {:target target} :hold-encoder encoder}
                      (:staged? presented) {:state nil :commands [{:op :param/set
                                                                   :instance-id (get-in presented [:target :instance-id])
                                                                   :param :level :value 0.75}]}
                      :else {:state nil}))

                (and (= [0 0] (or position (:position context))) presented)
                {:state (assoc draft :staged? true)})))})

(def buttons {:push-2 90 :push-3 :right})

(defn capture-profile [device mode host & [extra]]
  (let [options (merge {:pad-overlay host :operator-gestures? true} extra)]
    (case device
      :push-2 (push-2/profile options)
      :push-3 (push-3/profile (merge push-3-test/options
                                     {:expression-mode mode :display {:presentation-receipts? true}
                                      :button-bindings {:blackout :blackout}}
                                     options)))))

(def captures
  {:push-2 {:button [0xb0 90] :wrong-button [0xb1 90] :touch [0x90 0] :wrong-touch [0x91 0]
            :pad [0x90 36] :wrong-pad [0x91 36] :launch [0x90 37] :modifier [0xb0 57] :encoder 0}
   :push-3 {:button [0xb4 23] :wrong-button [0xb1 23] :touch [0x92 9] :wrong-touch [0x91 9]
            :pad [0x93 12] :wrong-pad [0x91 12] :launch [0x93 13] :modifier [0xb0 57] :encoder :level}})

(defn last-frame [{:keys [log]}]
  (some (fn [[kind value]] (when (= kind :display/render) value)) (rseq @log)))

(defn local [h] (:local (session/snapshot (:session h))))

(defn settle! [h device]
  (case device
    :push-2 (dotimes [_ 10] (fixture/led-ack! h))
    :push-3 (do (display/presented! (last-frame h))
                (session/refresh! (:session h)))))

(defn run-capture! [device mode f & [extra]]
  (let [calls (atom [])
        h (fixture/harness {:profile (capture-profile device mode (overlay (buttons device) calls) extra)}
                           {:operator-id :capture})
        send! (fn [control value]
                ((last @(:callbacks h)) (conj (get-in captures [device control]) value)))]
    (try
      (if (= :push-2 device) (fixture/ready! h) (session/open! (:session h)))
      (f h calls send!)
      (is (empty? (:errors (session/snapshot (:session h)))))
      (finally (session/close! (:session h))))))

(deftest held-pad-overlays-apply-only-after-current-feedback
  (doseq [[device mode] [[:push-2 nil] [:push-3 :poly-aftertouch] [:push-3 :mono-aftertouch]]]
    (testing (str device " " mode)
      (run-capture! device mode
        (fn [h calls send!]
          (let [click! (fn [control] (send! control 127) (send! control 0))
                current #(get-in @(:show h) [:instances (:selected-instance (local h)) :params :level])
                commands #(keep (fn [[kind command]] (when (= :command kind) (:op command))) @(:log h))]
            (click! :launch)
            (settle! h device)
            (click! :button)
            (send! :modifier 127) (send! :touch 127) (click! :button)
            (send! :touch 0) (send! :modifier 0)
            (click! :wrong-touch) (click! :button)
            (is (empty? @calls))
            (let [old-frame (last-frame h)]
              (send! :touch 127)
              (click! :wrong-button)
              (is (empty? @calls))
              (send! :button 127) (send! :button 127) (send! :wrong-button 0) (send! :button 127)
              (is (= 1 (count @calls)))
              (send! :button 0)
              (is (= {:type :button :action :host/overlay-toggle :control-id (buttons device)} (ffirst @calls)))
              (is (= {:instance-id (:selected-instance (local h)) :param :level
                      :encoder (get-in captures [device :encoder])}
                     (dissoc (-> @calls first second vals first) :component)))
              (is (= (if (= device :push-2) 64 2) (count (nth (first @calls) 2))))
              (send! :wrong-touch 0)
              (is (some? (:pad-overlay (local h))))
              (click! :button)
              (when (= :push-3 device) (display/presented! old-frame))
              (is (= 1 (count @calls)))
              (send! :pad 127)
              (settle! h device)
              (send! :pad 127)
              (is (not (get-in (local h) [:pad-overlay :staged?])))
              (click! :wrong-button)
              (send! :pad 0)
              (click! :wrong-pad)
              (is (not (get-in (local h) [:pad-overlay :staged?])))
              (send! :pad 127)
              (is (true? (get-in (local h) [:pad-overlay :staged?])))
              (is (= 0.5 (current)))
              (click! :button)
              (is (= 0.5 (current)))
              (settle! h device)
              (click! :button)
              (is (= 0.75 (current)))
              (is (= 1 (count (filter #{:param/set} (commands)))))
              (settle! h device)
              (send! :wrong-pad 0)
              (is (if (= :push-2 device)
                    (contains? (:pad-overlay-pressed (local h)) 36)
                    (contains? (:pad-overlay-pads (local h)) [3 12])))
              (send! :pad 0) (send! :touch 0)
              (settle! h device)
              (is (some #{:gesture/end} (commands)))
              (is (= 1 (count (:instances @(:show h))))))))))))

(deftest held-overlays-stay-with-the-first-physical-touch-and-expire-at-lift-or-epoch-change
  (doseq [[device mode] [[:push-2 nil] [:push-3 :poly-aftertouch]]]
    (testing (name device)
      (run-capture! device mode
        (fn [h calls send!]
          (let [click! (fn [control] (send! control 127) (send! control 0))
                selected #(:selected-instance (local h))
                target #(get-in (local h) [:pad-overlay :target :instance-id])]
            (click! :launch)
            (let [owner (selected)]
              (send! :touch 127)
              (send! :pad 127)
              (is (not= owner (selected)))
              (send! :touch 127)
              (click! :button)
              (is (= owner (target)))
              (settle! h device)
              (send! :touch 0)
              (is (nil? (target)))
              (settle! h device)
              (send! :touch 127)
              (send! :button 127)
              (is (= (selected) (target)))
              (settle! h device)
              (swap! (:show h) update :epoch inc)
              (session/refresh! (:session h))
              (settle! h device)
              (send! :button 127) (send! :button 0) (click! :button)
              (is (= 2 (count @calls)))
              (is (nil? (target)))
              (send! :touch 0) (send! :pad 0))))))))

(deftest held-overlay-button-settings-require-free-captured-controls
  (doseq [options [{:pad-overlay (overlay 49 (atom []))}
                   {:pad-overlay (overlay 90 (atom [])) :operator-gestures? true :temporary-encoder-modifier 90}
                   {:pad-overlay (overlay 48 (atom [])) :active-cue-grid? true}]]
    (is (thrown? clojure.lang.ExceptionInfo (push-2/profile options))))
  (doseq [[button extra] [[:unknown {}] [:blackout {}] [:right {:temporary-encoder-modifier :right}]
                          [:right {:button-bindings {:right :page-right}}]
                          [:right {:display {:presentation-receipts? false}}]]]
    (is (thrown? clojure.lang.ExceptionInfo
                 (capture-profile :push-3 :poly-aftertouch (overlay button (atom [])) extra)))))

(deftest an-existing-grid-or-encoder-overlay-keeps-its-input
  (run-capture! :push-2 nil
    (fn [h calls send!]
      (send! :launch 127) (send! :launch 0)
      ((last @(:callbacks h)) [0xb0 48 127])
      (send! :touch 127) (send! :button 127) (send! :button 0)
      (is (= :select (get-in (local h) [:active-grid :mode])))
      (is (empty? @calls)))
    {:active-cue-grid? true})
  (let [custom-owns-button? (atom true)]
    (run-capture! :push-2 nil
      (fn [_ calls send!]
        (send! :launch 127) (send! :launch 0)
        (send! :touch 127)
        (send! :button 127)
        (reset! custom-owns-button? false)
        (send! :button 127)
        (is (empty? @calls))
        (send! :button 0) (send! :button 127)
        (is (= 1 (count @calls))))
      {:encoder-overlay {:input (fn [state event _ _]
                                  (when (and @custom-owns-button? (= 90 (:controller event))) {:state state}))
                         :project (fn [_ _] {})}}))
  (let [calls (atom []) legacy-lifts (atom 0)]
    (run-capture! :push-3 :poly-aftertouch
      (fn [h _ send!]
        (send! :launch 127) (send! :launch 0)
        (send! :touch 127)
        (settle! h :push-3)
        (send! :button 127) (send! :button 0)
        (is (true? (get-in (local h) [:pad-overlay :legacy?])))
        (is (empty? @calls))
        (send! :touch 0)
        (is (= 1 @legacy-lifts))
        (is (nil? (:pad-overlay (local h)))))
      {:pad-overlay (assoc (overlay :right calls)
                           :open-encoder (fn [& _] {:legacy? true})
                           :edit-encoder (fn [_ event]
                                           (when-not (:pressed? event) (swap! legacy-lifts inc))
                                           nil))})))
