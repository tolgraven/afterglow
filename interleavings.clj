(require '[afterglow.control.devices.session :as session])

(defn await! [promise]
  (let [result (deref promise 5000 ::timeout)]
    (assert (not= ::timeout result))
    result))

(defn background [operation]
  (let [result (promise)
        thread (doto (Thread. (fn []
                               (try
                                 (deliver result (operation))
                                 (catch Throwable error (deliver result error)))))
                 (.setDaemon true)
                 (.start))]
    [thread result]))

(defn wait-for-open [^Thread thread result]
  (loop [deadline (+ (System/nanoTime) 5000000000)]
    (cond
      (realized? result) :returned
      (= Thread$State/BLOCKED (.getState thread)) :blocked
      (< (System/nanoTime) deadline) (do (Thread/yield) (recur deadline))
      :else (throw (ex-info "Open did not return or block" {})))))

(defn new-session [options]
  (session/create
   (merge {:session-id :review
           :model! (constantly {:show-id "show", :epoch 0})
           :dispatch! (constantly {:status :accepted})
           :now-ms! (constantly 0)
           :profile {:id :review}}
          options)))

(defn lock-held-case [mode]
  (let [monitor-held (promise)
        current (promise)
        callback (atom nil)
        fail (atom false)
        send-failure (fn [& _] (when @fail (throw (Exception. "send failure"))))
        profile (cond
                  (= mode :disconnect) {:input (fn [& _] {:lifecycle :disconnect})}
                  (= mode :input-error) {:input (fn [& _] {:midi [[144 36 127]]})}
                  (#{:startup-refresh-error :refresh-error} mode) {:feedback (fn [& _] {:midi [[144 36 127]]})}
                  :else {})
        midi {:open! (fn [receive] (reset! callback receive) :handle)
              :send! send-failure
              :close! (fn [_] (deliver monitor-held (Thread/holdsLock (:lock @current))))}
        device (new-session {:profile profile :midi midi})]
    (deliver current device)
    (when (= mode :startup-refresh-error) (reset! fail true))
    (try
      (session/open! device)
      (reset! fail true)
      (case mode
        :direct (session/close! device)
        :disconnect (@callback :event)
        :input-error (@callback :event)
        :refresh-error (session/refresh! device))
      (catch Exception _))
    (let [state (session/snapshot device)]
      {:monitor-held-during-midi-close (await! monitor-held)
       :status (:status state)
       :errors (:errors state)})))

(defn shared-endpoint-case [mode]
  (let [close-started (promise)
        allow-close (promise)
        endpoint-open (atom false)
        first-display? (atom true)
        close-count (atom 0)
        midi {:open! (fn [_]
                       (let [owned? (compare-and-set! endpoint-open false true)]
                         {:owned? owned?}))
              :close! (fn [{:keys [owned?]}]
                        (when (= 1 (swap! close-count inc))
                          (deliver close-started true)
                          (await! allow-close))
                        (when owned? (reset! endpoint-open false)))}
        display (when (= mode :startup-failure)
                  {:open! (fn [] (when (compare-and-set! first-display? true false)
                                   (throw (Exception. "first display fails")))
                            :display)})
        device (new-session {:midi midi :display display})]
    (when (= mode :close) (session/open! device))
    (let [[_ first-result] (background #(case mode
                                        :close (session/close! device)
                                        :startup-failure (session/open! device)))]
      (await! close-started)
      (let [[next-open open-result] (background #(session/open! device))
            interleaving (wait-for-open next-open open-result)
            early-status (:status (session/snapshot device))]
        (deliver allow-close true)
        (let [first (await! first-result)]
          (assert (or (= mode :close) (= "first display fails" (.getMessage ^Throwable first)))))
        (assert (map? (await! open-result)))
        {:open-during-old-close interleaving
         :status-during-old-close early-status
         :final-status (:status (session/snapshot device))
         :endpoint-open @endpoint-open
         :new-handle-owned (:owned? (:midi @(:resources device)))}))))

(defn error-overwrites-new-generation []
  (let [message-called (promise)
        allow-message (promise)
        midi {:open! (fn [_] (Object.))
              :close! (fn [_]
                        (throw
                         (proxy [IllegalStateException] []
                           (getMessage []
                             (deliver message-called true)
                             (await! allow-message)
                             "old MIDI close failed"))))}
        device (session/open! (new-session {:midi midi}))
        [_ close-result] (background #(session/close! device))]
    (await! message-called)
    (let [[open-thread open-result] (background #(session/open! device))
          interleaving (wait-for-open open-thread open-result)
          before-old-error-completes (select-keys (session/snapshot device) [:status :generation])]
      (deliver allow-message true)
      (assert (map? (await! close-result)))
      (assert (map? (await! open-result)))
      {:open-during-error interleaving
       :before-old-error-completes before-old-error-completes
       :final-state (select-keys (session/snapshot device) [:status :generation :errors])
       :midi-handle-present (contains? @(:resources device) :midi)})))

(doseq [mode [:direct :disconnect :input-error :refresh-error :startup-refresh-error]]
  (prn mode (lock-held-case mode)))
(doseq [mode [:close :startup-failure]]
  (prn mode (shared-endpoint-case mode)))
(prn :close-error (error-overwrites-new-generation))
