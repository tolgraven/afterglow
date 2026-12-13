(ns afterglow.control.devices.session
  "Explicit device I/O shell. Each session serializes its own resource lifecycle;
  show dispatch remains the host coordinator's responsibility. No work starts at
  namespace load. Profiles are pure transitions; transports are injected maps."
  (:require [afterglow.control.display :as presentation]))

(declare receive! refresh! refresh-session! close! close-locked! suspend! resume!)

(defn create
  "Create an inert session. Required options: :session-id, :profile, :model!
  (snapshot fn), :dispatch! (command -> result/ack synchronously), :now-ms!.
  Grid cue launch/release and opted-in operator gestures may return queue
  receipts. Gesture commands carry the captured :show-id and :epoch. A pending
  gesture carries its final :completion promise. Profiles
  reconcile receipts before input and feedback. A reconciliation that observes
  a newer owner commit can request a fresh snapshot with :refresh-model? true.
  Optional :stale-input [local event envelope] can retain physical input state
  when reconciliation changes the show identity. It returns local state only.
  Optional :midi transport {:open! (fn [receive!] handle), :send! (fn [handle
  messages]), :close! (fn [handle])}; :display uses :open! [] and :render! [handle
  view]. Profiles with :display-presented [local view] observe the most recent
  completed display receipt. The transport calls control.display/presented!
  with the final view only after presentation. Optional :schedule! takes a
  refresh callback and returns cancellation.
  A :feedback-source may supply :open! [], :project! [handle local model] and
  :close! [handle]. Only feedback sees its projection; input always receives
  the committed model. Its handle belongs to the active session. A profile's
  optional :advance [local model envelope] handles logical refresh deadlines
  before projection and may emit commands.
  Hosts should durably queue operator gesture ends and cancels, including those
  dispatched during teardown.
  A host without durable admission can retain the session and call refresh!
  until :pending-gesture-ends is empty, even after the transports close.
  Call open! explicitly; without schedule! the host owns the refresh cadence.
  Optional :idle-feedback-ms lets a scheduled refresh skip feedback while the
  committed model and local state are the same objects its last feedback saw,
  until that many ms (by now-ms!) have passed. Feedback then still runs that
  often for profiles that read the clock (a timeout checked in feedback can
  fire up to that late; keep it below them); input always runs it. A session
  with a :feedback-source, which may read more than the model, never skips."
  [{:keys [session-id profile model! dispatch! now-ms!] :as options}]
  (when-not (and (or (keyword? session-id) (and (string? session-id) (seq session-id)))
                 (map? profile) (every? ifn? [model! dispatch! now-ms!]))
    (throw (ex-info "Session needs ID, profile, model!, dispatch! and now-ms!" {})))
  (when-let [idle (:idle-feedback-ms options)]
    (when-not (and (number? idle) (pos? idle) (Double/isFinite (double idle)))
      (throw (ex-info "Session :idle-feedback-ms must be a positive number" {:idle-feedback-ms idle}))))
  {:options options :lock (Object.) :resources (atom {}) :gesture-ends (atom {})
   ;; What the last feedback ran on, for :idle-feedback-ms (under the lock).
   :last-feedback (volatile! nil)
   :teardown (atom {:pending [] :running 0}) :teardown-gate (Object.)
   :command-prefix (if (or (:grid-launches? profile) (:unique-command-prefix? profile))
                     (str (java.util.UUID/randomUUID)) session-id)
   :state (atom {:status :closed :generation 0 :counter 0
                 :local (:initial-state profile {}) :errors []})})

(defn snapshot [session]
  (let [pending (seq @(:gesture-ends session))]
    (cond-> @(:state session)
      pending (assoc :pending-gesture-ends (mapv key (sort-by (comp pr-str key) pending))))))

(defn- update-state! [session f & args]
  ;; Callers hold the session lock. No user functions run in a CAS retry loop.
  (reset! (:state session) (apply f @(:state session) args)))

(defn- record-message! [session message]
  (update-state! session update :errors #(vec (take-last 32 (conj % message)))))

(defn- record-error! [session error]
  (record-message! session (.getMessage ^Throwable error)))

;; MIDI teardown runs only once no frame of this thread holds the session lock.
;; CoreMIDI's disconnect waits for an in-flight input callback, and that
;; callback waits for the lock in receive!. Closing inside a nested call (a
;; profile :disconnect from receive!, a send failure during refresh) would still
;; hold the outer acquisition. Opening waits, outside the lock, until the
;; previous teardown has finished so a shared endpoint is never closed under a
;; new session.

(def ^:private ^ThreadLocal tearing-down
  "The :teardown atoms of every session whose MIDI teardown this thread is
  running, outermost included; none of them may be waited for here. A
  ThreadLocal, not a binding: a future started inside a teardown is another
  thread and must wait like any other caller."
  (ThreadLocal.))

(defn- own-teardown? [session]
  (contains? (.get tearing-down) (:teardown session)))

(defn- run-teardown! [session thunk]
  (when-let [error (try (thunk) nil (catch Throwable error error))]
    ;; The message is user code and may block: read it before taking the lock.
    (let [message (try (.getMessage ^Throwable error) (catch Throwable _ (str (class error))))]
      (locking (:lock session) (record-message! session message)))))

(defn- run-own-teardown! [session thunk]
  (let [enclosing (.get tearing-down)]
    (.set tearing-down (conj (or enclosing #{}) (:teardown session)))
    (try (run-teardown! session thunk)
         (finally (.set tearing-down enclosing)))))

(defn- teardown-busy? [session]
  (let [{:keys [pending running]} @(:teardown session)]
    (or (seq pending) (pos? running))))

(defn- drain-teardown! [session]
  (when-not (Thread/holdsLock (:lock session))
    (loop []
      (let [[{:keys [pending]}] (swap-vals! (:teardown session)
                                            #(-> % (update :running + (count (:pending %))) (assoc :pending [])))]
        (when (seq pending)
          (doseq [thunk pending]
            (try (run-own-teardown! session thunk)
                 (finally (swap! (:teardown session) update :running dec))))
          (recur))))
    (let [gate (:teardown-gate session)] (locking gate (.notifyAll gate)))))

(defn- await-teardown! [session]
  ;; A caller that already holds the lock, or is itself running teardown (a
  ;; transport close that re-enters the session), would wait on itself.
  (when-not (or (own-teardown? session) (Thread/holdsLock (:lock session)))
    (let [gate (:teardown-gate session)]
      (locking gate
        (while (teardown-busy? session) (.wait gate 50))))))

(defn- drain-teardown-elsewhere! [session]
  ;; Input callbacks run on the transport's own thread, and a port's close can
  ;; wait for that very callback to return. Hand teardown to a fresh thread.
  (when (and (not (Thread/holdsLock (:lock session))) (seq (:pending @(:teardown session))))
    (doto (Thread. ^Runnable #(drain-teardown! session) "afterglow-midi-teardown")
      (.setDaemon true)
      (.start))))

(defmacro ^:private with-session-lock
  "Hold the session lock for body, then run MIDI teardown queued under it once
  this thread's outermost acquisition has unwound. With a leading :callback the
  teardown runs on another thread."
  [session & body]
  (let [[callback? body] (if (= :callback (first body)) [true (next body)] [false body])]
    `(let [session# ~session]
       (try (locking (:lock session#) ~@body)
            (finally (~(if callback? `drain-teardown-elsewhere! `drain-teardown!) session#))))))

(defn- envelope!
  ([session] (envelope! session ((get-in session [:options :model!]))))
  ([session model]
   (let [{:keys [session-id profile now-ms!]} (:options session)
         state (update-state! session update :counter inc)
         now (now-ms!)]
     (when-not (and (number? now) (Double/isFinite (double now)) (<= 0 now))
       (throw (ex-info "Device logical clock must return finite nonnegative milliseconds" {})))
     {:command-id (str (:command-prefix session) ":" (:generation state) ":" (:counter state))
      :show-id (:show-id model) :epoch (:epoch model)
      :source {:adapter (:id profile) :session-id session-id}
      :time-ms (max (:time-ms model 0) now)})))

(defn- show-identity [model]
  [(:show-id model) (:epoch model)])

(defn- adopt-epoch! [session model]
  (let [epoch (:epoch model) state @(:state session)]
    (when-not (= (show-identity model) (show-identity state))
      (update-state! session assoc :show-id (:show-id model) :epoch epoch
                     :local (if-let [reset-model (:reset-model (:profile (:options session)))]
                              (reset-model (:local state))
                              (:initial-state (:profile (:options session)) {}))))))

(defn- grid-launch? [template]
  (and (= :cue/launch (:op template)) (contains? template :grid)))

(defn- dispatch-command! [session template]
  (let [{:keys [dispatch! profile]} (:options session)
        ;; Use current admission time for deferred releases while checking captured show identity.
        envelope (envelope! session)
        op (:op template)
        scheduled-launch? (grid-launch? template)
        timed-cue? (or scheduled-launch? (= :cue/cancel-launch op))
        gesture? (and (:operator-gestures? profile)
                      (#{:gesture/begin :gesture/sample :gesture/end :gesture/cancel} op))
        detached (when (and gesture? (= :gesture/begin op))
                   (get-in @(:gesture-ends session) [(:control-id template) :command]))
        exact-identity? (or gesture? (= :instance/move-after op))
        captured-identity (when (or exact-identity? timed-cue? (= :instance/end op)
                                    (:fence-captured-commands? profile))
                            (select-keys template [:show-id :epoch]))
        stale? (if exact-identity?
                 (not= (show-identity template) (show-identity envelope))
                 (some (fn [[field value]] (not= value (get envelope field))) captured-identity))
        command (cond-> (merge template envelope captured-identity)
                  (and scheduled-launch? (:command-id template)) (assoc :command-id (:command-id template)))
        response (cond
                   stale? {:status :rejected :reason :stale-epoch}
                   detached {:status :rejected :code :gesture-end-pending
                             :detached-gesture (select-keys detached [:show-id :epoch :control-id :gesture-id
                                                                     :instance-id :param :edit-target :component])}
                   (and gesture? (#{:gesture/end :gesture/cancel} op))
                   ;; Preserve feedback and continue releasing other controls.
                   (try (dispatch! command)
                        (catch Exception error
                          (record-error! session error)
                          {:status :rejected :reason :dispatch-error}))
                   :else (dispatch! command))
        ack (or (:ack response) response)
        pending-gesture? (and gesture? (= :pending (:status ack))
                              (instance? clojure.lang.IPending (:completion ack)))]
    (when-not (or (#{:accepted :rejected} (:status ack))
                  (and timed-cue? (#{:pending :fired :cancelled :missed} (:status ack)))
                  pending-gesture?)
      (throw (ex-info "dispatch! must return a synchronous command acknowledgement" {})))
    (update-state! session assoc :last-ack (cond-> ack pending-gesture? (dissoc :completion)))
    [command ack]))

(defn- dispatch-commands! [session commands]
  (let [acknowledge (get-in session [:options :profile :ack])]
    (loop [remaining (seq commands) count 0]
      (when-let [template (first remaining)]
        ;; Push 2 can release 64 held pads and close eight encoder edits at once.
        (when (>= count 72)
          (throw (ex-info "Device transition emitted too many commands" {})))
        (let [[command ack] (dispatch-command! session template)
              result (when acknowledge (acknowledge (:local @(:state session)) command ack))]
          (when result (update-state! session assoc :local (:state result)))
          (recur (concat (next remaining) (:commands result)) (inc count)))))))

(def ^:private gesture-end-retry-ms 100)

(def ^:private gesture-end-limit 8)

(defn- settle-gesture-end! [{:keys [gesture-ends]} command time-ms {:keys [status code reason completion]}]
  (let [control-id (:control-id command)]
    (cond
      (= :pending status) (swap! gesture-ends assoc control-id {:command command :completion completion})
      (#{:dispatch-busy :dispatch-error :queue-full} (or code reason))
      (swap! gesture-ends assoc control-id {:command command :retry-at (+ time-ms gesture-end-retry-ms)})
      ;; :gesture-end-queued means the host already owns the exact same end.
      :else (swap! gesture-ends dissoc control-id))))

(defn- retry-gesture-ends! [{:keys [gesture-ends] :as session}]
  (when (seq @gesture-ends)
    (let [envelope (envelope! session) time-ms (:time-ms envelope)]
      (doseq [[control-id {:keys [command completion retry-at]}] (sort-by (comp pr-str key) @gesture-ends)]
        (cond
          (not= (show-identity command) (show-identity envelope))
          (swap! gesture-ends dissoc control-id)

          completion
          (when (realized? completion)
            (let [ack @completion]
              (update-state! session assoc :last-ack (dissoc ack :completion))
              (settle-gesture-end! session command time-ms ack)))

          (or (nil? retry-at) (>= time-ms retry-at))
          (let [[command ack] (dispatch-command! session command)]
            (settle-gesture-end! session command (:time-ms command) ack)))))))

(defn- send-midi! [session messages]
  (when (seq messages)
    (when-let [handle (:midi @(:resources session))]
      (try ((get-in session [:options :midi :send!]) handle (vec messages))
           (catch Exception error
             (throw (ex-info "Device MIDI/input transport failed" {:device/transport-failed :midi} error)))))))

(defn- open-display! [session]
  (when-let [open! (get-in session [:options :display :open!])]
    (let [handle (open!)
          mailbox (when (get-in session [:options :profile :display-presented]) (atom nil))]
      (swap! (:resources session) #(cond-> (assoc % :display handle)
                                    mailbox (assoc :display-receipt mailbox))))))

(defn- observe-display! [session]
  (when-let [observe (get-in session [:options :profile :display-presented])]
    (when-let [{:keys [sequence receipt view]} (some-> @(:resources session) :display-receipt deref)]
      (let [position [sequence receipt]]
        (when (not= position (:display-receipt-position @(:state session)))
          (update-state! session assoc :display-receipt-position position
                         :local (observe (:local @(:state session)) view)))))))

(defn- render-display! [session view]
  (when (some? view)
    (let [{handle :display mailbox :display-receipt} @(:resources session)]
      (when handle
        (try
          (let [sequence (:counter @(:state session))
                view (if mailbox
                       (vary-meta view assoc ::presentation/receipt
                                  (fn [presented]
                                    (swap! mailbox
                                           #(if (>= sequence (:sequence % -1))
                                              {:sequence sequence :view presented
                                               :receipt (inc (:receipt % 0))}
                                              %))))
                       view)]
            ((get-in session [:options :display :render!]) handle view))
          (catch Exception error
            (throw (ex-info "Device display transport failed" {:device/transport-failed :display} error))))))))

(defn- enact! [session result]
  (when result
    (when (contains? result :state) (update-state! session assoc :local (:state result)))
    (when (seq (:gesture-ends result))
      ;; At most one detached end per control. A new begin waits for that end.
      (let [ends (:gesture-ends session)
            pending (into @ends (map (juxt (comp :control-id :command) identity)) (:gesture-ends result))
            limit (get-in session [:options :profile :gesture-end-limit] gesture-end-limit)]
        (when (> (count pending) limit)
          (throw (ex-info "Device teardown emitted too many gesture ends" {})))
        (reset! ends pending)
        (retry-gesture-ends! session)))
    (dispatch-commands! session (:commands result))
    (send-midi! session (:midi result))
    (render-display! session (:display result))
    (case (:lifecycle result)
      :suspend (suspend! session)
      :resume (resume! session)
      :disconnect (do (update-state! session assoc :failure {:code (get-in result [:state :fault])})
                      (close! session true)
                      (update-state! session assoc :status :failed))
      nil)))

(defn- reconcile! [session model event]
  (let [{:keys [resume-gesture-begins reconcile]} (get-in session [:options :profile])
        resumed (when resume-gesture-begins
                  (resume-gesture-begins (:local @(:state session)) model (set (keys @(:gesture-ends session))) event))]
    (enact! session resumed)
    (let [result (when reconcile (reconcile (:local @(:state session)) model))]
      (enact! session result)
      (if (or (:refresh-model? result) (seq (:commands result)) (seq (:commands resumed)))
        (let [model ((get-in session [:options :model!]))]
          (adopt-epoch! session model)
          model)
        model))))

(defn- close-resource! [session kind]
  (when-let [handle (get @(:resources session) kind)]
    (swap! (:resources session) #(cond-> (dissoc % kind) (= kind :display) (dissoc :display-receipt)))
    (when (= kind :schedule) (update-state! session update :schedule-generation (fnil inc 0)))
    (try (if (= kind :schedule) (handle) ((get-in session [:options kind :close!]) handle))
         (catch Throwable error (record-error! session error)))))

(defn- detach-midi!
  "Take the MIDI handle out of the session under its lock and queue its close
  for after the outermost lock acquisition (see with-session-lock). The
  generation has already moved, so a late input is ignored."
  [session]
  (when-let [handle (:midi @(:resources session))]
    (swap! (:resources session) dissoc :midi)
    (let [close! (get-in session [:options :midi :close!])]
      (swap! (:teardown session) update :pending conj #(close! handle)))))

(defn- start-schedule! [session]
  (when-let [schedule! (when (= :active (:status @(:state session)))
                        (get-in session [:options :schedule!]))]
    (let [schedule-generation (:schedule-generation (update-state! session update :schedule-generation (fnil inc 0)))
          cancel (schedule! #(with-session-lock session
                               (when (= schedule-generation (:schedule-generation @(:state session)))
                                 (refresh! session))))]
      (when-not (ifn? cancel) (throw (ex-info "schedule! must return a cancellation function" {})))
      (reset! (:resources session) (assoc @(:resources session) :schedule cancel)))))

(defn open!
  "Acquire owned transports and start the profile. Repeated open is idempotent.
  On partial failure, acquired resources are closed before the error propagates;
  MIDI closes after the lock is released (see with-session-lock). A reopen first
  waits, outside the lock, for the previous MIDI teardown to finish."
  [session]
  ;; Reopening from this session's own port close would take the endpoint
  ;; before the old handle lets go of it.
  (when (own-teardown? session)
    (throw (ex-info "A session cannot reopen from its own MIDI teardown" {})))
  (let [nested? (Thread/holdsLock (:lock session))]
    (loop []
      (await-teardown! session)
      (when (= ::retry
               (with-session-lock session
                 (cond
                   ;; Another thread detached a port between the wait and the lock.
                   (and (not nested?) (teardown-busy? session)) ::retry
                   ;; Nested, the pending close may be this thread's own: it
                   ;; can't wait, and must not take the endpoint first.
                   (and nested? (teardown-busy? session) (#{:closed :failed} (:status @(:state session))))
                   (throw (ex-info "A session cannot reopen while its MIDI teardown is pending" {}))
                   (#{:closed :failed} (:status @(:state session)))
                   (let [{:keys [profile midi model!]} (:options session)
                         generation (inc (:generation @(:state session)))]
                     (vreset! (:last-feedback session) nil)
                     (update-state! session assoc :status :opening :generation generation
                                    :local (:initial-state profile {}) :epoch (:epoch (model!)) :show-id (:show-id (model!))
                                    :failure nil :last-ack nil)
                     (try
                       (when midi
                         (let [handle ((:open! midi) #(receive! session generation %))]
                           (reset! (:resources session) (assoc @(:resources session) :midi handle))))
                       (open-display! session)
                       (update-state! session assoc :status :active)
                       (when-let [start (:start profile)]
                         (enact! session (start (:local @(:state session)) (model!) (envelope! session))))
                       (refresh! session)
                       (start-schedule! session)
                       (catch Throwable error
                         (record-error! session error)
                         (update-state! session assoc :status :failed :generation (inc generation))
                         (close-resource! session :schedule)
                         (close-resource! session :feedback-source)
                         (close-resource! session :display)
                         (detach-midi! session)
                         (throw error)))))))
        (recur))))
  session)

(defn receive!
  "Deliver an input. Transport callbacks pass their captured generation so old
  listeners cannot affect a reopened session. Manual callers may omit it."
  ([session input] (receive! session (:generation @(:state session)) input))
  ([session generation input]
   (with-session-lock session :callback
     (let [{:keys [profile model!]} (:options session)
           state @(:state session)]
       (when (and (= generation (:generation state)) (#{:active :suspended} (:status state)))
         (try
           (let [event ((get profile :decode identity) input)]
             (when event
               (if (= :suspended (:status state))
                 (when (and (:resume-event? profile) ((:resume-event? profile) event))
                   (resume! session))
                 (let [_ (retry-gesture-ends! session)
                       model (model!)]
                   (adopt-epoch! session model)
                   (observe-display! session)
                   (let [reconciled (reconcile! session model event)]
                     (if (= (show-identity model) (show-identity reconciled))
                       (enact! session ((:input profile) (:local @(:state session)) event
                                        reconciled (envelope! session reconciled)))
                       (when-let [stale-input (:stale-input profile)]
                         (update-state! session update :local stale-input event (envelope! session reconciled)))))
                   (refresh-session! session false)))))
           (catch Exception error
             (record-error! session error)
             (when (:device/transport-failed (ex-data error))
               (close! session true)
               (update-state! session assoc :status :failed))
             ;; Malformed input is reported without relinquishing a healthy port.
             nil))))
     (snapshot session))))

(defn- feedback-model [session local model]
  (if-let [surface (get-in session [:options :feedback-source])]
    (try
      (let [handle (or (:feedback-source @(:resources session))
                       (let [opened ((:open! surface))]
                         (swap! (:resources session) assoc :feedback-source opened)
                         opened))]
        ((:project! surface) handle local model))
      (catch Exception error
        (record-error! session error)
        (close-resource! session :feedback-source)
        model))
    model))

(defn- refresh-session! [session advance?]
  (with-session-lock session
    (try
      (retry-gesture-ends! session)
      (when (= :active (:status @(:state session)))
        (let [{:keys [profile model!]} (:options session)
              model (model!)]
          (adopt-epoch! session model)
          (observe-display! session)
          (let [model (reconcile! session model nil)
                result (when-let [advance (when advance? (:advance profile))]
                         (advance (:local @(:state session)) model (envelope! session model)))
                _ (enact! session result)
                model (if (seq (:commands result)) (model!) model)]
            (adopt-epoch! session model)
            (when-let [feedback (:feedback profile)]
              (let [local (:local @(:state session))
                    idle-ms (get-in session [:options :idle-feedback-ms])
                    now (when idle-ms ((get-in session [:options :now-ms!])))
                    last-feedback @(:last-feedback session)]
                ;; Nothing a pure feedback reads has changed: skip it until the clock may matter.
                (when-not (and idle-ms advance? last-feedback
                               (nil? (get-in session [:options :feedback-source]))
                               (identical? model (:model last-feedback))
                               (identical? local (:local last-feedback))
                               (number? now)
                               ;; A clock that went back runs feedback too.
                               (<= 0 (- now (:at last-feedback)))
                               (< (- now (:at last-feedback)) idle-ms))
                  (enact! session (feedback local (feedback-model session local model) (envelope! session)))
                  (when idle-ms
                    (vreset! (:last-feedback session) {:model model :local (:local @(:state session)) :at now}))))))))
      (catch Exception error
        (record-error! session error)
        (when (:device/transport-failed (ex-data error))
          (close! session true)
          (update-state! session assoc :status :failed))
        (throw error)))
    (snapshot session)))

(defn refresh!
  "Process due profile work and render bounded feedback while active. Also
  attempt due teardown gesture ends if suspended or closed. The caller owns
  any retries after the session scheduler stops."
  [session]
  (refresh-session! session true))

(defn suspend!
  "Release held gestures and restore device state before giving up its display.
  MIDI input stays owned solely to recognize the explicit resume event."
  [session]
  (with-session-lock session
    (when (= :active (:status @(:state session)))
      (let [{:keys [profile model!]} (:options session)]
        (adopt-epoch! session (model!))
        (update-state! session assoc :status :suspended)
        (vreset! (:last-feedback session) nil)
        (close-resource! session :schedule)
        (try
          (when-let [stop (:stop profile)]
            (enact! session (stop (:local @(:state session)) (model!) (envelope! session) false)))
          (catch Exception error (record-error! session error))
          (finally
            (close-resource! session :feedback-source)
            (close-resource! session :display)))))
    (snapshot session)))

(defn resume! [session]
  (with-session-lock session
    (when (= :suspended (:status @(:state session)))
      (let [{:keys [profile model!]} (:options session)]
        (try
          (open-display! session)
          (vreset! (:last-feedback session) nil)
          (update-state! session assoc :status :active :local (:initial-state profile {}) :failure nil)
          (when-let [start (:start profile)]
            (enact! session (start (:local @(:state session)) (model!) (envelope! session))))
          (refresh! session)
          (start-schedule! session)
          (catch Throwable error
            (record-error! session error)
            (close-resource! session :feedback-source)
            (close-resource! session :display)
            (update-state! session assoc :status :suspended)))))
    (snapshot session)))

(defn close!
  "Release only this session's gestures/resources. disconnected? skips protocol
  restoration while still releasing held show instances and closing handles.
  MIDI closes after the lock is released (see with-session-lock). A top-level
  close returns only once every MIDI teardown of this session has finished,
  including one an input callback handed to another thread, so a fresh session
  can safely take the same endpoint. A close nested in a locked call (a profile
  disconnect from receive!) does not wait."
  ([session] (close! session false))
  ([session disconnected?]
   (let [top-level? (not (Thread/holdsLock (:lock session)))]
     (close-locked! session disconnected?)
     (when top-level? (await-teardown! session)))
   (snapshot session)))

(defn- close-locked! [session disconnected?]
  (with-session-lock session
    (let [{:keys [profile model!]} (:options session)
          status (:status @(:state session))]
      (when-not (= :closed status)
        (update-state! session assoc :status :closing)
        (update-state! session update :generation inc)
        (vreset! (:last-feedback session) nil)
        (close-resource! session :schedule)
        (try
          (adopt-epoch! session (model!))
          (when (and (= status :active) (:stop profile))
            (enact! session ((:stop profile) (:local @(:state session)) (model!) (envelope! session) disconnected?)))
          (catch Exception error (record-error! session error))
          (finally
            (close-resource! session :feedback-source)
            (close-resource! session :display)
            (detach-midi! session)
            (update-state! session assoc :status :closed :local (:initial-state profile {}))))))))

(defn reconnect! [session]
  (close! session true)
  (open! session))
