(ns afterglow.control.system
  "Pure per-instance performance controls. No output buffers or runtime handles
  belong here. Private clocks keep explicit musical and millisecond coordinates."
  (:require [afterglow.time :as time]))

(defn- invalid! [message & [details]]
  (throw (ex-info message {:control/error :invalid-system :details details})))

(defn- unit? [x] (and (time/finite-number? x) (<= 0 x 1)))

(def max-steps
  "The longest step pattern a launch takes."
  64)

(def max-step-bars
  "The longest step length, in bars (or four times as many beats)."
  64)

(defn- validate-steps
  "A step gate (tolglow#1433): {:pattern [true false ...] :step {:beats 1/2}},
  1 to max-steps booleans and one positive beats or bars step of at most
  max-step-bars bars."
  [steps]
  (let [{:keys [pattern step]} (when (map? steps) steps)]
    (when-not (and (map? steps) (= #{:pattern :step} (set (keys steps)))
                   (vector? pattern) (<= 1 (count pattern) max-steps) (every? boolean? pattern)
                   (map? step) (= 1 (count step)) (#{:beats :bars} (ffirst step))
                   (empty? (time/validate-duration step)) (pos? (val (first step)))
                   (<= (val (first step)) (if (= :bars (ffirst step)) max-step-bars (* 4 max-step-bars))))
      (invalid! "A step gate needs 1-64 boolean steps and one positive beats or bars step length of at most 64 bars"))))

(defn validate-options [options]
  (when-not (and (map? options) (every? #{:opacity :gain :attack :release :steps} (keys options)))
    (invalid! "System options accept opacity, gain, attack, release and steps"))
  (when (some? (:steps options)) (validate-steps (:steps options)))
  (when (and (contains? options :opacity) (not (unit? (:opacity options))))
    (invalid! "Opacity must be in [0,1]"))
  (when (and (contains? options :gain) (not (and (time/finite-number? (:gain options)) (<= 0 (:gain options)))))
    (invalid! "Emission gain must be finite and nonnegative"))
  (doseq [key [:attack :release] :when (contains? options key)]
    (when (seq (time/validate-duration (get options key)))
      (invalid! "Attack/release need a musical or explicit ms duration" {:field key})))
  options)

(defn private-clock [instance clock]
  (let [clock (time/frame-clock clock), system (:system instance)]
    (if (:paused? system)
      (merge clock (:paused-clock system))
      (cond-> (update clock :time-ms - (:clock-offset-ms system 0))
        (contains? clock :beat) (update :beat - (:clock-offset-beats system 0))))))

(defn step-open?
  "Does the launch's step gate let this beat through? Steps run on the beat
  grid of the launch's private clock (beat 0 starts step 0), so a pattern
  lines up with bars whenever the launch started, until a pause shifts its
  clock. True without a gate or a beat."
  [instance clock]
  (let [{:keys [pattern step]} (get-in instance [:system :steps])
        beat (:beat clock)]
    (if (and pattern (time/finite-number? beat))
      (let [length (double (:value (time/normalize-duration step (:timing-meter instance))))
            index (long (Math/floor (/ (double beat) length)))]
        (nth pattern (mod index (count pattern))))
      true)))

(defn envelope-level
  "The attack/release envelope's level alone, without the step gate: where a
  new envelope stage starts from."
  [instance clock]
  (if-let [{:keys [kind timer from]} (get-in instance [:system :gate])]
    (let [progress (:progress (time/sample timer clock))]
      (+ from (* (- (if (= kind :release) 0.0 1.0) from) progress)))
    1.0))

(defn gain
  "Independent AR compositing gate times the step gate, sampled without
  changing authored parameters."
  [instance clock]
  (if (step-open? instance clock) (envelope-level instance clock) 0.0))

(defn- gate [instance kind duration clock from]
  (assoc-in instance [:system :gate]
            {:kind kind
             :timer (try (time/start duration (assoc clock :meter (:timing-meter instance)))
                         (catch clojure.lang.ExceptionInfo cause
                           (invalid! "Invalid system envelope clock/duration" (ex-data cause))))
             :from from}))

(defn initialize [instance options clock]
  (validate-options options)
  (let [opacity (:opacity options 1.0)
        instance (assoc instance :system
                        (merge {:opacity opacity :restore-opacity (if (pos? opacity) opacity 1.0)
                                :paused? false :clock-offset-ms 0 :clock-offset-beats 0}
                               options))]
    (cond-> instance
      (:attack options) (gate :attack (:attack options) clock 0.0))))

(defn release-instance
  "Begin release once, using an already private clock. An explicit system release
  overrides the authored release lifecycle; otherwise preserve authored behavior."
  [instance clock]
  (if (= :releasing (:phase instance)) instance
      (let [next (assoc instance :phase :releasing :release-at-ms (:time-ms clock)
                                :release-at-beat (:beat clock))]
        (if-let [duration (get-in instance [:system :release])]
          (gate next :release duration clock (envelope-level instance clock))
          (cond-> next
            (:release-duration instance)
            (assoc :release-timer (time/start (:release-duration instance)
                                             (assoc clock :meter (:timing-meter instance)))))))))

(defn system-release? [instance] (= :release (get-in instance [:system :gate :kind])))

(defn validate-control [command]
  (case (:op command)
    :instance/gain-set (validate-options {:gain (:value command)})
    :instance/opacity-set (when-not (unit? (:value command)) (invalid! "Opacity must be in [0,1]"))
    :instance/envelope-set (let [envelope (:envelope command)]
                             (when-not (and (map? envelope) (seq envelope)
                                            (every? #{:attack :release} (keys envelope)))
                               (invalid! "Envelope needs attack and/or release durations"))
                             (validate-options envelope))
    :instance/steps-set (when (some? (:steps command)) (validate-steps (:steps command)))
    :instance/enter (when (contains? command :attack)
                      (when-not (or (nil? (:attack command)) (empty? (time/validate-duration (:attack command))))
                        (invalid! "Enter needs a musical or explicit ms attack, or nil for an instant entry")))
    (:instance/pause :instance/resume :instance/opacity-toggle) nil
    (invalid! "Unknown system operation" {:op (:op command)}))
  command)

(defn apply-control [instance command global-clock]
  (validate-control command)
  (let [clock (private-clock instance global-clock)]
    (case (:op command)
      :instance/pause
      (if (get-in instance [:system :paused?]) instance
          (-> instance
              (assoc-in [:system :paused?] true)
              (assoc-in [:system :paused-clock] (or (get-in instance [:system :last-clock]) clock))))
      :instance/resume
      (if-not (get-in instance [:system :paused?]) instance
          (-> instance
              (assoc-in [:system :paused?] false)
              (assoc-in [:system :clock-offset-ms] (- (:time-ms global-clock) (:time-ms clock)))
              (assoc-in [:system :clock-offset-beats] (- (:beat global-clock 0) (:beat clock 0)))
              (update :system dissoc :paused-clock)))
      :instance/gain-set (assoc-in instance [:system :gain] (:value command))
      ;; nil clears the step gate.
      :instance/steps-set (if (some? (:steps command))
                            (assoc-in instance [:system :steps] (:steps command))
                            (update instance :system dissoc :steps))
      :instance/opacity-set
      (let [value (:value command)]
        (when-not (unit? value) (invalid! "Opacity must be in [0,1]"))
        (cond-> (assoc-in instance [:system :opacity] value)
          (pos? value) (assoc-in [:system :restore-opacity] value)))
      ;; Bring a prepared (0 % opacity) launch in (tolglow#1434): its restore
      ;; opacity back, faded up from silence along :attack (the launch's own
      ;; system attack unless the command names one; nil enters at once). An
      ;; envelope-set starts from the current level instead, which a launch
      ;; whose attack already finished holds at 1.
      :instance/enter
      (let [attack (if (contains? command :attack) (:attack command) (get-in instance [:system :attack]))
            opened (assoc-in instance [:system :opacity] (get-in instance [:system :restore-opacity] 1.0))]
        (cond
          (= :releasing (:phase instance)) opened
          ;; Already visible: no dip to black, the attack picks up from here.
          (and attack (pos? (val (first attack))))
          (gate opened :attack attack clock (if (pos? (get-in instance [:system :opacity] 1.0)) (envelope-level instance clock) 0.0))
          (pos? (get-in instance [:system :opacity] 1.0)) opened
          :else (update opened :system dissoc :gate)))
      :instance/opacity-toggle
      (let [current (get-in instance [:system :opacity] 1.0)]
        (-> instance
            (assoc-in [:system :restore-opacity] (if (pos? current) current
                                                      (get-in instance [:system :restore-opacity] 1.0)))
            (assoc-in [:system :opacity] (if (pos? current) 0.0
                                              (get-in instance [:system :restore-opacity] 1.0)))))
      :instance/envelope-set
      (let [envelope (:envelope command)
            _ (when-not (and (map? envelope) (seq envelope)
                             (every? #{:attack :release} (keys envelope)))
                (invalid! "Envelope needs attack and/or release durations"))
            _ (validate-options envelope)
            level (envelope-level instance clock)
            changed (update instance :system merge envelope)
            stage (get-in instance [:system :gate :kind])]
        (cond
          (and (= stage :release) (contains? envelope :release))
          (gate changed :release (:release envelope) clock level)
          (and (not= :releasing (:phase instance)) (contains? envelope :attack))
          (gate changed :attack (:attack envelope) clock level)
          :else changed))
      (invalid! "Unknown system operation" {:op (:op command)}))))

(defn validate-state [instance]
  (let [system (:system instance)]
    (when system
      (when-not (and (map? system) (unit? (:opacity system 1.0))
                     (unit? (:restore-opacity system 1.0))
                     (instance? Boolean (:paused? system false))
                     (every? #(time/finite-number? (get system % 0)) [:clock-offset-ms :clock-offset-beats]))
        (invalid! "Invalid instance system controls"))
      (validate-options (select-keys system [:opacity :gain :attack :release :steps]))
      (doseq [k [:last-clock :paused-clock] :when (contains? system k)]
        (let [clock (get system k)]
          (when-not (and (map? clock) (time/finite-number? (:time-ms clock))
                         (or (not (contains? clock :beat)) (time/finite-number? (:beat clock))))
            (invalid! "Invalid private clock" {:field k}))))
      (when (or (and (contains? system :last-delta-ms)
                     (not (and (time/finite-number? (:last-delta-ms system)) (<= 0 (:last-delta-ms system)))))
                (and (contains? system :last-frame-number)
                     (not (and (integer? (:last-frame-number system)) (<= 0 (:last-frame-number system))))))
        (invalid! "Invalid paused-frame bookkeeping"))
      (when (and (:paused? system) (not (:paused-clock system)))
        (invalid! "Paused instance needs a frozen clock"))
      (when-let [{:keys [kind timer from]} (:gate system)]
        (when-not (and (#{:attack :release} kind) (unit? from)
                       (#{:ms :beats} (get-in timer [:duration :unit]))
                       (time/finite-number? (:started-at timer))
                       (time/finite-number? (get-in timer [:duration :value]))
                       (<= 0 (get-in timer [:duration :value])))
          (invalid! "Invalid system envelope gate")))))
  instance)
