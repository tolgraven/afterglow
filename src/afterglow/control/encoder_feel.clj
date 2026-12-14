(ns afterglow.control.encoder-feel
  "How a relative Push encoder turns a parameter, after Ableton Live's Push
  scripts (Push2/parameter_mapping_sensitivities.py): continuous values
  sweep their range in coarse-steps steps, Shift is fine-factor times finer
  but never finer than a DMX code of the patch, and stepped values (short
  integer ranges, or numbers a host marks) take stepped-steps encoder steps
  per value, each encoder keeping its part-turn under :encoder-remainders.
  Shared by the Push 2 and Push 3 profiles."
  (:require [afterglow.control.resolution :as resolution]))

(def coarse-steps
  "Encoder steps across a continuous parameter's whole range when its
  binding declares no :step (a schema :step is not used for turning). A Push encoder sends about 210 steps a turn, so a full
  sweep is about half a turn; Live's 7-bit Push mapping is near this
  (about 128 steps, unmeasured)."
  100)

(def fine-factor
  "Shift makes a continuous edit this many times finer, as Live's Push
  script (FINE_GRAINED_CONTINUOUS_MAPPING_SENSITIVITY 0.01), but never finer
  than one DMX code of the patch: finer changes nothing on the rig."
  100)

(def stepped-steps
  "Encoder steps per value of a stepped parameter, as Live's Push script
  (QUANTIZED_MAPPING_SENSITIVITY 1/15). Each encoder keeps its remainder."
  15)

(def stepped-values
  "An integer parameter with at most this many values steps like an option
  list; a wider one turns as a continuous one."
  32)

(def stepped-range-steps
  "Encoder steps a long stepped list shares, about two and a third turns: a
  list of up to stepped-values values (and a few more, rounding up) keeps
  stepped-steps per value, a longer one (130 free beat ratios) takes fewer
  per value, never fewer than one, so its ends stay a few turns apart, not
  nine."
  (* stepped-steps stepped-values))

(defn steps-per-value
  "Encoder steps per value of a stepped list of `places` values (nil when
  the host cannot count them): stepped-range-steps shared between them,
  rounded up, at most stepped-steps."
  [places]
  (if (and (integer? places) (pos? places))
    (min stepped-steps (long (Math/ceil (/ stepped-range-steps (double places)))))
    stepped-steps))

(defn value-steps
  "steps-per-value for the parameter a stepped turn moves, from the host's
  optional :value-count (model instance param schema -> how many places the
  turn moves through, or nil)."
  [options model instance param schema]
  (steps-per-value (when-let [count-fn (:value-count options)] (count-fn model instance param schema))))

(defn stepped?
  "True for a short integer range, or a schema the host's :stepped? option
  marks (a musical number its :parameter-editor moves one place per whole
  value)."
  [options schema]
  (let [[low high] (:bounds schema)]
    (or (and (= :integer (:type schema)) (number? low) (number? high)
             (< (- (double high) (double low)) stepped-values))
        (boolean (when-let [host (:stepped? options)] (host schema))))))

(defn fine-increment
  "Shift's increment for a continuous value whose normal increment is
  coarse: fine-factor times finer, never finer than a DMX code of a patch
  of bits over [low high], never coarser than coarse."
  [coarse bits [low high]]
  (min coarse (max (/ coarse fine-factor) (or (resolution/fine-step bits [low high]) 0.0))))

(defn accumulate
  "[state whole] for delta encoder steps on a stepped target: whole values
  to move now, the rest kept per encoder while it stays on that target.
  per-value is the encoder steps a value takes (default stepped-steps)."
  ([state control-id target delta] (accumulate state control-id target delta stepped-steps))
  ([state control-id target delta per-value]
   (let [{previous :target steps :steps per :per} (get-in state [:encoder-remainders control-id])
         carried (if (= previous target) (or steps 0) 0)
         ;; A list that changed length (a cue's ratio mode switched) keeps the
         ;; part-turn as the same share of a place, not as raw steps.
         carried (if (and per (not= per per-value)) (quot (* carried per-value) per) carried)
         ;; Whole encoder steps, so 15 single steps make exactly one value.
         total (+ carried (long delta))
         whole (quot total per-value)]
     [(assoc-in state [:encoder-remainders control-id] {:target target :steps (rem total per-value) :per per-value}) whole])))

(defn settle
  "result of a stepped turn on control-id, its part-turn dropped when it
  pushes past the bound the value now rests on, so turning back always takes
  a value's whole steps. value is the parameter's value after the turn; the
  value is compared, not value + whole: a host's places need not be one
  unit apart."
  [result control-id value [low high]]
  (let [steps (get-in result [:state :encoder-remainders control-id :steps] 0)]
    (cond-> result
      (and (:state result) (number? value)
           (or (and (number? high) (>= value high) (pos? steps)) (and (number? low) (<= value low) (neg? steps))))
      (assoc-in [:state :encoder-remainders control-id :steps] 0))))

(defn forget
  "state with control-id's part-turn dropped (a new touch, a release)."
  [state control-id]
  (cond-> state (contains? (:encoder-remainders state) control-id) (update :encoder-remainders dissoc control-id)))
