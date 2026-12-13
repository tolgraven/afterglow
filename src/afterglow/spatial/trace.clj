(ns afterglow.spatial.trace
  "Trace a segment through the local geometry carried by a moving ball.
  Each interval is expressed as a fraction of the body's linear substep."
  (:require [afterglow.spatial.shape :as shape]))

(defn- clip [span p step lo hi]
  (when span
    (if (zero? step)
      (when (<= lo p hi) span)
      (let [a (/ (- lo p) step) b (/ (- hi p) step)
            start (max (first span) (min a b)) end (min (second span) (max a b))]
        (when (<= start end) [start end])))))

(defn- three? [v]
  (and (vector? v) (== 3 (count v))
       (instance? Double (nth v 0)) (instance? Double (nth v 1)) (instance? Double (nth v 2))))

(defn- clip-box
  "The [start end] fraction of the segment inside bounds, or nil. Called for
  every candidate fixture on every substep, so the common case (3D doubles)
  runs on primitives (same values; a tie between 0.0 and -0.0 may come out
  as 0.0); anything else takes the general path."
  [bounds origin direction]
  (let [lo (:min bounds) hi (:max bounds)]
    (if-not (and (three? origin) (three? direction) (three? lo) (three? hi))
      (reduce (fn [span [p d lo hi]] (or (clip span p d lo hi) (reduced nil)))
              [0.0 1.0] (map vector origin direction lo hi))
      (loop [axis 0 start 0.0 end 1.0]
        (if (== axis 3)
          [start end]
          (let [p (double (nth origin axis)) d (double (nth direction axis))
                l (double (nth lo axis)) h (double (nth hi axis))]
            (if (zero? d)
              (when (and (<= l p) (<= p h)) (recur (inc axis) start end))
              (let [a (/ (- l p) d) b (/ (- h p) d)
                    start (max start (min a b)) end (min end (max a b))]
                (when (<= start end) (recur (inc axis) start end))))))))))

(defn- at [point delta t] (mapv (fn [p d] (+ p (* t d))) point delta))

(defn- integral-or-double? [x] (or (instance? Double x) (instance? Long x)))

(defn- along
  "(fn [t]) giving point + t * delta exactly as at does. With a double t and
  3D long or double coordinates every step is double arithmetic anyway, so it
  runs on primitives; anything else (an exact ratio t) takes at."
  [point delta]
  (if (and (vector? point) (vector? delta) (== 3 (count point) (count delta))
           (integral-or-double? (nth point 0)) (integral-or-double? (nth point 1)) (integral-or-double? (nth point 2))
           (integral-or-double? (nth delta 0)) (integral-or-double? (nth delta 1)) (integral-or-double? (nth delta 2)))
    (let [px (double (nth point 0)) py (double (nth point 1)) pz (double (nth point 2))
          dx (double (nth delta 0)) dy (double (nth delta 1)) dz (double (nth delta 2))]
      (fn [t]
        (if (instance? Double t)
          (let [t (double t)] [(+ px (* t dx)) (+ py (* t dy)) (+ pz (* t dz))])
          (at point delta t))))
    (fn [t] (at point delta t))))

(defn- entering [distance outside inside]
  (loop [lo outside hi inside n 0]
    (if (= n 33) hi
      (let [mid (* 0.5 (+ lo hi))]
        (if (pos? (distance mid))
          (recur mid hi (inc n))
          (recur lo mid (inc n)))))))

(defn- interior [distance start end]
  ;; A convex primitive has a convex distance along a line. Find an interior
  ;; witness for clipped diagonals and thin shapes even when both ends are out.
  (loop [a start b end n 0]
    (let [mid (* 0.5 (+ a b))]
      (cond (<= (distance mid) 0.0) mid
            (= n 50) nil
            :else (let [u (/ (+ a a b) 3.0) v (/ (+ a b b) 3.0)]
                    (if (< (distance u) (distance v))
                      (recur a v (inc n)) (recur u b (inc n))))))))

(defn- line-distance
  "(fn [t]) giving (distance (at point delta t)). With the plan's primitive
  :distance-xyz, 3D long/double coordinates and a double t, no point vector is
  built: the coordinates are the doubles along would build."
  [{:keys [distance distance-xyz]} point delta]
  (if (and distance-xyz (vector? point) (vector? delta) (== 3 (count point) (count delta))
           (integral-or-double? (nth point 0)) (integral-or-double? (nth point 1)) (integral-or-double? (nth point 2))
           (integral-or-double? (nth delta 0)) (integral-or-double? (nth delta 1)) (integral-or-double? (nth delta 2)))
    (let [^clojure.lang.IFn$DDDD f distance-xyz
          px (double (nth point 0)) py (double (nth point 1)) pz (double (nth point 2))
          dx (double (nth delta 0)) dy (double (nth delta 1)) dz (double (nth delta 2))]
      (fn [t]
        (if (instance? Double t)
          (let [t (double t)] (.invokePrim f (+ px (* t dx)) (+ py (* t dy)) (+ pz (* t dz))))
          (distance (at point delta t)))))
    (let [line (along point delta)] #(distance (line %)))))

(defn- convex [spec {:keys [bounds] :as plan} point delta]
  (when-let [[a b] (if bounds (clip-box bounds point delta) [0.0 1.0])]
    (if (or (= :box (:shape spec)) (and (= :rounded-box (:shape spec)) (zero? (:rounding spec 0))))
      [[a b]]
      (let [d (line-distance plan point delta)
            a? (<= (d a) 0.0) b? (<= (d b) 0.0)
            witness (cond a? a b? b :else (interior d a b))]
        (when (some? witness)
          [[(if a? a (entering d a witness)) (if b? b (entering d b witness))]])))))

(defn- join [spans [a b]]
  (if (= a (second (peek spans)))
    (conj (pop spans) [(first (peek spans)) b])
    (conj spans [a b])))

(defn- boolean-trace [traces inside? point delta]
  (let [cuts (into (sorted-set 0.0 1.0) (comp (mapcat #(% point delta)) cat) traces)
        included? (fn [[a b]] (inside? (at point delta (* 0.5 (+ a b)))))
        intervals (filter included? (partition 2 1 cuts))
        ;; Retain an isolated tangent contact as a zero-duration interval.
        touches (for [t cuts :when (and (inside? (at point delta t))
                                        (not-any? (fn [[a b]] (<= a t b)) intervals))]
                  [t t])]
    (reduce join [] (sort-by first (concat intervals touches)))))

(defn prepare
  "Compile geometry once before stepping the body. Call :intervals with the
  initial local point and its displacement relative to the moving body."
  [{:keys [parts translation] :as spec}]
  (let [local (dissoc spec :translation :scale)
        plan (shape/prepare local)
        trace (cond
                (and (= :ball (:shape local)) (:geometry local))
                (let [child (:intervals (prepare (:geometry local)))]
                  (fn [p d] (child (mapv - p (:position local)) d)))
                (#{:union :intersection :difference} (:shape local))
                (partial boolean-trace (mapv (comp :intervals prepare) parts) (:inside? plan))
                :else (partial convex local plan))
        {:keys [inverse inverse-delta]} (shape/coordinates spec (:bounds plan))]
    {:bounds (:bounds (shape/prepare spec))
     :intervals (if inverse (fn [point delta] (trace (inverse point) (inverse-delta delta))) trace)}))
