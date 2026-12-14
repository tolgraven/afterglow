(ns afterglow.render.motor-timing
  "Fit a moving head's pan/tilt motor timing to camera recordings. Pure.

  Each observation is one commanded move of one axis, from-deg to to-deg,
  with the spot's image trajectory [host-ms x y] around the host's send time.
  The camera films the head or its beam spot, so image position is some
  monotonic but unknown function of the axis angle (a beam on a flat wall
  moves with tan of the angle, a lens on its yoke with sin). That function is
  recovered from the observations' own rest positions: every move starts and
  ends at a commanded angle, so each axis gets an image position at several
  known angles, joined by a monotone cubic. A move's start and arrival are
  when it passes 5 % and 95 % of its angular travel, read through that
  function. Several move sizes per axis then fit one latency, top speed and
  acceleration with a rest-to-rest trapezoid, the motion model the Room
  preview draws.")

(def edge
  "Fraction of a move's angular travel that marks its start and arrival."
  0.05)

(def max-rms-ms
  "A fit worse than this is refused: the camera saw something else move, or
  the head's motion is not a trapezoid (a stepper skipping, a slow servo)."
  60.0)

(defn- finite? [x] (and (number? x) (Double/isFinite (double x))))

(defn- mean [xs] (/ (reduce + 0.0 xs) (count xs)))

(defn- sorted-samples [samples]
  (vec (sort-by first (filter #(and (sequential? %) (= 3 (count %)) (every? finite? %)) samples))))

(defn- point [samples] (mapv #(mean (map % samples)) [second #(nth % 2)]))

(defn rest-points
  "{:p0 :p1 :noise} of one move: the spot's image position before the send and
  over the last half second of the recording, and its jitter before the send
  in pixels. Or {:problem ...}."
  [samples sent-at-ms]
  (let [samples (sorted-samples samples)
        before (filterv #(<= (first %) sent-at-ms) samples)
        n (count samples)]
    (cond
      (< (count before) 3) {:problem "Start recording before the step is sent"}
      (< n 12) {:problem "Too few camera frames for this step"}
      :else
      (let [end (first (peek samples))
            recent (filterv #(>= (first %) (- end 500.0)) samples)
            tail (if (< (count recent) 3) (subvec samples (- n 3)) recent)
            p0 (point before) p1 (point tail)
            noise (Math/sqrt (mean (map (fn [[_ x y]] (let [dx (- x (p0 0)) dy (- y (p0 1))] (+ (* dx dx) (* dy dy)))) before)))
            drift (reduce max 0.0 (map (fn [[_ x y]] (Math/hypot (- x (p1 0)) (- y (p1 1)))) tail))]
        ;; The tail's own mean is the move's end, so the tail must be still.
        (if (> drift (max 2.0 (* 4 noise)))
          {:problem "The head had not settled when recording stopped"}
          {:p0 p0 :p1 p1 :tail tail :samples samples :noise noise})))))

;; Image position as a function of angle

(defn- pchip
  "Monotone cubic (Fritsch-Carlson) through sorted knots [[x y] ...]."
  [knots]
  (let [xs (mapv first knots) ys (mapv second knots) n (count knots)
        h (mapv - (rest xs) xs)
        d (mapv (fn [k] (/ (- (ys (inc k)) (ys k)) (h k))) (range (dec n)))
        ;; One-sided three-point slope at an end, kept monotone.
        end (fn [h0 h1 d0 d1]
              (let [m (/ (- (* (+ (* 2 h0) h1) d0) (* h0 d1)) (+ h0 h1))]
                (cond (not= (Math/signum (double m)) (Math/signum (double d0))) 0.0
                      (and (not= (Math/signum (double d0)) (Math/signum (double d1))) (> (Math/abs m) (Math/abs (* 3 d0)))) (* 3 d0)
                      :else m)))
        m (vec (for [k (range n)]
                 (cond (= n 2) (d 0)
                       (zero? k) (end (h 0) (h 1) (d 0) (d 1))
                       (= k (dec n)) (end (h (- n 2)) (h (- n 3)) (d (- n 2)) (d (- n 3)))
                       (<= (* (d (dec k)) (d k)) 0) 0.0
                       :else (let [w1 (+ (* 2 (h k)) (h (dec k))) w2 (+ (h k) (* 2 (h (dec k))))]
                               (/ (+ w1 w2) (+ (/ w1 (d (dec k))) (/ w2 (d k))))))))]
    (fn [x]
      (let [k (max 0 (min (- n 2) (dec (count (take-while #(<= % x) xs)))))
            t (/ (- x (xs k)) (h k)) t2 (* t t) t3 (* t2 t)]
        (+ (* (+ (* 2 t3) (* -3 t2) 1) (ys k))
           (* (+ t3 (* -2 t2) t) (h k) (m k))
           (* (+ (* -2 t3) (* 3 t2)) (ys (inc k)))
           (* (- t3 t2) (h k) (m (inc k))))))))

(defn- round-deg [x] (/ (Math/round (* 1000.0 (double x))) 1000.0))

(defn view
  "How one axis looks to the camera, from its observations' rest points:
  {:position (fn [deg] image-coordinate) :project (fn [[x y]] coordinate)}
  or {:problem ...}. The coordinate runs along the line from the spot at the
  smallest commanded angle to the spot at the largest."
  [observations]
  (let [rests (mapcat (fn [{:keys [from-deg to-deg p0 p1]}] [[(round-deg from-deg) p0] [(round-deg to-deg) p1]]) observations)
        by-deg (into (sorted-map) (map (fn [[deg ps]] [deg (point (map #(into [0] %) (map second ps)))])) (group-by first rests))
        lo (val (first by-deg)) hi (val (last by-deg))
        u (mapv - hi lo) span (Math/hypot (u 0) (u 1))]
    (if (or (< (count by-deg) 2) (< span 4.0))
      {:problem "The spot barely moves across this axis's range"}
      (let [u (mapv #(/ % span) u)
            project (fn [p] (+ (* (- (p 0) (lo 0)) (u 0)) (* (- (p 1) (lo 1)) (u 1))))
            knots (mapv (fn [[deg p]] [deg (project p)]) by-deg)
            steps (map - (map second (rest knots)) (map second knots))
            ;; The same commanded angle should land on the same spot.
            spread (reduce max 0.0 (for [[deg ps] (group-by first rests) [_ p] ps]
                                     (let [q (by-deg deg)] (Math/hypot (- (p 0) (q 0)) (- (p 1) (q 1))))))]
        (cond
          (not (every? #(> % (max 2.0 (* 0.01 span))) steps))
          {:problem "The camera's view of this axis folds back (the spot stalls or reverses across the range); film from further back or square on to the sweep"}
          (> spread (* 0.05 span))
          {:problem "The spot rests in different places for the same angle; keep the camera still"}
          :else {:position (pchip knots) :project project})))))

(defn crossings
  "{:start-ms :arrival-ms :travel-px} of one move, times relative to its send:
  when the spot passed the image positions of 5 % and 95 % of the angular
  travel. Or {:problem ...}."
  [{:keys [from-deg to-deg sent-at-ms]} {:keys [p0 p1 noise tail samples]} {:keys [position project]}]
  (let [c0 (project p0) c1 (project p1) travel (- c1 c0)
        g0 (position from-deg) g1 (position to-deg)
        level (fn [f] (/ (- (position (+ from-deg (* f (- to-deg from-deg)))) g0) (- g1 g0)))
        lo (level edge) hi (level (- 1 edge))
        fraction (fn [[_ x y]] (/ (- (project [x y]) c0) travel))
        ;; A crossing is only read between frames close in time: across a
        ;; tracking dropout it would be invented.
        frame-ms (let [gaps (sort (map - (rest (map first samples)) (map first samples)))]
                   (nth gaps (quot (count gaps) 2)))
        max-gap (max 50.0 (* 3 frame-ms))
        ;; Upward crossings of a level after the send, interpolated; :gap
        ;; where the frames around one are too far apart.
        upward (fn [level]
                 (keep (fn [[[ta :as a] [tb :as b]]]
                         (let [fa (fraction a) fb (fraction b)]
                           (when (and (> tb sent-at-ms) (< fa level) (>= fb level))
                             (if (> (- tb ta) max-gap) :gap (+ ta (* (- tb ta) (/ (- level fa) (- fb fa))))))))
                       (partition 2 1 samples)))]
    (cond
      (< (Math/abs travel) (max 4.0 (* 20 noise))) {:problem "The spot did not move clearly more than its jitter"}
      (not-every? #(< (Math/abs (- (fraction %) 1.0)) (* 2 edge)) tail)
      {:problem "The head had not settled when recording stopped"}
      ;; Arrival is the first crossing of the 95 % level; the start is the last
      ;; crossing of the 5 % level before it, so a jitter spike before the
      ;; move is ignored.
      :else (let [arrival (first (upward hi))
                  start (when (number? arrival) (last (take-while #(or (= :gap %) (< % arrival)) (upward lo))))]
              (if (or (= :gap arrival) (= :gap start))
                {:problem "Tracking dropped out during the move; keep the spot in view and the room dark"}
                (if (and start arrival (< start arrival))
                {:start-ms (- start sent-at-ms) :arrival-ms (- arrival sent-at-ms) :travel-px (Math/abs travel)}
                {:problem "Could not find the start and end of the move"}))))))

;; Motion model and fit

(defn time-to
  "Seconds a rest-to-rest move of d degrees takes to cover s degrees at top
  speed v (deg/s) and acceleration a (deg/s^2)."
  [d s v a]
  (let [d (double d) s (double s) v (double v) a (double a)]
    (if (>= d (/ (* v v) a))
      (let [ramp (/ (* v v) (* 2 a)) total (+ (/ d v) (/ v a))]
        (cond (<= s ramp) (Math/sqrt (/ (* 2 s) a))
              (<= s (- d ramp)) (+ (/ v a) (/ (- s ramp) v))
              :else (- total (Math/sqrt (/ (* 2 (- d s)) a)))))
      (let [total (* 2 (Math/sqrt (/ d a)))]
        (if (<= s (/ d 2)) (Math/sqrt (/ (* 2 s) a)) (- total (Math/sqrt (/ (* 2 (- d s)) a))))))))

(defn- predicted [d v a]
  [(* 1000 (time-to d (* edge d) v a)) (* 1000 (time-to d (* (- 1 edge) d) v a))])

(defn- solve [observations v a]
  ;; With v and a fixed, the best latency is the mean residual.
  (let [pairs (for [{:keys [degrees start-ms arrival-ms]} observations
                    :let [[ps pa] (predicted degrees v a)]
                    pair [[start-ms ps] [arrival-ms pa]]] pair)
        latency (max 0.0 (mean (map (fn [[m p]] (- m p)) pairs)))
        sse (reduce + (map (fn [[m p]] (let [e (- m (+ latency p))] (* e e))) pairs))]
    {:rate v :accel a :latency-ms latency :rms-ms (Math/sqrt (/ sse (count pairs)))}))

(defn- log-grid [lo hi n] (mapv #(* lo (Math/pow (/ hi lo) (/ % (dec n)))) (range n)))

(defn fit-axis
  "Fit latency, top speed and acceleration to one axis's timed moves
  ({:degrees :start-ms :arrival-ms}). Deterministic grid search: the best
  few coarse cells are each refined, since speed, acceleration and latency
  trade off and the single best coarse cell can sit in the wrong valley.
  :rate-measured? is false when no move was long enough to reach top speed;
  :rate is then the peak speed the longest move reached, a lower bound.
  :accel-measured? is false when no crossing fell in an acceleration ramp:
  acceleration and latency are then not separately known."
  [timed]
  (let [all (fn [vs as] (for [v vs a as] (solve timed v a)))
        best (fn [vs as] (apply min-key :rms-ms (all vs as)))
        refine (fn [{:keys [rate accel]} k]
                 (best (log-grid (/ rate k) (* rate k) 25) (log-grid (/ accel k) (* accel k) 25)))
        candidates (take 8 (sort-by :rms-ms (all (log-grid 5 2000 70) (log-grid 20 50000 70))))
        fit (apply min-key :rms-ms (map #(-> % (refine 1.15) (refine 1.02) (refine 1.003)) candidates))
        longest (apply max (map :degrees timed))
        measured? (>= longest (* 1.2 (/ (* (:rate fit) (:rate fit)) (:accel fit))))
        ;; When every crossing falls in the cruise, only latency + v/2a is
        ;; observed: halving or doubling the acceleration then fits about as
        ;; well, and neither it nor the latency is known on its own.
        at-accel (fn [a] (let [{v :rate} (best (log-grid (/ (:rate fit) 1.5) (* (:rate fit) 1.5) 41) [a])]
                           (best (log-grid (/ v 1.03) (* v 1.03) 41) [a])))
        rivals (map #(:rms-ms (at-accel (* % (:accel fit)))) [0.5 2.0])
        accel-measured? (every? #(> (- % (:rms-ms fit)) (max 1.0 (* 0.25 (:rms-ms fit)))) rivals)]
    (cond-> (assoc fit :steps (count timed) :rate-measured? measured? :accel-measured? accel-measured?)
      (not measured?) (assoc :rate (min (:rate fit) (Math/sqrt (* (:accel fit) longest)))))))

(defn fit
  "Fit every axis. observations are [{:id :axis :from-deg :to-deg :sent-at-ms
  :samples} ...], one per measured move. Returns {:axes {axis fit}
  :latency-ms}, with :skipped-axes for an axis measured at only one move size,
  or {:problems [{:id|:axis :problem}]}."
  [observations]
  ;; :latency-ms is left out when no axis's acceleration was measured.
  (let [read (for [{:keys [id samples sent-at-ms] :as o} observations]
               (merge (select-keys o [:id :axis :from-deg :to-deg :sent-at-ms])
                      {:degrees (Math/abs (- (double (:to-deg o)) (double (:from-deg o))))}
                      (rest-points samples sent-at-ms)))
        unread (filterv :problem read)
        by-axis (group-by :axis (remove :problem read))
        sized (fn [obs] (<= 2 (count (distinct (map #(round-deg (:degrees %)) obs)))))
        skipped (vec (for [[axis obs] (sort-by key by-axis) :when (not (sized obs))] axis))
        timed (into {} (for [[axis obs] by-axis :when (sized obs)]
                         [axis (let [v (view obs)]
                                 (if (:problem v)
                                   [{:axis axis :problem (:problem v)}]
                                   (mapv #(merge % (crossings % % v)) obs)))]))
        problems (into unread (comp (mapcat val) (filter :problem) (map #(select-keys % [:id :axis :problem]))) timed)]
    (cond
      (seq unread) {:problems (mapv #(select-keys % [:id :problem]) unread)}
      (seq problems) {:problems (vec (distinct (map #(if (:id %) (dissoc % :axis) %) problems)))}
      (empty? timed) {:problems [{:problem (if (seq skipped) "Measure at least two step sizes" "No measured steps")}]}
      :else
      (let [fits (into {} (map (fn [[axis obs]] [axis (fit-axis obs)])) timed)
            bad (vec (for [[axis f] (sort-by key fits) :when (> (:rms-ms f) max-rms-ms)]
                       {:axis axis :problem (format "Timing scatter %.0f ms is too large to trust" (:rms-ms f))}))]
        (if (seq bad)
          {:problems bad}
          (cond-> {:axes fits}
            ;; Latency is only known where acceleration was.
            (some :accel-measured? (vals fits)) (assoc :latency-ms (mean (keep #(when (:accel-measured? %) (:latency-ms %)) (vals fits))))
            (seq skipped) (assoc :skipped-axes skipped)))))))
