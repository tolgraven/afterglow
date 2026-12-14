(ns afterglow.render.motor-timing-test
  (:require [afterglow.render.motor-timing :as mt]
            [clojure.test :refer [deftest is testing]]))

(def truth {:pan {:rate 120.0 :accel 500.0} :tilt {:rate 90.0 :accel 400.0} :latency-ms 45.0})

(defn- angle-at
  "Commanded-angle trajectory of a rest-to-rest move under the truth model."
  [axis from to sent-at t]
  (let [{:keys [rate accel]} (truth axis)
        d (Math/abs (double (- to from)))
        total-ms (* 1000 (mt/time-to d d rate accel))
        moving (- t sent-at (:latency-ms truth))
        s (cond (<= moving 0) 0.0
                (>= moving total-ms) d
                :else (loop [lo 0.0 hi d i 0]
                        (let [m (/ (+ lo hi) 2)]
                          (if (= i 50) m
                              (if (< (* 1000 (mt/time-to d m rate accel)) moving) (recur m hi (inc i)) (recur lo m (inc i)))))))]
    (+ from (* (Math/signum (double (- to from))) s))))

(def linear (fn [axis deg] (if (= axis :pan) [(+ 400 (* 3.0 deg)) 300.0] [400.0 (- 300 (* 3.0 deg))])))

(def wall
  "A beam on a flat wall square on to the middle of the sweep, filmed head on."
  (fn [axis deg] (let [x (* 300 (Math/tan (Math/toRadians deg)))]
                   (if (= axis :pan) [(+ 400 x) 300.0] [400.0 (- 300 x)]))))

(defn- observation [geometry axis from to sent-at seed]
  (let [{:keys [rate accel]} (truth axis)
        d (Math/abs (double (- to from)))
        rng (java.util.Random. seed)
        noise #(* 0.3 (.nextGaussian rng))]
    {:id seed :axis axis :from-deg from :to-deg to :sent-at-ms sent-at
     :samples (vec (for [t (range (- sent-at 200) (+ sent-at (:latency-ms truth) (* 1000 (mt/time-to d d rate accel)) 600) (/ 1000.0 60))
                         :let [[x y] (geometry axis (angle-at axis from to sent-at t))]]
                     [t (+ x (noise)) (+ y (noise))]))}))

(defn- sweeps
  "There and back across the middle at each size, as the host's plan does."
  [geometry axis sizes]
  (vec (for [[i [from to]] (map-indexed vector (mapcat (fn [d] [[(- (/ d 2.0)) (/ d 2.0)] [(/ d 2.0) (- (/ d 2.0))]]) sizes))]
         (observation geometry axis from to (* 10000.0 (inc i)) (+ i (if (= axis :pan) 0 100))))))

(defn- close? [want got tolerance] (< (Math/abs (- 1 (/ got want))) tolerance))

(deftest the-model-matches-a-rest-to-rest-trapezoid
  (is (< (Math/abs (- (mt/time-to 90 90 100 400) (+ 0.9 0.25))) 1e-9) "cruise: d/v + v/a")
  (is (< (Math/abs (- (mt/time-to 10 10 100 400) (* 2 (Math/sqrt (/ 10 400.0))))) 1e-9) "triangle")
  (is (< (Math/abs (- (mt/time-to 90 45 100 400) (/ 1.15 2))) 1e-9) "symmetric"))

(deftest fit-recovers-latency-speed-and-acceleration
  (doseq [[label geometry sizes] [["image linear in angle" linear [30 90 180]]
                                  ["beam on a flat wall, image ~ tan(angle)" wall [30 90]]]]
    (testing label
      (let [{:keys [axes latency-ms problems]} (mt/fit (into (sweeps geometry :pan sizes) (sweeps geometry :tilt sizes)))]
        (is (nil? problems) (pr-str problems))
        (is (< (Math/abs (- latency-ms 45)) 6) (str latency-ms))
        (doseq [axis [:pan :tilt] :let [{:keys [rate accel rms-ms rate-measured?]} (axes axis)]]
          (is rate-measured?)
          (is (:accel-measured? (axes axis)))
          (is (close? (get-in truth [axis :rate]) rate 0.05) (str axis " rate " rate))
          (is (close? (get-in truth [axis :accel]) accel 0.15) (str axis " accel " accel))
          (is (< rms-ms 10) (str axis " rms " rms-ms)))))))

(deftest geometry-the-fit-cannot-read-is-refused
  (testing "a lens filmed side on folds back across a half turn"
    (let [lens (fn [axis deg] [(+ 400 (* 200 (Math/sin (Math/toRadians (+ deg 30))))) 300.0])]
      (is (re-find #"folds back" (str (:problems (mt/fit (sweeps lens :pan [30 90 180]))))))))
  (testing "a camera that moved puts the same angle in two places"
    (let [moved (mapv (fn [o] (if (>= (:id o) 1) (update o :samples (partial mapv (fn [[t x y]] [t (+ x 40) y]))) o))
                      (sweeps linear :pan [30 90]))]
      (is (re-find #"keep the camera still" (str (:problems (mt/fit moved)))))))
  (testing "a step whose recording cannot be read is named"
    (let [obs (assoc-in (sweeps linear :pan [30 90]) [1 :samples] [])]
      (is (= [1] (map :id (:problems (mt/fit obs)))))))
  (testing "an axis measured at one size is skipped, the other still fits"
    (let [result (mt/fit (into (sweeps linear :pan [30 90]) (sweeps linear :tilt [30])))]
      (is (= [:tilt] (:skipped-axes result)) (pr-str (:problems result)))
      (is (= #{:pan} (set (keys (:axes result))))))))

(defn- exact [d v a latency]
  {:degrees d :start-ms (+ latency (* 1000 (mt/time-to d (* mt/edge d) v a)))
   :arrival-ms (+ latency (* 1000 (mt/time-to d (* (- 1 mt/edge) d) v a)))})

(deftest the-grid-search-finds-the-exact-solution
  (testing "speed, acceleration and latency that trade off still land on the truth"
    (let [{:keys [rate accel latency-ms rms-ms]} (mt/fit-axis [(exact 90 120 1000 45) (exact 180 120 1000 45)])]
      (is (close? 120 rate 0.01) (str rate))
      (is (close? 1000 accel 0.03) (str accel))
      (is (< (Math/abs (- latency-ms 45)) 2) (str latency-ms))
      (is (< rms-ms 1) (str rms-ms))))
  (testing "crossings all in the cruise cannot tell acceleration from latency"
    (let [fit (mt/fit-axis [(exact 90 120 10000 45) (exact 180 120 10000 45)])]
      (is (false? (:accel-measured? fit)) (pr-str fit))
      (is (close? 120 (:rate fit) 0.01) "the speed still is")))
  (testing "short moves never reach top speed: the rate is the peak they did reach"
    (let [{:keys [rate accel rate-measured?]} (mt/fit-axis [(exact 5 120 500 45) (exact 10 120 500 45)])]
      (is (false? rate-measured?))
      (is (<= rate 120) (str "a lower bound, not " rate))
      (is (close? (Math/sqrt (* accel 10)) rate 1e-9)))))

(defn- clip
  "An observation's samples, keeping only those for which keep? is true of
  the time since the send."
  [o keep?] (update o :samples (partial filterv (fn [[t]] (keep? (- t (:sent-at-ms o)))))))

(deftest recordings-that-miss-part-of-the-move-are-refused
  (let [obs (sweeps linear :pan [30 90])]
    (testing "a recording that stops mid-move"
      (let [stopped (update obs 2 clip #(< % 500))]
        (is (= [{:id 2 :problem "The head had not settled when recording stopped"}] (:problems (mt/fit stopped))))))
    (testing "tracking lost during the move"
      (let [dropped (update obs 2 clip #(or (< % 50) (> % 900)))]
        (is (re-find #"Tracking dropped out" (str (:problems (mt/fit dropped)))))))))
