(ns afterglow.spatial.trace-test
  (:require [clojure.test :refer [deftest is]]
            [afterglow.spatial.trace :as trace]
            [afterglow.spatial.trace-reference :as reference]))

(defn- rng [^java.util.Random r lo hi] (+ lo (* (.nextDouble r) (- hi lo))))

(defn- point [r] (vec (repeatedly 3 #(rng r -3.0 3.0))))

(defn- primitive-shape [^java.util.Random r]
  (case (.nextInt r 6)
    0 {:shape :sphere :position (point r) :radius (rng r 0.05 2.0)}
    1 (let [lo (point r)] {:shape :box :min lo :max (mapv #(+ % (rng r 0.0 2.0)) lo)})
    2 {:shape :rounded-box :position (point r) :size (vec (repeatedly 3 #(rng r 0.1 3.0))) :rounding (rng r 0.0 0.5)}
    3 {:shape :cylinder :position (point r) :radius (rng r 0.1 1.5) :height (rng r 0.1 3.0)}
    4 {:shape :rounded-box :position (point r) :size [1.0 1.0 1.0] :rounding 0.0}
    ;; Long coordinates take the general path.
    5 {:shape :sphere :position [0 1 2] :radius 1}))

(defn- shape [^java.util.Random r]
  (cond-> (if (< (.nextDouble r) 0.25)
            {:shape (nth [:union :intersection :difference] (.nextInt r 3)) :parts [(primitive-shape r) (primitive-shape r)]}
            (primitive-shape r))
    (< (.nextDouble r) 0.3) (assoc :scale (vec (repeatedly 3 #(rng r 0.5 2.0))))
    (< (.nextDouble r) 0.3) (assoc :translation (point r))))

(deftest primitive-trace-returns-exactly-the-boxed-intervals
  (let [r (java.util.Random. 298) hits (atom 0)]
    (dotimes [_ 600]
      (let [spec (shape r)
            fresh (:intervals (trace/prepare spec)) old (:intervals (reference/prepare spec))]
        (dotimes [_ 8]
          (let [p (point r)
                d (case (.nextInt r 4) 0 [0.0 (rng r -4.0 4.0) 0.0] 1 [0.0 0.0 0.0] (point r))
                expected (old p d)]
            (when (seq expected) (swap! hits inc))
            (is (= expected (fresh p d)) (pr-str spec p d))))))
    (is (< 100 @hits) "segments actually cross the shapes")))
