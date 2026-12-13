(ns afterglow.spatial.trace-test
  (:require [clojure.test :refer [deftest is]]
            [afterglow.spatial.shape :as shape]
            [afterglow.spatial.shape-reference :as shape-reference]
            [afterglow.spatial.trace :as trace]
            [afterglow.spatial.trace-reference :as reference]))

(defn- rng [^java.util.Random r lo hi] (+ lo (* (.nextDouble r) (- hi lo))))

(defn- point [r] (vec (repeatedly 3 #(rng r -3.0 3.0))))

(defn- primitive-shape [^java.util.Random r]
  (case (.nextInt r 7)
    0 {:shape :sphere :position (point r) :radius (rng r 0.05 2.0)}
    1 (let [lo (point r)] {:shape :box :min lo :max (mapv #(+ % (rng r 0.0 2.0)) lo)})
    2 {:shape :rounded-box :position (point r) :size (vec (repeatedly 3 #(rng r 0.1 3.0))) :rounding (rng r 0.0 0.5)}
    3 {:shape :cylinder :position (point r) :radius (rng r 0.1 1.5) :height (rng r 0.1 3.0)}
    4 {:shape :rounded-box :position (point r) :size [1.0 1.0 1.0] :rounding 0.0}
    ;; Long bounds make clip-box take its general path (exact ratios).
    5 {:shape :sphere :position [0 1 2] :radius 1}
    6 {:shape :box :min [0 0 0] :max [2 1 3]}))

(defn- long-point [^java.util.Random r n] (vec (repeatedly 3 #(- (.nextInt r (inc (* 2 n))) n))))

(defn- long-point-in [^java.util.Random r lo hi] (vec (repeatedly 3 #(+ lo (.nextInt r (inc (- hi lo)))))))

(defn- shape [^java.util.Random r]
  (cond-> (if (< (.nextDouble r) 0.25)
            {:shape (nth [:union :intersection :difference] (.nextInt r 3)) :parts [(primitive-shape r) (primitive-shape r)]}
            (primitive-shape r))
    (< (.nextDouble r) 0.3) (assoc :scale (if (zero? (.nextInt r 3))
                                            (long-point-in r 1 3)
                                            (vec (repeatedly 3 #(rng r 0.5 2.0)))))
    (< (.nextDouble r) 0.3) (assoc :translation (point r))))

(deftest primitive-trace-returns-the-boxed-intervals
  (let [r (java.util.Random. 298) hits (atom 0)]
    (dotimes [_ 600]
      (let [spec (shape r)
            fresh (:intervals (trace/prepare spec)) old (:intervals (reference/prepare spec))]
        (dotimes [_ 8]
          (let [long? (zero? (.nextInt r 4))
                ;; Long segments reach along's primitive path with Long
                ;; coordinates and, against Long bounds, its ratio fallback.
                p (if long? (long-point r 3) (point r))
                d (cond long? (long-point r 4)
                        :else (case (.nextInt r 4) 0 [0.0 (rng r -4.0 4.0) 0.0] 1 [0.0 0.0 0.0] (point r)))
                expected (old p d)]
            (when (seq expected) (swap! hits inc))
            (is (= expected (fresh p d)) (pr-str spec p d))))))
    (is (< 100 @hits) "segments actually cross the shapes")))

(deftest primitive-distances-and-transforms-match-the-boxed-ones
  (let [r (java.util.Random. 912) checked (atom 0)]
    (dotimes [_ 400]
      (let [spec (shape r)
            fresh (shape/prepare spec) old (shape-reference/prepare spec)]
        (dotimes [_ 16]
          (let [p (if (zero? (.nextInt r 4)) (long-point r 3) (point r))]
            (is (= ((:distance old) p) ((:distance fresh) p)) (pr-str spec p))
            (is (= ((:inside? old) p) ((:inside? fresh) p)) (pr-str spec p))
            (when-let [f (:distance-xyz fresh)]
              (swap! checked inc)
              (is (= ((:distance old) (mapv double p))
                     (.invokePrim ^clojure.lang.IFn$DDDD f (double (p 0)) (double (p 1)) (double (p 2))))
                  (pr-str spec p)))))
        (let [new-coords (shape/coordinates spec (:bounds fresh))
              old-coords (shape-reference/coordinates spec (:bounds old))]
          (is (= (some? old-coords) (some? new-coords)))
          (when old-coords
            (dotimes [_ 8]
              (let [p (if (zero? (.nextInt r 3)) (long-point r 3) (point r))]
                (doseq [k [:forward :inverse :inverse-delta]]
                  (is (= ((k old-coords) p) ((k new-coords) p)) (pr-str k spec p)))))))))
    (is (< 500 @checked) "primitive distances were exercised")))

(deftest exact-and-wide-numbers-keep-the-boxed-distance
  (doseq [spec [{:shape :sphere :position [1/2 0 0] :radius 1}
                {:shape :sphere :position [0 0 0] :radius 0.25M}
                {:shape :cylinder :position [1N 0 0] :radius 1 :height 2}
                {:shape :rounded-box :position [0 0 1/3] :size [1 1 1] :rounding 0.1}]]
    (is (nil? (:distance-xyz (shape/prepare spec))) (pr-str spec)))
  (doseq [spec [{:shape :cylinder :position [0 1 2] :radius 1 :height 2}
                {:shape :rounded-box :position [0 1 2] :size [2 2 2] :rounding 0.25}]]
    (let [fresh (shape/prepare spec) old (shape-reference/prepare spec)]
      (is (some? (:distance-xyz fresh)))
      (doseq [p [[0.5 1.0 2.0] [3.0 -1.0 0.25] [0.0 2.0 2.0]]]
        (is (= ((:distance old) p)
               (.invokePrim ^clojure.lang.IFn$DDDD (:distance-xyz fresh) (p 0) (p 1) (p 2)))
            (pr-str spec p)))))
  (let [c (shape/coordinates {:scale [0.0 1.0 1.0]} nil)]
    (is (thrown? ArithmeticException ((:inverse c) [1.0 0.5 0.5])) "a zero scale still throws")))
