(ns afterglow.spatial.shape
  "Compile a venue shape in metres to a signed-distance function and a bounding box.
  A negative distance is inside. Boolean combinations use min/max distance fields."
  (:require #?(:clj [clojure.math :as math] :cljs [cljs.math :as math])))

(def ^:private unit-stretch [1.0 1.0 1.0])

(defn- box [lo hi] {:min lo :max hi})

(defn- centered-box [p half] (box (mapv - p half) (mapv + p half)))

(defn- centered-radius [p radius] (centered-box p [radius radius radius]))

(defn- length [x y z] (math/hypot (math/hypot x y) z))

(defn- plain-number?
  "A long or a double: arithmetic with a double point then gives the same
  doubles boxed or primitive (an exact ratio or bigint may not)."
  [x]
  #?(:clj (or (instance? Double x) (instance? Long x)) :cljs (number? x)))

(defn- plain-numbers? [& xs] (every? plain-number? xs))

;; :distance-xyz is the same distance as :distance taking three primitive
;; doubles (clj only), for hot loops that would otherwise build a point vector
;; per probe. Values match :distance for a double point; a zero may differ in
;; sign. Only plain primitives carry one; callers fall back to :distance.
;; The two are one field: code that replaces :distance on a plan must dissoc
;; :distance-xyz (transformed and compound build fresh maps without it).

(defn- sphere [{[cx cy cz :as p] :position r :radius}]
  (cond-> {:witnesses [{:center p :radius r}] :bounds (centered-radius p r)
           :distance (fn [[x y z]] (- (length (- x cx) (- y cy) (- z cz)) r))}
    #?(:clj (plain-numbers? cx cy cz r) :cljs false)
    (assoc :distance-xyz
           #?(:clj (let [cx (double cx) cy (double cy) cz (double cz) r (double r)]
                     (fn ^double [^double x ^double y ^double z]
                       (- (Math/hypot (Math/hypot (- x cx) (- y cy)) (- z cz)) r)))
              :cljs nil))))

(defn- rounded-box [[cx cy cz :as center] [hx hy hz :as half-size] r]
  (let [bx (- hx r) by (- hy r) bz (- hz r)]
    (cond-> {:bounds (centered-box center half-size)
             :distance (fn [[x y z]]
                         (let [qx (- (abs (- x cx)) bx)
                               qy (- (abs (- y cy)) by)
                               qz (- (abs (- z cz)) bz)]
                           (+ (length (max 0.0 qx) (max 0.0 qy) (max 0.0 qz))
                              (min 0.0 (max qx qy qz)) (- r))))}
      #?(:clj (plain-numbers? cx cy cz bx by bz r) :cljs false)
      (assoc :distance-xyz
             #?(:clj (let [cx (double cx) cy (double cy) cz (double cz)
                           bx (double bx) by (double by) bz (double bz) r (double r)]
                       (fn ^double [^double x ^double y ^double z]
                         (let [qx (- (Math/abs (- x cx)) bx)
                               qy (- (Math/abs (- y cy)) by)
                               qz (- (Math/abs (- z cz)) bz)]
                           (+ (Math/hypot (Math/hypot (max 0.0 qx) (max 0.0 qy)) (max 0.0 qz))
                              (min 0.0 (max (max qx qy) qz)) (- r)))))
                :cljs nil)))))

(defn- cylinder [{[cx cy cz :as p] :position r :radius h :height}]
  (let [half (* 0.5 h)]
    (cond-> {:bounds (centered-box p [r half r])
             :distance (fn [[x y z]]
                         (let [radial (- (math/hypot (- x cx) (- z cz)) r)
                               vertical (- (abs (- y cy)) half)]
                           (+ (math/hypot (max radial 0.0) (max vertical 0.0))
                              (min (max radial vertical) 0.0))))}
      #?(:clj (plain-numbers? cx cy cz r half) :cljs false)
      (assoc :distance-xyz
             #?(:clj (let [cx (double cx) cy (double cy) cz (double cz) r (double r) half (double half)]
                       (fn ^double [^double x ^double y ^double z]
                         (let [radial (- (Math/hypot (- x cx) (- z cz)) r)
                               vertical (- (Math/abs (- y cy)) half)]
                           (+ (Math/hypot (max radial 0.0) (max vertical 0.0))
                              (min (max radial vertical) 0.0)))))
                :cljs nil)))))

(defn- half-space [{[x y z] :normal offset :distance}]
  (let [size (length x y z)]
    (fn [[px py pz]] (/ (- (+ (* x px) (* y py) (* z pz)) offset) size))))

(defn- extrema [op readers]
  (let [[read-point & others] readers]
    (fn [point] (reduce (fn [value read-other] (op value (read-other point))) (read-point point) others))))

(defn- merge-bounds [lo hi a b]
  (box (mapv lo (:min a) (:min b)) (mapv hi (:max a) (:max b))))

(defn- compound [op children]
  (let [distances (mapv :distance children)
        boxes (mapv :bounds children)
        contains-point? (mapv :inside? children)]
    (assoc (case op
      :union {:inside? (fn [p] (boolean (some #(% p) contains-point?)))
              :distance (extrema min distances)
              :bounds (when (every? some? boxes) (reduce (partial merge-bounds min max) boxes))}
      :intersection {:inside? (fn [p] (every? #(% p) contains-point?))
                     :distance (extrema max distances)
                     :bounds (when-let [finite (seq (remove nil? boxes))]
                               (reduce (partial merge-bounds max min) finite))}
      :difference {:inside? (fn [p] (and ((first contains-point?) p) (not-any? #(% p) (rest contains-point?))))
                   :distance (extrema max (into [(first distances)] (map #(comp - %)) (rest distances)))
                   :bounds (first boxes)})
           :falloff-stretch (reduce (fn [a child] (mapv max a (:falloff-stretch child unit-stretch))) unit-stretch
                                    (if (= op :difference) (take 1 children) children))
           :witnesses (let [children (if (= op :difference) (take 1 children) children)
                            ws (vec (mapcat :witnesses children))
                            n (count ws)]
                        (if (<= n 64) ws
                          (mapv #(nth ws (quot (* % (dec n)) 63)) (range 64)))))))

(defn center [bounds]
  (when bounds (mapv #(+ (* 0.5 %1) (* 0.5 %2)) (:min bounds) (:max bounds))))

(defn- three-plain? [p]
  (and (vector? p) (== 3 (count p))
       (plain-number? (nth p 0)) (plain-number? (nth p 1)) (plain-number? (nth p 2))))

#?(:clj
   (defn- three-doubles? [v]
     (and (instance? Double (nth v 0)) (instance? Double (nth v 1)) (instance? Double (nth v 2)))))

(defn coordinates
  "Local-to-world transform and its inverse. Scale about the chosen pivot
  before moving the shape. Used by both contact tracing and field sampling.
  The inverses run on primitives for 3D long/double points (the per-probe
  case) with the same arithmetic: offset is always double, so x - t is double
  either way; inverse-delta takes the fast path only when its division is
  double too (long / long would be an exact ratio)."
  [{:keys [scale translation position]} bounds]
  (when (or scale translation)
    (let [s (or scale [1.0 1.0 1.0])
          pivot (or position (center bounds) [0.0 0.0 0.0])
          offset (mapv (fn [p k t] (+ t (* p (- 1.0 k)))) pivot s (or translation [0.0 0.0 0.0]))
          inverse (fn [p] (mapv (fn [x k t] (/ (- x t) k)) p s offset))
          inverse-delta (fn [d] (mapv / d s))]
      (merge
        {:forward (fn [p] (mapv (fn [x k t] (+ (* x k) t)) p s offset))
         :inverse inverse
         :inverse-delta inverse-delta
         :scale s :offset offset :min-scale (reduce min s)}
        ;; A zero scale stays on the boxed path, which throws on the divide.
        #?(:clj (when (and (three-plain? s) (not-any? zero? s))
                  (let [k0 (double (nth s 0)) k1 (double (nth s 1)) k2 (double (nth s 2))
                        t0 (double (nth offset 0)) t1 (double (nth offset 1)) t2 (double (nth offset 2))
                        double-scale? (three-doubles? s)]
                    {:inverse (fn [p]
                                (if (three-plain? p)
                                  [(/ (- (double (nth p 0)) t0) k0) (/ (- (double (nth p 1)) t1) k1)
                                   (/ (- (double (nth p 2)) t2) k2)]
                                  (inverse p)))
                     :inverse-delta (fn [d]
                                      (if (and (three-plain? d) (or double-scale? (three-doubles? d)))
                                        [(/ (double (nth d 0)) k0) (/ (double (nth d 1)) k1)
                                         (/ (double (nth d 2)) k2)]
                                        (inverse-delta d)))}))
           :cljs nil)))))

(defn- sphere-local-distance
  "Use the same inverse transform as contact tracing without constructing a
  temporary world-to-local coordinate vector for every fixture or beam probe."
  [{[cx cy cz] :position radius :radius} {[sx sy sz] :scale [ox oy oz] :offset}]
  (let [cx (double cx) cy (double cy) cz (double cz) r (double radius)
        sx (double sx) sy (double sy) sz (double sz)
        ox (double ox) oy (double oy) oz (double oz)]
    (fn [[x y z]]
      (let [dx (- (/ (- (double x) ox) sx) cx)
            dy (- (/ (- (double y) oy) sy) cy)
            dz (- (/ (- (double z) oz) sz) cz)]
        (- (math/hypot (math/hypot dx dy) dz) r)))))

(defn- transformed [{:keys [distance inside? bounds witnesses] :as plan} transform local-distance]
  (if-not transform plan
    (let [{:keys [forward inverse min-scale scale]} transform
          distance-at (or local-distance (comp distance inverse))
          move-witness (fn [w]
                         (if (map? w)
                           (-> w (update :center forward) (update :radius * min-scale))
                           (forward w)))]
      {:inside? (if local-distance (fn [p] (<= (local-distance p) 0.0)) (comp inside? inverse))
       :distance (fn [p] (* min-scale (distance-at p)))
       ;; Distances scale by the smallest axis. A one-metre level set in
       ;; this distance field can therefore extend farther along a long axis.
       :falloff-stretch (mapv (fn [prior k] (* prior (/ k min-scale)))
                              (:falloff-stretch plan unit-stretch) scale)
       :bounds (when bounds (update-vals bounds forward))
       :witnesses (mapv move-witness witnesses)})))

(defn prepare
  "Compile a validated spatial shape. :translation offsets any shape and its children.
  A ball may carry a :geometry expressed in coordinates relative to its physical centre."
  [{:keys [shape position radius geometry parts size rounding translation planes] :as spec}]
  (let [plan (case shape
               :ball (if geometry (transformed (prepare geometry) (coordinates {:translation position} nil) nil) (sphere spec))
               :sphere (sphere spec)
               :box (let [lo (:min spec) hi (:max spec)]
                      (rounded-box (mapv #(* 0.5 (+ %1 %2)) lo hi) (mapv #(* 0.5 (- %2 %1)) lo hi) 0.0))
               :rounded-box (let [half-size (mapv #(* 0.5 %) size)]
                              (rounded-box position half-size (* (or rounding 0.0) (reduce min half-size))))
               :cylinder (cylinder spec)
               :polyhedron {:distance (extrema max (mapv half-space planes)) :bounds nil}
               (:union :intersection :difference) (compound shape (mapv prepare parts)))
        transform (coordinates spec (:bounds plan))
        sphere-distance (when (and transform (#{:sphere :ball} shape) (nil? geometry))
                          (sphere-local-distance spec transform))]
    (transformed (cond-> plan
                   (nil? (:inside? plan)) (assoc :inside? (fn [p] (<= ((:distance plan) p) 0.0)))
                   (nil? (:witnesses plan)) (assoc :witnesses (if-let [p (center (:bounds plan))] [p] [])))
                 transform sphere-distance)))
