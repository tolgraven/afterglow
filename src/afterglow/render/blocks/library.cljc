(ns afterglow.render.blocks.library
  "Portable prefab definitions shared by material compilation and control resolution."
  (:require [afterglow.render.blocks.glsl :as glsl]
            [afterglow.render.fog-law :as fog-law]))

(defn expression [x] (if (map? x) x {:op :const :value x}))

(defn operation [kind & args] {:op kind :args (mapv expression args)})

(defn- input [k] {:op :input :key k})

(defn- coord [axis] {:op :coordinate :axis axis})

(def ^:private tau (* 2.0 #?(:clj Math/PI :cljs js/Math.PI)))

(defn- wave [phase] (operation :add 0.5 (operation :multiply 0.5 (operation :sin (operation :multiply tau phase)))))

(defn- through-water []
  ;; Two crossing wave trains travel in different directions through the field.
  (let [space #(operation :multiply (coord %) (input :frequency))
        t (operation :multiply (input :phase) (input :rate))
        a (wave (operation :add (space :x) (operation :multiply 0.31 (space :z)) t))
        b (wave (operation :subtract (operation :add (space :y) (operation :multiply 0.73 (space :z)))
                              (operation :multiply 0.61 t)))]
    {:name "Through water" :mode :multiply
     :inputs {:frequency 0.7 :rate 0.25 :depth 0.45 :phase {:op :beat}}
     :expression (operation :mix 1.0 (operation :multiply a b) (operation :clamp (input :depth) 0.0 1.0))}))

(defn fog-optical-depth-expression
  "Dimensionless optical depth along a uniform segment of a light ray."
  [extinction density distance]
  (fog-law/optical-depth #(operation :max 0.0 %) #(operation :multiply %1 %2 %3)
                         extinction density distance))

(defn fog-transmission-expression
  "Fraction of unscattered light after travelling distance metres in uniform fog."
  [extinction density distance]
  (operation :exp (operation :subtract (fog-optical-depth-expression extinction density distance))))

(def built-in
  "Data-only prefab library. Each input default may be replaced by an expression.
  Phase is continuous in beats by default. A gel supplies linear RGB transmission."
  {:optics/through-water (through-water)
   :optics/fog-transmission {:name "Fog transmission" :mode :multiply
                             :inputs {:extinction 1.0 :density 0.0 :distance 1.0}
                             :expression (fog-transmission-expression
                                          (input :extinction) (input :density) (input :distance))}
   :optics/gel {:name "Color gel" :mode :multiply :inputs {:transmission [0.65 0.86 1.0]}
                :expression (operation :clamp (input :transmission) 0.0 1.0)}
   :optics/ribbed-glass {:name "Ribbed glass" :mode :multiply
                         :inputs {:frequency 2.0 :transmission 0.65}
                         :glsl "mix(transmission, 1.0, 0.5 + 0.5 * sin(6.283185307179586 * position.x * frequency))"}
   :lfo/triangle {:name "Triangle" :mode :replace :inputs {:phase {:op :beat}}
                  :glsl "1.0 - abs(2.0 * fract(phase) - 1.0)"}
   :lfo/saw {:name "Saw" :mode :replace :inputs {:phase {:op :beat}} :glsl "fract(phase)"}
   :lfo/pulse {:name "Pulse" :mode :replace :inputs {:phase {:op :beat} :duty 0.5}
               :glsl "1.0 - floor(fract(phase) + (1.0 - clamp(duty, 0.0, 1.0)))"}
   :lfo/sine {:name "Sine" :mode :replace :inputs {:phase {:op :beat} :cycles 1.0 :offset 0.0}
              :expression (wave (operation :add (input :offset) (operation :multiply (input :cycles) (input :phase))))}})

(defn- fail! [path message]
  (throw (ex-info message {:path path :message message})))

(def ^:private axes [:x :y :z])

(defn- coordinate-nodes [mapping]
  (case mapping
    (nil :world) (mapv #(hash-map :op :position :axis %) axes)
    :surface-uv [{:op :surface-uv :axis :u} {:op :surface-uv :axis :v} (expression 0.0)]
    (do
      (when-not (and (vector? mapping) (<= 2 (count mapping) 3))
        (fail! [:coordinates] "Supply :world, :surface-uv, or two or three coordinate expressions"))
      (mapv expression (take 3 (concat mapping [0.0]))))))

(defn- substitute [tree inputs coordinates]
  (letfn [(visit [node depth]
            (when (> depth 64) (fail! [:expression] "Prefab expression exceeds 64 levels"))
            (let [{:keys [op key axis args] :as node} (expression node)]
              (case op
                :input (or (get inputs key) (fail! [:inputs key] "Undeclared prefab input"))
                :coordinate (case axis :x (coordinates 0) :y (coordinates 1) :z (coordinates 2)
                                  (fail! [:coordinates] "Coordinate axis must be x, y or z"))
                (if (contains? node :args)
                  (do (when-not (and (vector? args) (<= (count args) 64))
                        (fail! [:args] "Expected a vector of up to 64 arguments"))
                      (assoc node :args (mapv #(visit % (inc depth)) args)))
                  node))))]
    (visit tree 0)))

(defn signal
  "Substitute a prefab's referenced inputs and coordinates into its numeric expression."
  [template inputs coordinates]
  (let [tree (if (contains? template :glsl) (glsl/expression (:glsl template)) (:expression template))
        bindings (update-vals (merge (:inputs template) inputs) expression)]
    (substitute tree bindings (coordinate-nodes coordinates))))
