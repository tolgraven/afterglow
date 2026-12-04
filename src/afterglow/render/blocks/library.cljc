(ns afterglow.render.blocks.library
  "Portable prefab definitions shared by material compilation and control resolution."
  (:require [afterglow.render.fog-law :as fog-law]))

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
