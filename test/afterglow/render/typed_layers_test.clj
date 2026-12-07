(ns afterglow.render.typed-layers-test
  "The typed colour layer path against the general native layer path
  (tolgraven/tolglow#908): the same bytes, values and faults on every frame."
  (:require [afterglow.render.fields :as fields]
            [afterglow.render.frame :as frame]
            [afterglow.render.typed-layers :as typed]
            [clojure.test :refer [deftest is testing]]
            [thi.ng.color.core :as color])
  (:import [java.util Arrays Random]))

(def ^:private pixel-count 18)

(def fixtures
  "RGB pixels, an RGBW par with a dimmer, then two white-only heads that a
  colour filter must skip."
  (let [pixels (mapv (fn [i] {:id (keyword (str "p" i)) :universe 1 :address (inc (* 3 i))
                              :channels {:red 1 :green 2 :blue 3}}) (range pixel-count))]
    (conj pixels
          {:id :par :universe 2 :address 1 :channels {:red 1 :green 2 :blue 3 :white 4 :dimmer 5}}
          {:id :w0 :universe 2 :address 10 :channels {:white 1}}
          {:id :w1 :universe 2 :address 11 :channels {:white 1}})))

(def patch (frame/compile-patch fixtures))

(def colour-ids (conj (mapv #(keyword (str "p" %)) (range pixel-count)) :par))

(defn- color-batch [ids values & {:as options}]
  {:kind :batch :source {:effect-id (:source options :lower)}
   :batch (merge {:target-ids ids
                  :outputs {:color {:type :vec3 :components 3 :values (double-array values)}}}
                 (dissoc options :source))})

(defn- previous [& [default]] (cond-> {:op :previous :attribute :color} default (assoc :default default)))

(def ^:private incoming {:op :incoming :attribute :color})

(def ^:private field {:op :field :attribute :color})

(defn- step [value] {:attribute :color :value value})

(def programs
  "Colour-only transform programs, including chains, literal operands,
  defaults and a read without a default that faults when nothing is beneath."
  [[(step {:op :multiply :args [(previous [0.0 0.0 0.0]) incoming]})]
   [(step {:op :rotate-hue :args [(previous [0.0 0.0 0.0]) 1/6]})]
   [(step {:op :rotate-hue :args [(previous [0.0 0.0 0.0]) -0.3]})]
   [(step {:op :rotate-hue :args [field 2.5]})]
   [(step {:op :color-grade :args [(previous [0.0 0.0 0.0]) incoming]})]
   [(step {:op :color-guard :args [(previous [0.0 0.0 0.0]) incoming]})]
   [(step {:op :color-grade :args [field [0.3 0.5 0.1]]})]
   [(step {:op :color-guard :args [(previous [0.0 0.0 0.0]) incoming]})
    (step {:op :rotate-hue :args [field 0.25]})]
   [(step {:op :multiply :args [incoming 0.5]})
    (step {:op :color-grade :args [(previous [0.0 0.0 0.0]) field]})]
   [(step {:op :multiply :args [(previous) incoming]})]
   [(step {:op :multiply :args [(color/rgba 0.5 1.0 0.25) (previous [0 0 0])]})]
   ;; A literal subexpression folds through the general evaluator.
   [(step {:op :color-guard :args [(previous [0.0 0.0 0.0]) {:op :multiply :args [[0.6 0.4 0.2] 0.5]}]})]
   [(step {:op :multiply :args [{:op :multiply :args [(previous [1.0 1.0 1.0]) 0.5]} incoming]})]])

(defn- uniform-values [^Random rng n high?]
  (vec (repeatedly (* 3 n) #(let [x (.nextDouble rng)]
                              (cond (< x 0.08) 0.0
                                    (and high? (< x 0.25)) (* 3.0 x)
                                    :else x)))))

(defn- shuffled [^Random rng xs]
  (let [l (java.util.ArrayList. ^java.util.Collection xs)]
    (java.util.Collections/shuffle l rng)
    (vec l)))

(defn- pick [^Random rng xs] (nth xs (.nextInt rng (count xs))))

(defn- scenario
  "One seeded frame: lower writes, an optional direct compound, the colour
  modifier and an optional later write, with random opacities, weights,
  explicit targets, HDR gain, blackout heads and master."
  [seed]
  (let [rng (Random. seed)
        hdr? (< (.nextDouble rng) 0.4)
        n (count colour-ids)
        lower [(color-batch colour-ids (uniform-values rng n hdr?)
                            :blend :replace :opacity (pick rng [1 1 1.0 0.7]))]
        lower (cond-> lower
                (< (.nextDouble rng) 0.4)
                (conj (let [ids (vec (take 8 (shuffled rng colour-ids)))]
                        (color-batch ids (mapv #(* 0.3 %) (uniform-values rng 8 false))
                                     :blend (pick rng [:add :max :replace]) :opacity (pick rng [0.5 1 0.25]) :source :sprinkle)))
                (< (.nextDouble rng) 0.3)
                (conj {:kind :assignments :source {:effect-id :explicit}
                       :assignments [{:target-id :p2 :attribute :color :value [1/2 1/4 0] :opacity 3/4}
                                     {:target-id :p3 :attribute :color :value [0.1 0.9 0.2] :blend :max}
                                     {:target-id :par :attribute :dimmer :value 0.8}]})
                (< (.nextDouble rng) 0.3)
                (conj (assoc (color-batch (vec (take 5 (shuffled rng colour-ids))) (uniform-values rng 5 false) :source :compound)
                             :native-layer {:id :compound :member 0})))
        program (pick rng programs)
        transform-only? (< (.nextDouble rng) 0.15)
        member-ids (if (< (.nextDouble rng) 0.5) colour-ids (vec (take 12 (shuffled rng colour-ids))))
        descriptor (cond-> {:id :modifier :member 0 :transforms program
                            :member-opacity (pick rng [1 1 1.0 0.6 0 1/3])
                            :opacity (pick rng [1 1 0.8 1.0])}
                     transform-only? (assoc :target-ids (into member-ids [:w0 :w1]))
                     (and (not transform-only?) (< (.nextDouble rng) 0.3)) (assoc :target-ids (into member-ids [:w0]))
                     (< (.nextDouble rng) 0.3)
                     (assoc :target-weights (into {} (map (fn [id] [id (pick rng [0 0.5 1 1.0 0.25])])) colour-ids)))
        modifier (if transform-only?
                   {:kind :assignments :assignments [] :source {:effect-id :modifier :instance-id :m}
                    :native-layer descriptor}
                   (cond-> (assoc (color-batch member-ids (uniform-values rng (count member-ids) false)
                                               :source :modifier :opacity (pick rng [1 1 0.5 0]))
                                  :native-layer descriptor :source {:effect-id :modifier :instance-id :m})
                     (and hdr? (< (.nextDouble rng) 0.3)) (assoc :emission-gain 1.5)))
        later (when (< (.nextDouble rng) 0.3)
                [(color-batch [:p0 :p1] [0.2 0.3 0.4 0.9 0.8 0.7] :source :later)])
        options (cond-> {:master (pick rng [1.0 1.0 0.5])}
                  hdr? (assoc :hdr {})
                  (< (.nextDouble rng) 0.3) (assoc :blackout-ids #{:p4 :par :elsewhere}))]
    {:contributions (-> lower (conj modifier) (into later)) :options options}))

(defn- uniform-batch [ids triple source & {:as options}]
  {:kind :batch :source {:effect-id source}
   :batch (merge {:target-ids ids :outputs {:color (fields/->UniformField :vec3 3 (double-array triple))}} options)})

(defn- extended-modifier
  "A modifier with a random program, opacities, weights and member blend,
  sometimes a uniform (stride 0) batch or a transform-only member."
  [^Random rng id hdr? member-ids]
  (let [transform-only? (< (.nextDouble rng) 0.2)
        descriptor (cond-> {:id id :member 0 :transforms (pick rng programs)
                            :member-opacity (pick rng [1 1.0 0.6 0.3 1/3])
                            :opacity (pick rng [1 1.0 0.8 0.4])}
                     transform-only? (assoc :target-ids (into member-ids [:w0]))
                     (< (.nextDouble rng) 0.4)
                     (assoc :target-weights (into {} (map (fn [i] [i (pick rng [0 0.5 1 1.0 0.25 0.9])])) colour-ids)))]
    (if transform-only?
      {:kind :assignments :assignments [] :source {:effect-id id} :native-layer descriptor}
      (cond-> (assoc (if (< (.nextDouble rng) 0.2)
                       (uniform-batch member-ids [(.nextDouble rng) (.nextDouble rng) (.nextDouble rng)] id
                                      :blend (pick rng [:replace :add :max]) :opacity (pick rng [1 0.5 0.7]))
                       (color-batch member-ids (mapv #(* 0.5 %) (uniform-values rng (count member-ids) false))
                                    :source id :blend (pick rng [:replace :add :max]) :opacity (pick rng [1 0.5 0.7 0])))
                     :native-layer descriptor :source {:effect-id id})
        (and hdr? (< (.nextDouble rng) 0.4)) (assoc :emission-gain (pick rng [1.5 0.5 2.0]))))))

(defn- extended-scenario
  "The review probe's shapes (tolgraven/afterglow#175): member :add and :max
  blends, two stacked typed groups with an optional write between them,
  uniform batches, a wash over part of the rig, weighted translucent direct
  compounds of batches and assignments, lower :add writes with Ratio values
  and opacity, and a non-colour group that forces the general path."
  [seed]
  (let [rng (Random. (long seed))
        hdr? (< (.nextDouble rng) 0.4)
        wash-ids (if (< (.nextDouble rng) 0.3) (vec (take 10 (shuffled rng colour-ids))) colour-ids)
        lower [(if (< (.nextDouble rng) 0.2)
                 (uniform-batch wash-ids [0.3 0.6 0.1] :wash :opacity (pick rng [1 0.7]))
                 (color-batch wash-ids (uniform-values rng (count wash-ids) hdr?) :source :wash :opacity (pick rng [1 0.7 1.0])))]
        lower (cond-> lower
                (< (.nextDouble rng) 0.5)
                (conj (let [ids (vec (take 9 (shuffled rng colour-ids)))]
                        (color-batch ids (mapv #(* 0.3 %) (uniform-values rng 9 false)) :source :sprinkle
                                     :blend (pick rng [:add :max :replace]) :opacity (pick rng [0.5 1 0.25]))))
                (< (.nextDouble rng) 0.4)
                (conj {:kind :assignments :source {:effect-id :explicit}
                       :assignments [{:target-id :p2 :attribute :color :value [1/10 1/3 0] :opacity 1/3 :blend :add}
                                     {:target-id :p5 :attribute :color :value [0.1 0.2 0.3] :blend :add}
                                     {:target-id :p6 :attribute :color :value [0.7 0.2 0.3] :blend :max :opacity 0.4}
                                     {:target-id :par :attribute :dimmer :value 0.8}]})
                (< (.nextDouble rng) 0.1)
                (conj {:kind :assignments :source {:effect-id :dim}
                       :assignments [{:target-id :par :attribute :dimmer :value 0.5}]
                       :native-layer {:id :dim :member 0
                                      :transforms [{:attribute :dimmer
                                                    :value {:op :multiply :args [{:op :previous :attribute :dimmer :default 1.0} 0.5]}}]}})
                (< (.nextDouble rng) 0.3)
                (conj (let [ids (vec (take 5 (shuffled rng colour-ids)))
                            descriptor (cond-> {:id :compound :member 0}
                                         (< (.nextDouble rng) 0.6)
                                         (assoc :opacity (pick rng [1 0.7 1.0 0.3])
                                                :target-weights (into {} (map (fn [i] [i (pick rng [0 0.5 1 1.0])])) colour-ids)))]
                        (if (< (.nextDouble rng) 0.4)
                          {:kind :assignments :source {:effect-id :compound} :native-layer descriptor
                           :assignments (mapv (fn [i] {:target-id i :attribute :color :value [(.nextDouble rng) 0.25 0.5]}) ids)}
                          (assoc (color-batch ids (uniform-values rng 5 false) :source :compound) :native-layer descriptor)))))
        ids-a (if (< (.nextDouble rng) 0.5) colour-ids (vec (take 12 (shuffled rng colour-ids))))
        ids-b (if (< (.nextDouble rng) 0.5) colour-ids (vec (take 11 (shuffled rng colour-ids))))
        a (extended-modifier rng :mod-a hdr? ids-a)
        stack? (< (.nextDouble rng) 0.6)
        b (when stack? (extended-modifier rng :mod-b hdr? ids-b))
        between (when (and stack? (< (.nextDouble rng) 0.4))
                  [(color-batch (vec (take 4 (shuffled rng colour-ids))) (uniform-values rng 4 false) :source :between
                                :blend (pick rng [:add :max :replace]) :opacity (pick rng [0.5 1]))])
        later (when (< (.nextDouble rng) 0.3) [(color-batch [:p0 :p1] [0.2 0.3 0.4 0.9 0.8 0.7] :source :later)])
        options (cond-> {:master (pick rng [1.0 1.0 0.5])}
                  hdr? (assoc :hdr {})
                  (< (.nextDouble rng) 0.3) (assoc :blackout-ids #{:p4 :par :elsewhere}))]
    {:contributions (cond-> (conj lower a) between (into between) b (conj b) true (into later))
     :options options}))

(defn- frame-outcome [result]
  {:universes (into (sorted-map) (map (fn [[u ^bytes b]] [u (vec b)])) (:universes result))
   :target-order (:target-order result)
   :values (:values result)
   :compact (when-let [compact (:compact result)] (frame/project-compact compact))})

(defn- outcome [contributions options]
  (try
    (frame-outcome (frame/resolve-contributions patch contributions options))
    (catch clojure.lang.ExceptionInfo e
      {:error (ex-message e) :data (ex-data e)})))

(defn- typed? [contributions options]
  (try
    (let [[patch _ blocks] (#'frame/prepare-contributions patch contributions options)]
      (boolean (::typed/typed (meta (#'frame/compose-layers patch blocks true)))))
    (catch Exception _ false)))

(deftest typed-colour-layers-match-the-general-path-on-every-frame
  (let [engaged (volatile! 0) faults (volatile! 0) frames 600]
    (doseq [seed (range frames)
            :let [{:keys [contributions options]} (scenario seed)]
            dense? [true false]
            :let [options (assoc options :include-values? (not dense?) :compact-values? dense?)
                  typed-result (outcome contributions options)
                  general (outcome contributions (assoc options :typed-layers? false))]]
      (when (and dense? (typed? contributions options)) (vswap! engaged inc))
      (when (:error general) (vswap! faults inc))
      (is (= general typed-result) (str "seed " seed (when dense? " dense"))))
    (testing "the scenarios exercise the typed path and its fallbacks"
      (is (< (* 0.4 frames) @engaged frames) (str @engaged " typed frames"))
      (is (pos? @faults) "some frames fault, and fault identically"))))

(deftest typed-colour-layers-match-the-general-path-for-the-review-shapes
  (let [engaged (volatile! 0) stacked (volatile! 0) frames 600]
    (doseq [seed (range frames)
            :let [{:keys [contributions options]} (extended-scenario seed)]
            dense? [true false]
            :let [options (assoc options :include-values? (not dense?) :compact-values? dense?)]]
      (when (and dense? (typed? contributions options))
        (vswap! engaged inc)
        (when (some #(= :mod-b (get-in % [:native-layer :id])) contributions) (vswap! stacked inc)))
      (is (= (outcome contributions (assoc options :typed-layers? false)) (outcome contributions options))
          (str "seed " seed (when dense? " dense"))))
    (is (< (* 0.25 frames) @engaged) (str @engaged " typed frames"))
    (is (pos? @stacked) "Two typed groups compose in one frame")))

;; Heavy colour in Tolglow's showcase: a macro at opacity 0.9 whose members
;; are plain :max colour batches with no transforms.
(defn- members-scenario
  "A group of two to four members over a lower wash: colour batches with
  random blends, opacities and overlapping targets, empty or colour programs,
  member opacities, a shared or separate source, group opacity and weights,
  HDR gain, and an optional later write."
  [seed]
  (let [rng (Random. (long seed))
        hdr? (< (.nextDouble rng) 0.3)
        wash-ids (if (< (.nextDouble rng) 0.3) (vec (take 12 (shuffled rng colour-ids))) colour-ids)
        lower [(color-batch wash-ids (uniform-values rng (count wash-ids) hdr?) :source :wash
                            :opacity (pick rng [1 1.0 0.7]))]
        lower (cond-> lower
                (< (.nextDouble rng) 0.3)
                (conj (color-batch [:p1 :p2 :p3] (mapv #(* 0.4 %) (uniform-values rng 3 false)) :source :sprinkle
                                   :blend (pick rng [:add :max]) :opacity (pick rng [0.5 1]))))
        weights (when (< (.nextDouble rng) 0.3)
                  (into {} (map (fn [i] [i (pick rng [0 0.5 1 1.0 0.25])])) colour-ids))
        group {:id :heavy :opacity (pick rng [0.9 1 1.0 0.5 0])}
        group (cond-> group weights (assoc :target-weights weights))
        shared? (< (.nextDouble rng) 0.4)
        members (vec (for [k (range (+ 2 (.nextInt rng 3)))]
                       (let [ids (if (< (.nextDouble rng) 0.3) colour-ids (vec (take (+ 4 (.nextInt rng 12)) (shuffled rng colour-ids))))
                             source (if shared? :heavy (keyword (str "slot-" k)))
                             transforms (if (< (.nextDouble rng) 0.6) [] (pick rng programs))]
                         (cond-> (assoc (color-batch ids (mapv #(* 0.6 %) (uniform-values rng (count ids) false)) :source source
                                                     :blend (pick rng [:max :max :add :replace])
                                                     :opacity (pick rng [1 1.0 0.8 0.35 0]))
                                        :native-layer (assoc group :member k :transforms transforms
                                                             :member-opacity (pick rng [1 1 1.0 0.6 0])))
                           (and hdr? (< (.nextDouble rng) 0.3)) (assoc :emission-gain (pick rng [1.5 0.5]))))))
        later (when (< (.nextDouble rng) 0.3) [(color-batch [:p0 :p1] [0.2 0.3 0.4 0.9 0.8 0.7] :source :later)])
        options (cond-> {:master (pick rng [1.0 1.0 0.5])}
                  hdr? (assoc :hdr {}))]
    {:contributions (-> lower (into (shuffled rng members)) (into later)) :options options}))

(deftest typed-colour-layers-match-the-general-path-for-several-members
  (let [engaged (volatile! 0) frames 600]
    (doseq [seed (range frames)
            :let [{:keys [contributions options]} (members-scenario seed)]
            dense? [true false]
            :let [options (assoc options :include-values? (not dense?) :compact-values? dense?)]]
      (when (and dense? (typed? contributions options)) (vswap! engaged inc))
      (is (= (outcome contributions (assoc options :typed-layers? false)) (outcome contributions options))
          (str "seed " seed (when dense? " dense"))))
    (is (< (* 0.5 frames) @engaged) (str @engaged " typed frames"))))

(deftest a-macro-of-plain-colour-members-stays-typed
  (let [member (fn [k ids values source]
                 (assoc (color-batch ids values :source source :blend :max :opacity 0.8)
                        :native-layer {:id :heavy :member k :opacity 0.9}))
        blocks [(color-batch colour-ids (vec (take (* 3 (count colour-ids)) (cycle [0.2 0.1 0.05]))) :source :wash)
                (member 0 [:p0 :p1 :p2] [0.9 0.0 0.1 0.0 0.0 0.0 0.3 0.3 0.3] :sparks)
                (member 1 [:p1 :p2 :p3] [0.1 0.8 0.0 0.5 0.5 0.0 0.0 0.0 1.0] :bloom)
                (member 2 [:p2] [0.0 0.0 0.6] :flakes)]
        result (frame/resolve-contributions patch blocks {:include-values? true})]
    (is (= {::typed/typed true} (select-keys (meta result) [::typed/typed ::typed/fallback])))
    (is (= (outcome blocks {:typed-layers? false}) (frame-outcome result)))
    (testing "each head keeps the source of the last member that wrote it"
      (let [[patch _ blocks] (#'frame/prepare-contributions patch blocks {})
            composed (#'frame/compose-layers patch blocks true)]
        (is (= {{:effect-id :wash} colour-ids {:effect-id :sparks} [:p0]
                {:effect-id :bloom} [:p1 :p3] {:effect-id :flakes} [:p2]}
               (into {} (map (juxt :source #(get-in % [:compiled :target-ids]))) composed)))))))

(defn- transform-only-member [program target-ids]
  {:kind :assignments :assignments [] :source {:effect-id :m}
   :native-layer {:id :m :member 0 :target-ids target-ids :transforms [(step program)]}})

(defn- transform-only [program hdr?]
  {:contributions [(transform-only-member program [:p0 :p1])]
   :options (cond-> {} hdr? (assoc :hdr {}))})

(deftest nested-literal-products-stay-exact
  (testing "a default times two literals is exact on the general path, so the typed path defers to it"
    (doseq [[program hdr?] [[{:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 2]} 5/12]} true]
                            [{:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 3]} 1/10]} true]
                            [{:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 3]} 1/10]} false]
                            [{:op :multiply :args [{:op :multiply :args [(previous [5 5 5]) {:op :incoming :attribute :color :default [1 1 1]}]} 1/3]} true]]
            dense? [true false]
            :let [{:keys [contributions options]} (transform-only program hdr?)
                  options (assoc options :include-values? (not dense?) :compact-values? dense?)]]
      (is (= (outcome contributions (assoc options :typed-layers? false)) (outcome contributions options))
          (pr-str program))))
  (testing "the 2.0 * 5/12 repro sends 212, not 213"
    (let [{:keys [contributions options]} (transform-only {:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 2]} 5/12]} true)]
      (is (= [-44 -44 -44] (take 3 (get-in (outcome contributions options) [:universes 1]))))))
  (testing "every k * m/n under one, with HDR"
    (doseq [k (range 2 9) n (range 2 30) m (range 1 n)
            :let [r (/ m n)] :when (and (ratio? r) (<= (* k r) 1))
            :let [{:keys [contributions options]}
                  (transform-only {:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) k]} r]} true)
                  general (outcome contributions (assoc options :typed-layers? false))
                  typed-result (outcome contributions options)]
            :when (not= general typed-result)]
      (is (= general typed-result) (str k " * " r)))))

(deftest frames-report-how-their-layers-composed
  (let [wash (color-batch colour-ids (repeat (* 3 (count colour-ids)) 0.5))
        modifier (fn [program] (assoc (color-batch colour-ids (repeat (* 3 (count colour-ids)) 0.25) :source :modifier)
                                      :native-layer {:id :m :member 0 :transforms [(step program)]}))
        render (fn [program & [options]]
                 (meta (frame/resolve-contributions patch [wash (modifier program)]
                                                    (merge {:include-values? false :compact-values? true} options))))]
    (is (= {::typed/typed true} (render {:op :multiply :args [(previous [0.0 0.0 0.0]) incoming]})))
    (is (= {::typed/fallback :program} (render {:op :add :args [(previous [0.0 0.0 0.0]) incoming]}))
        "A group outside the typed subset names why the frame took the general path")
    (is (nil? (render {:op :multiply :args [(previous [0.0 0.0 0.0]) incoming]} {:typed-layers? false})))
    (is (nil? (meta (frame/resolve-contributions patch [wash] {}))) "No native layer, nothing to report")))

(defn- color-write [id rgb blend]
  {:target-id id :attribute :color :value rgb :blend blend})

(defn- rich-color-member [blend]
  {:kind :assignments
   :source {:effect-id :modifier :instance-id :m}
   :native-layer {:id :rich-modifier :member 0
                  :target-ids [:p0 :p1 :par :w0]
                  :transforms [(step {:op :multiply :args [field incoming]})]}
   :assignments [(color-write :par [0.25 0.125 0.375] blend)
                 (color-write :p1 [0.5 0.25 0.125] blend)
                 (color-write :p0 [0.25 0.5 0.375] blend)]})

(deftest rich-colour-writes-compose-without-changing-values-or-dmx
  (let [wash (uniform-batch [:p0 :p1 :par] [0.5 0.25 0.125] :wash)
        white {:kind :assignments :source {:effect-id :white}
               :assignments [{:target-id :w0 :attribute :white :value 0.5}
                             {:target-id :par :attribute :dimmer :value 0.75}]}
        later (color-batch [:p1] [0.75 0.25 0.5] :source :later)]
    (doseq [[blend expected] [[:replace [0.0625 0.25 0.140625]]
                              [:max [0.125 0.25 0.140625]]
                              [:add [0.1875 0.375 0.1875]]]
            member-opacity [1.0 0.6]
            hdr? [false true]
            :let [modifier (cond-> (assoc-in (rich-color-member blend) [:native-layer :member-opacity] member-opacity)
                             hdr? (-> (assoc :emission-gain 1.5)
                                      (assoc-in [:native-layer :opacity] 0.75)
                                      (assoc-in [:native-layer :target-weights]
                                                {:p0 0.5 :p1 0.0 :par 1.0 :w0 1.0})))
                  contributions [wash white modifier later]]
            rich? [true false]
            :let [options (cond-> {:include-values? rich? :compact-values? true}
                            hdr? (assoc :hdr {:fixture-ids [:p0]}))]]
      (testing (pr-str blend member-opacity options)
        (let [result (frame/resolve-contributions patch contributions options)
              actual (frame-outcome result)]
          (is (= {::typed/typed true} (meta result)))
          (is (= (outcome contributions (assoc options :typed-layers? false)) actual))
          (is (= (mapv :id fixtures) (:target-order actual)))
          (is (= 128 (bit-and 255 (nth (get-in actual [:universes 2]) 9))))
          (when rich?
            (is (= [0.75 0.25 0.5] (get-in actual [:values :p1 :color])))
            (when (and (not hdr?) (= 1.0 member-opacity))
              (is (= expected (get-in actual [:values :p0 :color]))))))))))

(deftest unsupported-rich-colour-writes-use-the-general-layer-compositor
  (let [modifier (rich-color-member :replace)
        [par p1 p0] (:assignments modifier)
        with-rows #(assoc modifier :assignments %)]
    (doseq [[label blocks]
            [["repeated target" [(with-rows [par p1 p0 (assoc p0 :value [0.5 0.5 0.5])])]]
             ["mixed blends" [(with-rows [par (assoc p1 :blend :max) p0])]]
             ["row opacity" [(with-rows [par p1 (assoc p0 :opacity 0.5)])]]
             ["additional row data" [(with-rows [par p1 (assoc p0 :cue :modifier)])]]
             ["exact components" [(with-rows [par p1 (assoc p0 :value [1/3 0.25 0.5])])]]
             ["colour record" [(with-rows [par p1 (assoc p0 :value (color/rgba [0.25 0.5 0.375]))])]]
             ["non-colour field" [(with-rows [par p1 p0 {:target-id :par :attribute :dimmer :value 0.5 :blend :replace}])]]
             ["two populated assignment blocks" [(with-rows [par p1]) (with-rows [p0])]]
             ["batch and assignments in one member"
              [(with-rows [par p1]) (merge (select-keys modifier [:source :native-layer])
                                          (dissoc (color-batch [:p0] (:value p0)) :source))]]]]
      (testing label
        (is (= {::typed/fallback :member-writes} (meta (frame/resolve-contributions patch blocks))))
        (is (= (outcome blocks {:typed-layers? false}) (outcome blocks {})))))
    (testing "exact layer opacities stay in the general compositor"
      (doseq [opacity-key [:opacity :member-opacity]
              :let [blocks [(assoc-in modifier [:native-layer opacity-key] 1/3)]]]
        (is (= :exact-opacity (::typed/fallback (meta (frame/resolve-contributions patch blocks)))))
        (is (= (outcome blocks {:typed-layers? false}) (outcome blocks {})))))))

(deftest rich-colour-member-faults-match-the-general-layer-compositor
  (let [modifier (rich-color-member :replace)
        bad-row #(update-in modifier [:assignments 2] merge %)
        later {:kind :assignments :source {:effect-id :later :instance-id :l}
               :assignments [{:target-id :p0 :attribute :dimmer :value 1.25}]}]
    (is (::typed/typed (meta (frame/resolve-contributions patch [modifier]))))
    (doseq [[label blocks source]
            [["unknown target" [(bad-row {:target-id :missing})] (:source modifier)]
             ["white-only write" [(bad-row {:target-id :w0})] (:source modifier)]
             ["invalid blend" [(bad-row {:blend :multiply})] (:source modifier)]
             ["malformed triple" [(bad-row {:value [0.5 0.5]})] (:source modifier)]
             ["non-finite triple" [(bad-row {:value [0.5 Double/POSITIVE_INFINITY 0.5]})] (:source modifier)]
             ["out of range triple" [(bad-row {:value [0.5 0.5 1.25]})] (:source modifier)]
             ["range exceeded while blending valid inputs"
              [(uniform-batch [:p0] [0.9 0.25 0.125] :wash) (rich-color-member :add)] (:source modifier)]
             ["invalid write after a successful layer composition" [modifier later] (:source later)]]]
      (testing label
        (let [expected (outcome blocks {:typed-layers? false})]
          (is (string? (:error expected)))
          (is (= source (get-in expected [:data :effect-source])))
          (is (= expected (outcome blocks {}))))))))

(deftest colour-layer-members-preserve-exact-hdr-backdrop-faults
  (let [lower (fn [effect-id]
                {:kind :assignments :source {:effect-id effect-id}
                 :assignments [{:target-id :par :attribute :dimmer :value Long/MAX_VALUE :blend :add}]})
        expected {:error "long overflow" :data {:effect-source {:effect-id :second}}}]
    (doseq [[shape member] [[:rich (rich-color-member :replace)]
                            [:transform-only (transform-only-member [0.1 0.0 0.0] [:par])]]
            rich? [true false]
            :let [blocks [(lower :first) (lower :second) member]
                  options {:hdr {} :include-values? rich? :compact-values? true}]]
      (testing (str shape ", rich output " rich?)
        (is (= expected (outcome blocks (assoc options :typed-layers? false))))
        (is (= expected (outcome blocks options)))))))

(deftest rich-colour-member-preserves-validation-before-direct-mask-underflow
  (let [lower (assoc (color-batch [:p0] [2.0 0.0 0.0] :source :weighted-direct)
                     :native-layer {:id :lower :member 0 :opacity Double/MIN_VALUE
                                    :target-weights {:p0 0.5}})
        blocks [lower (rich-color-member :replace)]
        expected {:error "A light color requires three normalized components"
                  :data {:attribute :color :value [2.0 0.0 0.0]
                         :effect-source {:effect-id :weighted-direct}}}]
    (is (= expected (outcome blocks {:typed-layers? false})))
    (is (= expected (outcome blocks {})))))

(deftest rich-colour-member-does-not-evaluate-an-unused-exact-default
  (let [expression {:op :multiply
                    :args [(assoc incoming :default [Long/MIN_VALUE 0 0]) -1]}
        member {:kind :assignments :source {:effect-id :modifier}
                :native-layer {:id :modifier :member 0 :transforms [(step expression)]}
                :assignments [(color-write :p0 [0.0 0.0 0.0] :replace)]}
        actual (outcome [member] {})]
    (is (= [0.0 0.0 0.0] (get-in actual [:values :p0 :color])))
    (is (= actual (outcome [member] {:typed-layers? false})))))

(deftest colour-layer-members-preserve-exact-opacity-and-backdrop-presence
  (let [denominator 1000000000000000000000000N
        near-one (/ (dec denominator) denominator)
        half-red [0.5 0.0 0.0]
        transform-member (transform-only-member (previous half-red) [:p0])
        rich-member (assoc transform-member :assignments [(color-write :p0 half-red :replace)])
        wash (uniform-batch [:p0] [1.0 0.0 0.0] :wash)
        faint-red [0.1 0.0 0.0]
        lower-row {:kind :assignments :source {:effect-id :lower}
                   :assignments [(assoc (color-write :p0 faint-red :replace) :opacity near-one)]}
        lower-batch (uniform-batch [:p0] faint-red :lower :opacity near-one)
        tiny-batch (uniform-batch [:p0] [1.0 0.0 0.0] :lower :opacity 1E-400M)]
    (doseq [[shape member] [[:rich rich-member] [:transform-only transform-member]]
            :let [fading-member (update member :native-layer assoc
                                        :member-opacity near-one :transforms [(step faint-red)])]
            [label blocks red-byte fallback]
            [["near-one lower assignment" [wash lower-row member] 25 :values]
             ["near-one lower batch" [wash lower-batch member] 25 :values]
             ["near-one member opacity" [wash fading-member] 25 :exact-opacity]
             ["positive lower opacity establishes backdrop presence" [tiny-batch member] 0 :values]]
            rich? [true false]
            :let [options {:include-values? rich? :compact-values? true}]]
      (testing (str shape ", " label ", rich output " rich?)
        (let [result (frame/resolve-contributions patch blocks options)
              actual (frame-outcome result)]
          (when (= :rich shape)
            (is (= fallback (::typed/fallback (meta result)))))
          (is (= red-byte (bit-and 255 (first (get-in actual [:universes 1])))))
          (is (= (outcome blocks (assoc options :typed-layers? false)) actual)))))))

(deftest compact-transform-only-colour-layers-stay-typed-with-ordinary-values
  (let [program {:op :multiply :args [(previous [0.0 0.0 0.0]) 0.5]}
        member (assoc-in (transform-only-member program [:p0 :par]) [:native-layer :member-opacity] 0.5)
        wash (uniform-batch [:p0] [0.5 0.0 0.0] :wash :opacity 0.5)]
    (doseq [[hdr? level] [[false 1] [true 2.0]]
            :let [dimmer {:kind :assignments :source {:effect-id :dimmer}
                          :assignments [{:target-id :par :attribute :dimmer :value level :blend :add}]}
                  blocks [wash dimmer member]
                  options (cond-> {:include-values? false :compact-values? true}
                            hdr? (assoc :hdr {}))]]
      (testing (str "HDR " hdr?)
        (let [result (frame/resolve-contributions patch blocks options)
              actual (frame-outcome result)]
          (is (::typed/typed (meta result)))
          (is (= [0.1875 0.0 0.0] (get-in actual [:compact 0 :emitted-color])))
          (is (= (outcome blocks (assoc options :typed-layers? false)) actual)))))))

(deftest typed-colour-layers-carry-one-owned-batch-at-the-layer-position
  (let [wash (color-batch colour-ids (repeat (* 3 (count colour-ids)) 0.5))
        modifier (assoc (color-batch colour-ids (repeat (* 3 (count colour-ids)) 0.25) :source :modifier)
                        :native-layer {:id :m :member 0
                                       :transforms [(step {:op :multiply :args [(previous [0.0 0.0 0.0]) incoming]})]})
        later (color-batch [:p0] [1.0 0.0 0.0] :source :later)
        [p _ blocks] (#'frame/prepare-contributions patch [wash modifier later] {})
        composed (#'frame/compose-layers p blocks true)
        _ (is (::typed/typed (meta composed)))
        [_ out _] composed
        values ^doubles (get-in out [:compiled :columns 0 :values])]
    (is (= [:lower :modifier :later] (mapv #(get-in % [:source :effect-id] (:source %)) composed)))
    (is (= 0.125 (aget values 0) (aget values 5)))
    (is (not (identical? values (get-in modifier [:batch :outputs :color :values]))) "The output array is the call's own")
    (testing "a second call returns a fresh array and leaves inputs untouched"
      (let [again (get-in (nth (#'frame/compose-layers p blocks true) 1) [:compiled :columns 0 :values])]
        (is (not (identical? values again)))
        (is (Arrays/equals ^doubles values ^doubles again))
        (is (every? #(== 0.25 %) (get-in modifier [:batch :outputs :color :values])))))))

(deftest unsupported-programs-and-groups-take-the-general-path
  (let [fold identity]
    (is (nil? (typed/program [{:attribute :aim :value (previous)}] fold)) "Only colour")
    (is (nil? (typed/program [(step {:op :add :args [(previous) incoming]})] fold)) "Only the colour operators")
    (is (nil? (typed/program [(step {:op :previous :attribute :dimmer})] fold)) "Only colour reads")
    (is (nil? (typed/program [(step {:op :multiply :args [(previous [1/3 0 0]) [3 1 1]]})] fold))
        "A default meeting a literal would multiply exactly")
    (is (nil? (typed/program [(step {:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 2]} 5/12]})] fold))
        "A literal product carries its exact value into the next multiply")
    (is (some? (typed/program [(step {:op :multiply :args [{:op :multiply :args [(previous [1 1 1]) 2]} 0.25]})] fold)))
    (is (some? (typed/program [(step {:op :rotate-hue :args [(previous [0.0 0.0 0.0]) 1/6]})] fold)))))
