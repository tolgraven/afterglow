(require '[afterglow.render.frame :as frame]
         '[afterglow.render.fields :as fields]
         '[clojure.data.json :as json]
         '[clojure.string :as str]
         '[tolglow.perf.venue-rig :as venue])
(import '[com.sun.management ThreadMXBean]
        '[java.lang.management ManagementFactory]
        '[java.util Arrays])

(def root (first *command-line-args*))

(load-string (str/replace (slurp (str root "/reference/afterglow/render/coverage.clj"))
                          "(ns afterglow.render.coverage" "(ns afterglow.render.coverage-reference"))
(load-string (-> (slurp (str root "/reference/afterglow/render/frame.clj"))
                 (str/replace "(ns afterglow.render.frame" "(ns afterglow.render.frame-reference")
                 (str/replace "[afterglow.render.coverage :as coverage]" "[afterglow.render.coverage-reference :as coverage]")))

(defn patch-place [offset]
  {:universe (inc (quot offset 512)) :address (inc (mod offset 512))})

(def pixels 20000)
(def movers 64)
(def fixtures
  (into (mapv (fn [i]
                (merge (patch-place (* 4 i))
                       {:id i :position (venue/pixel-position i)
                        :channels {:red 1 :green 2 :blue 3 :white 4}}))
              (range pixels))
        (map (fn [i]
               (merge (patch-place (+ (* 4 pixels) (* 12 i)))
                      (venue/mover-pose i movers)
                      {:id (+ pixels i)
                       :channels {:red 1 :green 2 :blue 3 :white 4 :dimmer 5
                                  :pan [6 7] :tilt [8 9] :focus 10 :zoom 11}}))
             (range movers))))

(def target-ids (mapv :id fixtures))
(def heads (subvec target-ids pixels))
(def patch-a ((requiring-resolve 'afterglow.render.frame-reference/compile-patch) fixtures))
(def patch-b (frame/compile-patch fixtures))
(def evaluate-a (requiring-resolve 'afterglow.render.frame-reference/resolve-contributions))
(def evaluate-b frame/resolve-contributions)

(defn uniform [type components values]
  (fields/->UniformField type components (double-array values)))

(defn batch [targets outputs]
  {:kind :batch :batch {:target-ids targets :outputs outputs}})

(def field-weights
  (mapv (fn [i]
          (into {} (keep (fn [{[x _ z] :position id :id}]
                           (let [dx (- x (- (* 4 i) 6))
                                 dz (- z (- (* 2 i) 3))
                                 w (* 0.8 (max 0.0 (- 1.0 (/ (Math/hypot dx dz) 8.0))))]
                             (when (pos? w) [id w])))) fixtures))
        (range 4)))

(def weighted
  (mapv (fn [i weights]
          (assoc (batch target-ids {:color (uniform :vec3 3 [0.35 0.2 0.6])})
                 :native-layer {:id i :member 0 :opacity 1.0 :target-weights weights}))
        (range 4) field-weights))

(def washes
  (mapv (fn [i]
          (batch target-ids {:color (uniform :vec3 3 [0.2 (/ i 20.0) 0.25])
                             :white (uniform :number 1 [(/ i 30.0)])}))
        (range 8)))

(defn overlays [mode tick]
  (mapv (fn [i]
          (let [width 5000
                start (if (= mode :disjoint) (* i width) (if (zero? i) 18 16))
                targets (subvec target-ids start (+ start width))
                values (double-array (map #(double (* 0.50 (+ 1.0 (Math/sin (+ (/ % 2000.0) (* tick 0.008)))))) targets))]
            (batch targets {:red {:type :number :components 1 :values values}
                            :green (uniform :number 1 [(/ (inc i) 8.0)])
                            :blue (uniform :number 1 [0.25])})))
        (range 4)))

(defn input [mode tick]
  (into (into [(batch heads {:aim (uniform :vec3 3 [(* 2.0 (Math/sin (* tick 0.15))) 2.0 4.0])
                             :dimmer (uniform :number 1 [0.8])})]
              (concat weighted washes))
        (when (not= mode :canonical) (overlays mode tick))))

(def ^ThreadMXBean bean (ManagementFactory/getThreadMXBean))

(defn measure [evaluate patch blocks options]
  (let [id (.threadId (Thread/currentThread))
        bytes (.getThreadAllocatedBytes bean id)
        cpu (.getCurrentThreadCpuTime bean)
        wall (System/nanoTime)
        result (evaluate patch blocks options)
        elapsed (- (System/nanoTime) wall)]
    [result {:wall-ms (/ elapsed 1000000.0)
             :cpu-ms (/ (- (.getCurrentThreadCpuTime bean) cpu) 1000000.0)
             :bytes (- (.getThreadAllocatedBytes bean id) bytes)}]))

(defn equal-compact? [a b]
  (and (= (:target-order a) (:target-order b))
       (= (set (keys (:fields a))) (set (keys (:fields b))))
       (every? (fn [[attribute {:keys [values valid type components]}]]
                 (let [other (get-in b [:fields attribute])]
                   (and (= [type components] ((juxt :type :components) other))
                        (Arrays/equals ^doubles values ^doubles (:values other))
                        (Arrays/equals ^booleans valid ^booleans (:valid other)))))
               (:fields a))))

(defn equal-frame? [a b]
  (and (= (keys (:universes a)) (keys (:universes b)))
       (every? (fn [[u data]] (Arrays/equals ^bytes data ^bytes (get-in b [:universes u])))
               (:universes a))
       (equal-compact? (:compact a) (:compact b))))

(defn run [mode warmup samples]
  (println "Resolving complete frames" mode)
  (flush)
  (loop [tick 0 previous nil times []]
    (if (= tick (+ warmup samples))
      {:mode mode :warmup warmup :samples times :pixels pixels :movers movers}
      (let [blocks (input mode tick)
            opts {:master 0.65 :include-values? false :compact-values? true :previous-compact previous}
            functions {:a [evaluate-a patch-a] :b [evaluate-b patch-b]}
            evaluate (fn [variant] (apply measure (into (functions variant) [blocks opts])))
            measurements (into {} (map (fn [v] [v (evaluate v)]))
                               (if (even? tick) [:a :b] [:b :a]))
            [a a-time] (:a measurements)
            [b b-time] (:b measurements)]
        (when-not (equal-frame? a b)
          (throw (ex-info "Packed frame differed from exact current master" {:tick tick :mode mode})))
        (recur (inc tick) (:compact a)
               (cond-> times (>= tick warmup)
                 (conj {:tick tick :universes (count (:universes a)) :a a-time :b b-time})))))))

(let [[_ warmup samples] *command-line-args*]
  (when (and warmup samples)
    (spit (str root "/frame-pair.json")
          (json/write-str (mapv #(run % (parse-long warmup) (parse-long samples))
                                [:overlap :disjoint :canonical])))))
