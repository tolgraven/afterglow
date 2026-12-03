(require '[afterglow.spatial.geometry :as geometry]
         '[afterglow.spatial.shape :as shape]
         '[clojure.edn :as edn])
(import '[com.sun.management ThreadMXBean]
        '[java.lang.management ManagementFactory])

(def ^ThreadMXBean metrics (ManagementFactory/getThreadMXBean))
(def sink (volatile! nil))

(defn primitive-hypot [rig {:keys [position radius] :as volume}]
  (let [{:keys [bounds inside?]} (shape/prepare volume)
        [cx cy cz] position
        cx (double cx) cy (double cy) cz (double cz)
        r (double radius)]
    (into #{} (keep (fn [[id point]]
                     (let [x (nth point 0) y (nth point 1) z (nth point 2)]
                       (when (if (and (double? x) (double? y) (double? z))
                               (let [dx (- (double x) cx) dy (- (double y) cy) dz (- (double z) cz)]
                                 (<= (- (Math/hypot (Math/hypot dx dy) dz) r) 0.0))
                               (inside? point))
                         id))))
          (geometry/candidates rig bounds))))

(defn sample-query [query rig volumes]
  (let [id (.threadId (Thread/currentThread))
        bytes (.getThreadAllocatedBytes metrics id)
        cpu (.getCurrentThreadCpuTime metrics)
        start (System/nanoTime)
        hit-sets (mapv #(query rig %) volumes)
        finish (System/nanoTime)
        cpu-finish (.getCurrentThreadCpuTime metrics)
        bytes-finish (.getThreadAllocatedBytes metrics id)]
    (vreset! sink hit-sets)
    {:wall-ms (/ (- finish start) 1.0e6)
     :cpu-ms (/ (- cpu-finish cpu) 1.0e6)
     :allocated-bytes (- bytes-finish bytes)
     :hits (reduce + (map count hit-sets))}))

(defn percentiles [values]
  (let [ordered (vec (sort values))
        n (count ordered)
        at (fn [fraction] (nth ordered (dec (long (Math/ceil (* n fraction))))))]
    {:p50 (at 0.5) :p95 (at 0.95) :p99 (at 0.99)}))

(defn distribution [rows]
  (into {} (for [metric [:wall-ms :cpu-ms :allocated-bytes]]
             [metric (percentiles (map metric rows))])))

(let [[arm output frozen-origins] *command-line-args*
      {:keys [fixtures volumes]} (edn/read-string (slurp frozen-origins))
      rig (geometry/prepare-rig fixtures)
      warmup 80
      trials 100
      control (mapv (fn [row] (mapv #(assoc % :translation [0.0 0.0 0.125]) row)) volumes)
      queries {:query [geometry/fixtures-in volumes]
               :primitive-hypot-control [primitive-hypot volumes]
               :translated-control [geometry/fixtures-in control]}
      test-index #(mod % (count volumes))
      pass (fn [i]
             (let [j (test-index i)]
               (into {} (for [[k [query case-volumes]] queries]
                          [k (sample-query query rig (nth case-volumes j))]))))]
  (try
    (doseq [vols volumes vol vols]
      (when-not (= (primitive-hypot rig vol) (geometry/fixtures-in rig vol))
        (throw (ex-info "Frozen origin results differ" {:volume vol}))))
    (dotimes [i warmup] (pass i))
    (let [rows (mapv pass (range trials))
          result {:arm arm :warmup warmup :trials trials :processors (.availableProcessors (Runtime/getRuntime))
                  :cases (into {} (for [k (keys queries)] [k (distribution (map k rows))]))
                  :rows rows}]
      (spit output (pr-str result))
      (prn (dissoc result :rows)))
    (finally (shutdown-agents))))
