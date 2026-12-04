(require '[afterglow.render.blocks :as blocks]
         '[afterglow.render.ir :as ir]
         '[clojure.java.io :as io]
         '[clojure.string :as str])
(import '[clojure.lang IFn IFn$OD Indexed]
        '[com.sun.management ThreadMXBean]
        '[java.lang.management ManagementFactory]
        '[java.nio.charset StandardCharsets]
        '[java.security MessageDigest]
        '[java.util HexFormat])

(set! *warn-on-reflection* true)

(defn constant [value] {:op :const :value value})
(defn parameter
  ([key] (parameter key :number))
  ([key type] {:op :param :key key :type type}))
(defn operation [op & args] {:op op :args (vec args)})
(defn lowered [base & stages]
  (:expression (blocks/plan {:base base :stages (vec stages)})))

(defn cases []
  (let [water {:block :optics/through-water :coordinates :surface-uv
               :inputs {:depth 0.96 :frequency 0.85 :rate 0.22}}
        fog {:block :optics/fog-transmission
             :inputs {:extinction 0.3 :density (parameter :density) :distance 2.4}}
        gel {:block :optics/gel
             :inputs {:transmission (parameter :transmission :vec3)}}]
    [[:scalar-sine (lowered 0.5 {:block :lfo/sine})]
     [:scalar-fog (lowered (parameter :dimmer) fog)]
     [:scalar-exact (operation :min (constant 1)
                                (operation :multiply (parameter :exact-level) (constant 3/2)))]
     [:scalar-four-add (operation :add (parameter :dimmer) (parameter :incoming)
                                   (constant 0.15) (constant 0.05))]
     [:rgb-three-construct (operation :vec3 (parameter :dimmer) (parameter :incoming)
                                      (operation :multiply (constant 0.9) (parameter :weight)))]
     [:scalar-partial-max (ir/partial-max-blend
                          (parameter :dimmer) (parameter :incoming) (parameter :weight))]
     [:rgb-gel (lowered (parameter :color :vec3) gel)]
     [:rgb-mix (operation :mix (parameter :color :vec3)
                           (parameter :transmission :vec3) (parameter :weight))]
     [:rgb-water-fog (lowered (parameter :color :vec3) (assoc water :amount 0.82) gel fog)]]))

(defn environments []
  (object-array
   (for [i (range 256)
         :let [u (/ (double i) 256.0)
               v (/ (double (bit-and (* 17 i) 255)) 256.0)]]
     {:position [u v (- u v)]
      :surface-uv (when-not (zero? (bit-and i 1)) [u v])
      :elapsed-beats (* 8.0 u)
      :params {:dimmer (+ 0.05 (* 0.8 u)) :incoming (+ 0.05 (* 0.8 v)) :weight v
               :density (* 0.42 v)
               :exact-level (/ (inc i) 257)
               :color [u (* 0.7 v) (- 1.0 u)]
               :transmission [(+ 0.05 (* 0.85 v)) (+ 0.1 (* 0.8 u)) 0.86]}})))

(defn scalar-score ^double [value] (double value))

(defn rgb-score ^double [^Indexed value]
  (+ (double (.nth value 0)) (double (.nth value 1)) (double (.nth value 2))))

(defn run-batch ^double [^IFn evaluate ^IFn$OD score ^objects envs ^long calls]
  (loop [index 0 checksum 0.0]
    (if (< index calls)
      (let [value (.invoke evaluate (aget envs (bit-and index 255)))]
        (recur (unchecked-inc index) (+ checksum (.invokePrim score value))))
      checksum)))

(defn numeric-signature [value]
  (if (vector? value)
    [(class value) (mapv numeric-signature value)]
    [(class value) (if (instance? Double value) (Double/doubleToRawLongBits (double value)) value)]))

(defn signature [evaluate ^objects envs]
  (let [values (mapv (comp numeric-signature evaluate) envs)
        data (.getBytes (pr-str values) StandardCharsets/UTF_8)]
    (.formatHex (HexFormat/of) (.digest (MessageDigest/getInstance "SHA-256") data))))

(defn row [& values] (println (str/join "\t" values)))

(defn measure [^ThreadMXBean bean label ^IFn evaluate ^objects envs warmups samples calls]
  (let [score (if (vector? (evaluate (aget envs 0))) rgb-score scalar-score)
        digest (signature evaluate envs)
        class-name (.getName (class evaluate))]
    (dotimes [_ warmups]
      (let [value (run-batch evaluate score envs calls)]
        (when-not (Double/isFinite value)
          (throw (ex-info "Invalid warmup checksum" {:workload label :checksum value})))))
    (dotimes [index samples]
      (let [cpu-start (.getCurrentThreadCpuTime bean)
            allocation-start (.getCurrentThreadAllocatedBytes bean)
            wall-start (System/nanoTime)
            checksum (run-batch evaluate score envs calls)
            wall-ns (- (System/nanoTime) wall-start)
            allocated-bytes (- (.getCurrentThreadAllocatedBytes bean) allocation-start)
            cpu-ns (- (.getCurrentThreadCpuTime bean) cpu-start)]
        (row (name label) (inc index) calls wall-ns cpu-ns allocated-bytes
             (Double/toHexString checksum) digest class-name)))))

(let [[warmups samples calls option] *command-line-args*
      [warmups samples calls] (mapv parse-long [warmups samples calls])
      ^ThreadMXBean bean (ManagementFactory/getThreadMXBean)
      envs (environments)
      workloads (cond-> (cases) (= "reverse" option) reverse)]
  (when-not (and (= "21" (System/getProperty "java.specification.version"))
                 (.isThreadCpuTimeEnabled bean)
                 (.isThreadAllocatedMemoryEnabled bean)
                 (nat-int? warmups) (pos-int? samples) (pos-int? calls))
    (throw (ex-info "Use JDK 21 with CPU and allocated-byte counters and WARMUP SAMPLES CALLS arguments" {})))
  (binding [*out* *err*]
    (prn {:jdk (System/getProperty "java.runtime.version")
          :vm (System/getProperty "java.vm.name")
          :clojure (clojure-version)
          :source (str (io/resource "afterglow/render/ir.clj"))
          :input-jvm-args (vec (.getInputArguments (ManagementFactory/getRuntimeMXBean)))
          :warmup-batches warmups :sample-batches samples :calls-per-batch calls
          :workloads (mapv first workloads)}))
  (row "workload" "sample" "calls" "wall_ns" "cpu_ns" "allocated_bytes" "checksum" "output_sha256" "evaluator")
  (doseq [[label expression] workloads]
    (measure bean label (ir/compile-expression expression) envs warmups samples calls)))
