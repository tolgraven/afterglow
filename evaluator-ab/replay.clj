(require '[afterglow.render.typed-layers :as typed-layers]
         '[afterglow.runtime.executor :as executor]
         '[clojure.java.io :as io]
         '[clojure.test :as test]
         '[clojure.walk :as walk]
         '[tolglow.perf.pixel-modifiers :as pixels]
         '[tolglow.show :as show]
         '[tolglow.typed-layers-host-test])

(import '(com.sun.management ThreadMXBean)
        '(java.lang.management ManagementFactory)
        '(java.nio.charset StandardCharsets)
        '(java.nio.file Files)
        '(java.util Arrays)
        '(java.util.concurrent ConcurrentLinkedQueue))

(set! *warn-on-reflection* true)

(def ^ThreadMXBean thread-bean (ManagementFactory/getThreadMXBean))
(when-not (.isThreadAllocatedMemorySupported thread-bean)
  (throw (ex-info "Thread allocation counters unavailable" {})))
(.setThreadAllocatedMemoryEnabled thread-bean true)

(def original-map-work executor/map-work)
(def universe-order [1 2 9])
(def universes (set universe-order))
(def frames-per-rehearsal 40)
(def ^:dynamic *batches* nil)
(def ^:dynamic *measure-allocation?* false)

(defn measured-worker [f ^ConcurrentLinkedQueue samples job]
  (let [effect-id (get-in job [:instance :effect-id])
        start (.getCurrentThreadAllocatedBytes thread-bean)]
    (try
      (f job)
      (finally
        (let [end (.getCurrentThreadAllocatedBytes thread-bean)]
          (.add samples [effect-id (when (and (<= 0 start) (<= start end)) (- end start))]))))))

(defn observed-map-work [pool f jobs]
  (let [samples (when *measure-allocation?* (ConcurrentLinkedQueue.))
        worker (if samples (partial measured-worker f samples) f)
        start (System/nanoTime)]
    (try
      (original-map-work pool worker jobs)
      (finally
        (let [wall-ns (- (System/nanoTime) start)]
          (vswap! *batches* conj
                  (cond-> {:wall-ns wall-ns}
                    samples (assoc :worker-bytes (vec samples)))))))))

(defn fixture [name]
  (deref (ns-resolve 'tolglow.typed-layers-host-test name)))

(defn full-packet-bytes ^bytes [packets]
  (let [packet-size (alength ^bytes (packets (first universe-order)))
        buffer (byte-array (* packet-size (count universe-order)))]
    (doseq [[index universe] (map-indexed vector universe-order)]
      (System/arraycopy (packets universe) 0 buffer (* index packet-size) packet-size))
    buffer))

(defn canonical-value [value]
  (cond
    (map? value) (into (sorted-map) value)
    (or (nil? value) (number? value) (string? value) (keyword? value)
        (symbol? value) (boolean? value) (vector? value)) value
    :else (throw (ex-info "Unexpected rich CPU value" {:class (class value)}))))

(defn cpu-bytes ^bytes [output]
  (.getBytes ^String (pr-str (walk/postwalk canonical-value
                                          (select-keys output [:target-order :values])))
             StandardCharsets/UTF_8))

(defn capture-bytes! [capture-dir frame kind ^bytes content]
  (let [file (io/file capture-dir (format "%02d.%s" (int frame) (name kind)))
        path (.toPath file)]
    (if (.exists file)
      (Arrays/equals content (Files/readAllBytes path))
      (do (with-open [output (io/output-stream file)]
            (.write ^java.io.OutputStream output content))
          true))))

(defn tick [runtime logical-frame]
  (let [sink (:sink runtime)
        previous-capture @(:latest sink)
        previous-state @(:state runtime)
        previous-frame (get-in previous-state [:model :frame-number] 0)
        _ (vreset! (:latest sink) nil)
        [tick-wall-ns batches]
        (binding [*batches* (volatile! [])]
          (let [start (System/nanoTime)]
            (show/tick! runtime (* 25.0 logical-frame))
            [(- (System/nanoTime) start) @*batches*]))
        {:keys [status model output]} @(:state runtime)
        current-frame (:frame-number model)
        failure (:error status)
        faulted-effects (into [] (keep #(when (:fault %) (:effect-id %))) (vals (:instances model)))
        row {:logical-frame logical-frame :committed-frame current-frame
             :tick-wall-ns tick-wall-ns :batches batches :faulted-effects faulted-effects
             :output-error? (some? (:output-error status))}]
    (cond
      failure
      (let [latest @(:latest sink)]
        (assoc row :render-error (or (get-in failure [:details :type]) :untyped)
               :stock-deadline-ms (get-in failure [:details :timeout-ms])
               :previous-frame previous-frame
               :held-committed-output? (and (= previous-frame current-frame)
                                            (identical? output (:output previous-state)))
               :capture-sends (:sends latest 0)
               :resent-prior-packets? (boolean (pixels/packets-equal? (:packets previous-capture)
                                                                    (:packets latest)))))

      (:output-error? row) row

      :else
      (let [packets (pixels/captured-packets! sink current-frame universes)
            composition (select-keys (meta output) [::typed-layers/typed ::typed-layers/fallback])]
        (assert (= (inc previous-frame) current-frame))
        (assert (= 193 (count (:values output)) (count (:target-order output))))
        (assert (= 102 (pixels/dmx-byte packets 9 1)))
        (assert (= #{:keyhole :wash} (set (map :cue-id (vals (:instances model))))))
        (assert (= 1 (count batches)))
        (when *measure-allocation?*
          (let [samples (:worker-bytes (first batches))]
            (assert (= {:keyhole 1 :wash 1} (frequencies (map first samples))))
            (assert (every? (comp nat-int? second) samples))))
        (assoc row :composition composition :capture [output packets])))))

(defn verify-frame! [capture-dir warmup? {:keys [logical-frame capture] :as row}]
  (let [[output packets] capture
        row (dissoc row :capture)]
    (if (and capture (not warmup?))
      (assoc row :cpu-matches? (capture-bytes! capture-dir logical-frame :cpu (cpu-bytes output))
                 :packets-match? (capture-bytes! capture-dir logical-frame :artdmx (full-packet-bytes packets)))
      row)))

(defn run-rehearsal [capture-dir profile trial warmup?]
  (let [runtime ((fixture 'runtime) ((fixture 'cases) :keyhole) false true)]
    (assert (= 500 (get-in runtime [:executor :timeout-ms])))
    (assert (false? (:batch? runtime)))
    (assert (true? (:typed-layers? runtime)))
    (try
      (binding [*measure-allocation?* (= profile :allocation)]
        (let [frames (mapv #(tick runtime %) (range 1 (inc frames-per-rehearsal)))]
          {:profile profile :trial trial :warmup? warmup?
           :frames (mapv (partial verify-frame! capture-dir warmup?) frames)}))
      (finally (show/stop! runtime)))))

(defn distribution [samples]
  (let [ordered (vec (sort samples))
        total (count ordered)
        rank (fn [fraction] (ordered (dec (long (Math/ceil (* fraction total))))))]
    (when (pos? total)
      {:n total :sum (reduce + ordered) :min (first ordered) :p50 (rank 0.50)
       :p95 (rank 0.95) :p99 (rank 0.99) :max (peek ordered)})))

(defn observations [trials]
  (let [success? #(nil? (:render-error %))
        measured (remove :warmup? trials)
        wall-frames (mapcat :frames (filter #(= :wall (:profile %)) measured))
        allocation-frames (filter success? (mapcat :frames (filter #(= :allocation (:profile %)) measured)))
        wall-ticks (map :tick-wall-ns wall-frames)
        batch-walls (map :wall-ns (mapcat :batches wall-frames))
        samples (mapcat :worker-bytes (mapcat :batches allocation-frames))]
    {:owner-wall-ns (distribution wall-ticks)
     :batch-wall-ns (distribution batch-walls)
     :owner-over-25-ms (count (filter #(> % 25000000) wall-ticks))
     :batch-over-25-ms (count (filter #(> % 25000000) batch-walls))
     :worker-bytes (into (sorted-map)
                         (for [[effect-id rows] (group-by first samples)]
                           [effect-id (distribution (map second rows))]))
     :worker-bytes-per-frame (distribution
                              (for [frame allocation-frames]
                                (reduce + (map second (mapcat :worker-bytes (:batches frame))))))
     :faults (vec (for [{:keys [profile trial warmup? frames]} trials
                        row frames
                        :when (or (:render-error row) (:output-error? row) (seq (:faulted-effects row))
                                  (false? (:cpu-matches? row)) (false? (:packets-match? row)))]
                    (assoc row :profile profile :trial trial :warmup? warmup?)))
     :commits (count (filter success? (mapcat :frames measured)))
     :warmup-commits (count (filter success? (mapcat :frames (filter :warmup? trials))))
     :cpu-matches (count (filter :cpu-matches? (mapcat :frames measured)))
     :packet-matches (count (filter :packets-match? (mapcat :frames measured)))
     :composition-routes (frequencies (map :composition (filter success? wall-frames)))}))

(let [[capture-dir samples-path label repeats-arg warmups-arg] *command-line-args*
      repeats (parse-long repeats-arg)
      warmups (parse-long warmups-arg)
      counters (ref test/*initial-report-counters*)]
  (assert (and (pos-int? repeats) (nat-int? warmups)))
  (.mkdirs (io/file capture-dir))
  (let [summary
        (try
          (let [trials (binding [test/*report-counters* counters]
                         (with-redefs [executor/map-work observed-map-work]
                           (vec (for [profile [:wall :allocation]
                                      trial (range (- warmups) repeats)]
                                  (run-rehearsal capture-dir profile (inc trial) (neg? trial))))))
                summary (assoc (observations trials) :arm label :repeats-per-profile repeats
                               :warmups-per-profile warmups :stock-deadline-ms 500
                               :worker-count 2 :frames-per-rehearsal frames-per-rehearsal)]
            (assert (zero? (+ (:fail @counters) (:error @counters))))
            (spit samples-path (str (pr-str {:summary summary :trials trials}) "\n"))
            (prn summary)
            summary)
          (finally (shutdown-agents)))]
    (when (seq (:faults summary))
      (System/exit 3))))
