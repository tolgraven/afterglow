(require '[afterglow.runtime.executor :as executor]
         '[tolglow.perf.pixel-modifiers :as pixels]
         '[tolglow.show :as show]
         '[tolglow.typed-layers-host-test])
(import '(com.sun.management ThreadMXBean)
        '(java.lang.management ManagementFactory)
        '(java.time Duration Instant)
        '(java.util.concurrent ConcurrentHashMap ConcurrentLinkedQueue CountDownLatch)
        '(jdk.jfr Recording)
        '(jdk.jfr.consumer RecordingFile))

(def ^ThreadMXBean thread-bean (ManagementFactory/getThreadMXBean))
(assert (.isThreadCpuTimeSupported thread-bean))
(assert (.isThreadAllocatedMemorySupported thread-bean))
(.setThreadCpuTimeEnabled thread-bean true)
(.setThreadAllocatedMemoryEnabled thread-bean true)

(def ^ConcurrentHashMap active (ConcurrentHashMap.))
(def alive (atom true))
(def selected (atom []))
(def heights (atom {}))
(def misses (atom []))
(def capture-path (System/getenv "TOLGLOW_1016_GC_CAPTURE_FILE"))
(def job-windows (atom []))
(def ^:dynamic *frame* nil)
(def ^:dynamic *forced-gate* nil)
(def original-map executor/map-work)
(def key-fn (comp #(select-keys % [:id :effect-id]) :instance))
(def recording-origin
  (let [before (System/nanoTime) now (Instant/now) after (System/nanoTime)]
    [now (+ before (quot (- after before) 2)) (/ (- after before) 2.0)]))

(defn msec [n] (when (some? n) (/ (double n) 1e6)))
(defn since [a b] (when (and a b) (msec (- b a))))
(defn observed [tid]
  (let [before (System/nanoTime)
        cpu (.getThreadCpuTime thread-bean tid)
        allocation (.getThreadAllocatedBytes thread-bean tid)
        state (some-> (.getThreadInfo thread-bean tid) .getThreadState str)]
    {:before before :after (System/nanoTime) :cpu (when-not (neg? cpu) cpu)
     :allocation (when-not (neg? allocation) allocation) :state state}))

(defn measure-worker [f jobs job]
  (let [tid (.threadId (Thread/currentThread))
        key (key-fn job)
        row {:tid tid :key key :start (observed tid) :end (volatile! nil)
             :samples (ConcurrentLinkedQueue.)}]
    (.put jobs key row)
    (.put active tid row)
    (try
      (f job)
      (finally
        (vreset! (:end row) (observed tid))
        (.remove active tid)))))

(def sampler
  (doto (Thread.
         ^Runnable
         (reify Runnable
           (run [_]
             (while @alive
               (doseq [{:keys [tid samples]} (.values active)]
                 (.add ^ConcurrentLinkedQueue samples (observed tid)))
               (Thread/sleep 20))))
         "effect-worker-cpu-sampler")
    (.setDaemon true)
    (.start)))

(defn count-delta [key a b]
  (when (and (some? (key a)) (some? (key b)))
    (max 0 (- (key b) (key a)))))

(defn sampled-job [cutoff row]
  (let [{:keys [tid key start end samples]} row
        finish @end
        cutoff (if (and finish (<= (:after finish) cutoff)) (:after finish) cutoff)
        before (->> (concat [start] samples (when finish [finish]))
                    (filter #(<= (:after %) cutoff))
                    (sort-by :after)
                    vec)
        last-pre (peek before)
        gap (when last-pre (- cutoff (:before last-pre)))
        cpu (count-delta :cpu start last-pre)]
    {:job-key key :tid tid :worker-entry-ns (:before start) :cpu-sample-cutoff-ns cutoff
     :finished-before-cutoff? (boolean (and finish (<= (:after finish) cutoff)))
     :observed-worker-wall-ms (since (:before start) cutoff)
     :cpu-lower-ms (msec cpu)
     :cpu-upper-ms (when (and cpu gap) (msec (+ cpu gap (- (:after start) (:before start)))))
     :allocated-lower-bytes (count-delta :allocation start last-pre)
     :unobserved-tail-ms (msec gap)
     :samples (count before)
     :sampled-states (frequencies (keep :state (rest before)))}))

(defn trace-map [pool f jobs]
  (let [first-ns (System/nanoTime)
        selected-jobs (ConcurrentHashMap.)
        failure (volatile! nil)
        worker-fn (if-let [gate *forced-gate*] (fn [_] (.await ^CountDownLatch gate)) f)]
    (try
      (original-map pool (partial measure-worker worker-fn selected-jobs) jobs)
      (catch clojure.lang.ExceptionInfo cause
        (vreset! failure (ex-data cause))
        (throw cause))
      (finally
        (let [end (System/nanoTime)
              wall (since first-ns end)
              info (:worker-timing @failure)
              cutoff (or (:decision-ns info) end)
              trial (:trial *frame*)]
          (swap! heights update trial #(max (or % 0) wall))
          (when capture-path
            (swap! job-windows into
                   (map (fn [{:keys [tid key start end]}]
                          {:tid tid :effect-id (:effect-id key)
                           :from (:after start) :through (min cutoff (or (:before @end) cutoff))})
                        (.values selected-jobs))))
          (when (or @failure (>= wall 100.0))
            (swap! selected conj (assoc *frame* :entry-ns first-ns :cutoff-ns cutoff :wall-ms wall
                                        :stock-timing info
                                        :jobs (mapv (partial sampled-job cutoff) (.values selected-jobs))))))))))

(defn run-frames [trial profile]
  (let [fixture #(deref (ns-resolve 'tolglow.typed-layers-host-test %))
        spec (:keyhole (fixture 'cases))
        rt ((fixture 'runtime) spec false true)
        sink (:sink rt)
        gate (when (= profile :parked-control) (CountDownLatch. 1))]
    (try
      (loop [i 1 packets []]
        (if (> i (if gate 11 40))
          packets
          (let [previous @(:latest sink)
                _ (vreset! (:latest sink) nil)
                target (* 25.0 i)
                control? (and gate (= i 11))
                tick #(binding [*frame* {:trial trial :frame i :logical-ms target}
                                *forced-gate* (when control? gate)
                                executor/*timeout-job-key* (when-not (= profile :disabled) key-fn)]
                        (show/tick! (if (and gate (not control?))
                                      (assoc rt :serial-effects? true) rt) target))
                _ (if (or (= profile :sampled) control?)
                    (with-redefs [executor/map-work trace-map] (tick))
                    (tick))
                {:keys [status model]} @(:state rt)
                failure (:error status)]
            (if failure
              (do
                (swap! misses conj {:trial trial :frame i :logical-ms target :prior-frame (:frame-number previous)
                                    :held-frame (:frame-number model) :error failure})
                (when control?
                  (assert (= ::executor/timeout (get-in failure [:details :type])))
                  (assert (= 10 (:frame-number model)))
                  (assert (pixels/packets-equal? (:packets previous) (:packets @(:latest sink)))))
                packets)
              (do
                (assert (= i (:frame-number model)))
                (assert (nil? (:output-error status)))
                (let [data (pixels/captured-packets! sink i #{1 2 9})]
                  (assert (= 102 (pixels/dmx-byte data 9 1)))
                  (recur (inc i) (conj packets data))))))))
      (finally
        (when gate (.countDown gate))
        (show/stop! rt)))))

(defn instant-at [point]
  (let [[^Instant date ref-ns] recording-origin]
    (.plusNanos date (- point ref-ns))))

(defn overlap [^Instant a ^Instant b e]
  (let [from (.getStartTime e)
        to (.getEndTime e)
        begin (if (.isAfter a from) a from)
        end (if (.isBefore b to) b to)]
    (when (.isAfter end begin)
      (msec (.toNanos (Duration/between begin end))))))

(defn jfr-summary [events record]
  (let [start (instant-at (:entry-ns record)) end (instant-at (:cutoff-ns record))
        workers (set (map :tid (:jobs record)))]
    (->> events
         (keep (fn [e]
                 (let [event (.getName (.getEventType e))
                       id (some-> (.getThread e) .getJavaThreadId)]
                   (when (or (= "jdk.GCPhasePause" event) (contains? workers id))
                     (when-let [span (overlap start end e)]
                       {:event event :tid id :overlap-ms span})))))
         (sort-by :overlap-ms >)
         (take 12)
         vec)))

(when capture-path
  (load-file (str (java.io.File. (.getParent (java.io.File. *file*)) "gc_capture.clj"))))
(def jfr-file (.toPath (if capture-path
                       (java.io.File. capture-path)
                       (java.io.File. (System/getProperty "java.io.tmpdir") "effect-worker-cpu.jfr"))))
(def unforced-trials [[:natural-1 :sampled] [:trace-disabled :disabled] [:trace-only :trace-only]
                      [:natural-2 :sampled] [:natural-3 :sampled]])
(try
  (let [packets (with-open [recording (Recording.)]
                  (.setMaxSize recording (* 8 1024 1024))
                  (.enable recording "jdk.GCPhasePause")
                  (when capture-path
                    (.enable recording "jdk.GarbageCollection")
                    (.enable recording "jdk.GCHeapSummary")
                    (doto (.enable recording "jdk.ObjectAllocationSample")
                      (.with "throttle" "150/s")
                      (.withStackTrace)))
                  (doseq [event ["jdk.ThreadPark" "jdk.ThreadSleep" "jdk.JavaMonitorWait" "jdk.JavaMonitorEnter"]]
                    (.withThreshold (.enable recording event) (Duration/ofMillis 10)))
                  (.start recording)
                  (try
                    (mapv (fn [[id profile]]
                            (let [out (run-frames id profile)]
                              (prn :trial id :committed-frames (count out))
                              (flush)
                              [id out]))
                          (cond-> unforced-trials (not capture-path) (conj [:forced-park :parked-control])))
                    (finally (.stop recording) (.dump recording jfr-file))))
        events (RecordingFile/readAllEvents jfr-file)
        disabled (second (first (filter #(= :trace-disabled (first %)) packets)))]
    (doseq [[id frames] packets :when (and (= 40 (count disabled) (count frames)) (not= :trace-disabled id))]
      (assert (every? true? (map pixels/packets-equal? disabled frames)))
      (prn :matching-all-packets id :frames (count frames)))
    (doseq [miss @misses] (prn :timeout miss))
    (doseq [record @selected]
      (prn :sample (assoc record :jfr (jfr-summary events record))))
    (prn :largest-mapper-walls-ms @heights :jfr-event-count (count events)
         :jfr-clock-uncertainty-ms (msec (last recording-origin)))
    (if capture-path
      ((resolve 'print-gc-capture) events @misses @job-windows)
      (assert (= 1 (count (filter #(= :forced-park (:trial %)) @misses))))))
  (finally (reset! alive false) (.join sampler 1000) (shutdown-agents)))
