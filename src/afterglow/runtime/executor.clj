(ns afterglow.runtime.executor
  "Explicit bounded worker boundary for the pure runtime.

  Requiring this namespace starts no threads. Create a pool at show startup, pass
  its mapper to engine/advance, and close it at shutdown. Work is bounded and a
  whole mapping call has one deadline; a failed frame is never returned partly."
  (:import [java.io Closeable]
           [java.util ArrayList]
           [java.util.concurrent ArrayBlockingQueue Callable ExecutionException
            Future FutureTask ThreadFactory ThreadPoolExecutor
            ThreadPoolExecutor$AbortPolicy TimeUnit]
           [java.util.concurrent.atomic AtomicLong AtomicReferenceArray]
           [java.util.concurrent.locks ReentrantLock]))

(defrecord WorkerPool [^ThreadPoolExecutor executor ^ReentrantLock gate
                       timeout-ms max-in-flight]
  Closeable
  (close [_]
    (.shutdownNow executor)
    (try
      (.awaitTermination executor 1 TimeUnit/SECONDS)
      (catch InterruptedException _
        (.interrupt (Thread/currentThread))))))

(defn create
  "Create an explicitly owned bounded executor, without starting worker threads.

  :workers defaults to 2, :queue-size to 32, :timeout-ms to 100. These are positive
  integers. :queue-size is the extra in-flight allowance beyond worker count;
  at most workers + queue-size jobs are submitted simultaneously. The backing
  queue can hold that whole window while worker threads are waking up. One
  mapping call may own a pool at a time; concurrent calls fail immediately.
  Workers are daemon threads as a final process-exit fallback, not a substitute
  for closing the pool. A task that ignores interruption can outlive a timeout;
  the shell should retire such a pool and report the failed frame."
  ([] (create {}))
  ([{:keys [workers queue-size timeout-ms]
     :or {workers 2 queue-size 32 timeout-ms 100}}]
   (doseq [[key value limit] [[:workers workers 1024]
                              [:queue-size queue-size 1000000]
                              [:timeout-ms timeout-ms 3600000]]]
     (when-not (and (integer? value) (pos? value) (<= value limit))
       (throw (ex-info "Invalid bounded executor option"
                       {:type ::invalid-option :option key :value value}))))
   (let [sequence-number (AtomicLong. 0)
         factory (reify ThreadFactory
                   (newThread [_ task]
                     (doto (Thread. task (str "afterglow-runtime-" (.incrementAndGet sequence-number)))
                       (.setDaemon true))))
         executor (ThreadPoolExecutor. workers workers 0 TimeUnit/MILLISECONDS
                                       (ArrayBlockingQueue. (+ workers queue-size))
                                       factory (ThreadPoolExecutor$AbortPolicy.))]
     (->WorkerPool executor (ReentrantLock.) timeout-ms (+ workers queue-size)))))

(defn close!
  "Interrupt queued/running work and wait at most one second for termination."
  [^WorkerPool pool]
  (.close pool))

(def ^:dynamic *timeout-job-key*
  "Bind on the mapping caller to a function of the original job that returns a
  small printable identity. On timeout, ex-data then includes :worker-timing
  with the owner deadline and decision, and one entry per submitted job in
  submission order. All timestamps are JVM monotonic nanoseconds. Missing
  start/finish timestamps describe the state at the decision before cancellation.
  The key function runs after cancellation and after releasing the pool gate.
  A failed projection is marked :job-key-unavailable? and keeps its timing.
  Nil disables tracing."
  nil)

(defn- timed-callable [f job ^AtomicReferenceArray stamps]
  (reify Callable
    (call [_]
      (.set stamps 0 (System/nanoTime))
      (try
        (f job)
        (finally (.set stamps 1 (System/nanoTime)))))))

(defn- timeout-job-sample [decision-ns [job submitted-ns ^AtomicReferenceArray stamps]]
  (let [started-ns (.get stamps 0)
        finished-ns (.get stamps 1)]
    {:job job
     :submitted-ns submitted-ns
     :started-ns (when (and started-ns (<= started-ns decision-ns)) started-ns)
     :finished-ns (when (and finished-ns (<= finished-ns decision-ns)) finished-ns)}))

(defn- project-job-key [job-key {:keys [job] :as sample}]
  (let [sample (dissoc sample :job)]
    (try
      (assoc sample :job-key (job-key job))
      (catch InterruptedException _
        (.interrupt (Thread/currentThread))
        (assoc sample :job-key-unavailable? true))
      (catch Exception _
        (assoc sample :job-key-unavailable? true)))))

(defn- collect-results [jobs max-in-flight deadline ^ArrayBlockingQueue completion submit! decision]
  (loop [remaining (seq jobs) in-flight 0 results []]
    (cond
      (and remaining (< in-flight max-in-flight))
      (do (submit! (first remaining))
          (recur (next remaining) (inc in-flight) results))

      (zero? in-flight) results

      :else
      (let [remaining-ns (- deadline (System/nanoTime))
            task (when (pos? remaining-ns)
                   (.poll completion remaining-ns TimeUnit/NANOSECONDS))]
        (if task
          (recur remaining (dec in-flight) (conj results (.get ^Future task)))
          (do
            (when decision (vreset! decision (System/nanoTime)))
            nil))))))

(defn- map-batch [^WorkerPool pool f jobs trace?]
  (let [^ThreadPoolExecutor executor (:executor pool)
        max-in-flight (:max-in-flight pool)
        completion (ArrayBlockingQueue. max-in-flight)
        submitted (ArrayList.)
        deadline (+ (System/nanoTime) (* 1000000 (long (:timeout-ms pool))))
        samples (when trace? (ArrayList.))
        decision (when trace? (volatile! nil))
        submit! (fn [job]
                  (let [stamps (when samples (AtomicReferenceArray. 2))
                        callable (if stamps
                                   (timed-callable f job stamps)
                                   (reify Callable (call [_] (f job))))
                        task (proxy [FutureTask] [callable]
                               (done [] (.add completion this)))]
                    (.add submitted task)
                    (when stamps (.add ^ArrayList samples [job (System/nanoTime) stamps]))
                    (.execute executor task)))
        results (try
                  (collect-results jobs max-in-flight deadline completion submit! decision)
                  (catch InterruptedException cause
                    (.interrupt (Thread/currentThread))
                    (throw (ex-info "Frame worker wait was interrupted" {:type ::interrupted} cause)))
                  (catch ExecutionException cause
                    (throw (ex-info "Frame worker failed" {:type ::worker-failed} (.getCause cause))))
                  (catch java.util.concurrent.RejectedExecutionException cause
                    (throw (ex-info "Frame work was rejected by the bounded pool"
                                    {:type ::rejected} cause)))
                  (finally
                    (doseq [^Future task submitted]
                      (.cancel task true))
                    (.purge executor)))]
    (or results
        (when samples
          {:deadline-ns deadline :decision-ns @decision
           :jobs (mapv (partial timeout-job-sample @decision) samples)}))))

(defn map-work
  "Map f across jobs using pool, returning results in completion order.

  Throws typed ex-info on timeout, worker failure, closed/busy pool or rejection.
  All submitted futures are cancelled on exit; successful results are already
  complete, so cancellation has no effect on them. The deadline includes queue
  time and all jobs in this mapping call. The runtime restores semantic ordering.
  Bind *timeout-job-key* on the caller to attach timing to a timeout."
  [^WorkerPool pool f jobs]
  (let [^ThreadPoolExecutor executor (:executor pool)
        ^ReentrantLock gate (:gate pool)
        job-key *timeout-job-key*]
    (when-not (.tryLock gate)
      (throw (ex-info "Worker pool already has a frame in flight" {:type ::busy})))
    (let [results (try
                    (when (.isShutdown executor)
                      (throw (ex-info "Worker pool is closed" {:type ::closed})))
                    (map-batch pool f jobs (some? job-key))
                    (finally
                      (.unlock gate)))]
      (if (vector? results)
        results
        (throw (ex-info "Frame worker deadline exceeded"
                        (cond-> {:type ::timeout :timeout-ms (:timeout-ms pool)}
                          results (assoc :worker-timing
                                         (update results :jobs #(mapv (partial project-job-key job-key) %))))))))))

(defn mapper
  "Return the blocking [f jobs] mapper accepted by engine/advance."
  [pool]
  (partial map-work pool))

(defn workers
  "The pool's worker count, for callers that split work into that many jobs."
  [^WorkerPool pool]
  (.getMaximumPoolSize ^ThreadPoolExecutor (:executor pool)))
