(import '(jdk.jfr.consumer RecordedEvent RecordedFrame))

(defn event-name [^RecordedEvent event]
  (.getName (.getEventType event)))

(defn gc-id [^RecordedEvent event]
  (.getInt event "gcId"))

(defn thread-effect [windows thread-id ^Instant previous ^Instant at]
  (some (fn [{:keys [from through effect-id]}]
          (when (and (not (.isBefore previous (instant-at from)))
                     (not (.isAfter at (instant-at through))))
            effect-id))
        (get windows thread-id)))

(defn runtime-worker? [^RecordedEvent event]
  (some->> (.getThread event) .getJavaName (re-matches #"afterglow-runtime-\d+")))

(defn allocation-row [windows [^RecordedEvent previous ^RecordedEvent event]]
  (let [at (.getStartTime event)
        thread-id (some-> (.getThread event) .getJavaThreadId)
        stack (some-> (.getStackTrace event) .getFrames)]
    {:effect (or (thread-effect windows thread-id (.getStartTime previous) at)
                 (when (runtime-worker? event) :runtime-worker-without-effect)
                 :unmapped-thread)
     :object-class (.getName (.getClass event "objectClass"))
     :stack (mapv (fn [^RecordedFrame frame]
                    (let [method (.getMethod frame)]
                      (str (.getName (.getType method)) "/" (.getName method))))
                  (take 5 stack))
     :weight (.getLong event "weight")}))

(defn allocation-ranking [samples windows limit]
  (let [by-thread (group-by #(some-> ^RecordedEvent % .getThread .getJavaThreadId) samples)
        ;; A first sample can include allocation weight from before this interval.
        qualified (mapcat (fn [[_ events]]
                            (partition 2 1 (sort-by #(.getStartTime ^RecordedEvent %) events)))
                          (dissoc by-thread nil))
        rows (map (partial allocation-row windows) qualified)
        ranked (->> rows
                    (group-by #(dissoc % :weight))
                    (map (fn [[stack entries]]
                           (assoc stack :sample-count (count entries)
                                        :sample-weight-bytes (reduce + (map :weight entries)))))
                    (sort-by (juxt (comp - :sample-weight-bytes) :object-class :stack :effect)))]
    {:recorded-sample-count (count samples) :qualified-sample-count (count rows)
     :sample-weight-bytes (reduce + (map :weight rows))
     :top-stacks (vec (take limit ranked))}))

(defn allocation-window [samples windows ^Instant end]
  (let [start (.minusSeconds end 1)
        in-window (filter (fn [^RecordedEvent event]
                            (let [at (.getStartTime event)]
                              (and (not (.isBefore at start)) (.isBefore at end))))
                          samples)]
    (assoc (allocation-ranking in-window windows 8)
           :window-ms 1000 :stock-runtime-worker-samples (count (filter runtime-worker? in-window)))))

(defn describe-pause [groups id ^RecordedEvent pause]
  (let [^RecordedEvent collection (get (:collections groups) id)]
    {:gc-id id :phase (.getString pause "name")
     :pause-ms (msec (.toNanos (.getDuration pause)))
     :collector (some-> collection (.getString "name"))
     :cause (some-> collection (.getString "cause"))
     :cycle-ms (some-> collection .getDuration .toNanos msec)
     :pause-after-cycle-start-ms (when collection
                                   (msec (.toNanos (Duration/between (.getStartTime collection)
                                                                    (.getStartTime pause)))))
     :cycle-heap-used-bytes (into {} (map (fn [^RecordedEvent event]
                                           [(.getString event "when") (.getLong event "heapUsed")]))
                                 (get (:heaps groups) id))}))

(defn timeout-pauses [pauses {details :details}]
  (let [{:keys [timeout-ms worker-timing]} details
        {:keys [deadline-ns decision-ns]} worker-timing]
    (when (and deadline-ns decision-ns)
      (let [start (instant-at (- deadline-ns (* 1000000 timeout-ms)))
            deadline (instant-at deadline-ns)
            decision (instant-at decision-ns)]
        (for [^RecordedEvent pause pauses
              :let [span (overlap start decision pause)]
              :when span]
          {:pause pause :batch-overlap-ms span
           :crosses-deadline? (and (not (.isAfter (.getStartTime pause) deadline))
                                   (.isAfter (.getEndTime pause) deadline))})))))

(defn print-gc-capture [events misses job-windows]
  (let [misses (filter #(= :afterglow.runtime.executor/timeout (get-in % [:error :details :type])) misses)
        events (group-by event-name events)
        pauses (get events "jdk.GCPhasePause")
        samples (get events "jdk.ObjectAllocationSample")
        groups {:collections (into {} (map (juxt gc-id identity)) (get events "jdk.GarbageCollection"))
                :heaps (group-by gc-id (get events "jdk.GCHeapSummary"))}
        windows (group-by :tid job-windows)
        joined (mapv (fn [{:keys [error] :as miss}]
                       (let [matches (timeout-pauses pauses error)]
                         (assoc (select-keys miss [:trial :frame :logical-ms :held-frame])
                                :worker-deadline-timestamps? (boolean (get-in error [:details :worker-timing]))
                                :matches (mapv (fn [{:keys [pause] :as match}]
                                                 (merge (dissoc match :pause)
                                                        (describe-pause groups (gc-id pause) pause)))
                                               (take 8 (sort-by :batch-overlap-ms > matches))))))
                     misses)
        crossing (->> misses (mapcat #(timeout-pauses pauses (:error %)))
                      (filter :crosses-deadline?) (sort-by :batch-overlap-ms >) first)
        ^RecordedEvent selected (or (:pause crossing)
                                    (first (sort-by #(.getDuration ^RecordedEvent %) #(compare %2 %1) pauses)))]
    (prn :gc-capture {:event-counts (into (sorted-map) (map (fn [[name rows]] [name (count rows)])) events)
                      :stacked-allocation-samples (count (filter #(some-> ^RecordedEvent % .getStackTrace .getFrames seq) samples))
                      :unforced-timeouts joined})
    (when selected
      (let [id (gc-id selected)
            ^RecordedEvent collection (get (:collections groups) id)
            pause-start (.getStartTime selected)
            cycle-start (some-> collection .getStartTime)
            before-cycle? (and cycle-start (not (.isAfter cycle-start pause-start)))]
        (prn :allocation-context {:selection (if crossing :deadline-crossing-pause :longest-recorded-pause)
                                  :gc (describe-pause groups id selected)
                                  :allocation-anchor (if before-cycle? :gc-cycle-start :pause-start)
                                  :allocation (allocation-window samples windows (if before-cycle? cycle-start pause-start))})))
    (prn :recording-worker-allocations (allocation-ranking (filter runtime-worker? samples) windows 5))))
