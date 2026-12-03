(println "Loading paired weighted venue")
(flush)
(require '[clojure.data.json :as json]
         '[clojure.string :as str])
(import '[java.io BufferedOutputStream DataOutputStream OutputStream OutputStreamWriter Writer]
        '[java.security DigestOutputStream MessageDigest]
        '[java.util Arrays HexFormat])
(def position-columns :afterglow.spatial.geometry/position-columns)
(defn check! [condition message data]
  (when-not condition (throw (ex-info message data))))

(defn checked-var [ns-name var-name]
  (require ns-name)
  (or (ns-resolve ns-name var-name)
      (throw (ex-info "Harness dependency is unavailable" {:namespace ns-name :var var-name}))))

(defn ordered [key-for entries]
  (map second (sort-by first (map (fn [entry] [(pr-str (key-for entry)) entry]) entries))))

(defn stable-stack-frame [value]
  ;; Clojure assigns anonymous class numbers per JVM in compilation order.
  ;; Keep the class nesting, named functions, source, line and method.
  (if (and (map? value) (string? (:class value)) (string? (:method value))
           (string? (:file value)) (integer? (:line value))
           (str/ends-with? (:file value) ".clj"))
    (update value :class str/replace #"(?<=\$fn__)\d+" "N")
    value))

(defn write-canonical! [^Writer writer value normalise?]
  (let [value (if normalise? (stable-stack-frame value) value)
        items! (fn [opening closing xs]
                 (.write writer ^String opening)
                 (doseq [item xs] (write-canonical! writer item normalise?) (.write writer " "))
                 (.write writer ^String closing))]
    (cond
      (map? value) (items! "{" "}" (mapcat identity (ordered key value)))
      (set? value) (items! "#{" "}" (ordered identity value))
      (sequential? value) (items! "[" "]" value)
      (or (nil? value) (boolean? value) (number? value) (string? value)
          (symbol? value) (keyword? value) (char? value) (uuid? value) (inst? value))
      (.write writer (pr-str value))
      :else (throw (ex-info "Unsupported value in replay state" {:type (type value)})))))

(defn digest [value & [normalise?]]
  (let [sha (MessageDigest/getInstance "SHA-256")]
    (with-open [writer (OutputStreamWriter. (DigestOutputStream. (OutputStream/nullOutputStream) sha) "UTF-8")]
      (write-canonical! writer value normalise?))
    (.formatHex (HexFormat/of) (.digest sha))))


(defn delay-state [rig]
  (if-let [columns (position-columns rig)]
    (if (realized? columns) :realized :pending)
    :absent))

(defn capture [write-bytes]
  (let [sha (MessageDigest/getInstance "SHA-256")]
    (with-open [data (DataOutputStream. (BufferedOutputStream.
                       (DigestOutputStream. (OutputStream/nullOutputStream) sha)))]
      (write-bytes data)
      {:size (.size data) :sha256 (do (.flush data) (.formatHex (HexFormat/of) (.digest sha)))})))
(def artdmx-header (byte-array [65 114 116 45 78 101 116 0 0 80]))

(defn write-packets! [^DataOutputStream data packets]
  (.writeInt data (count packets))
  (doseq [^bytes packet packets]
    (let [n (alength packet)]
      (check! (and (>= n 18)
                   (Arrays/equals artdmx-header (Arrays/copyOf packet 10))
                   (= n (+ 18 (bit-shift-left (bit-and (aget packet 16) 255) 8)
                              (bit-and (aget packet 17) 255))))
              "Invalid ArtDMX packet" {:length n})
      (.writeInt data n)
      (.write data packet))))

(defn write-compact! [^DataOutputStream data {:keys [target-order fields]}]
    (.writeInt data (count target-order))
    (doseq [id target-order] (.writeUTF data (pr-str id)))
    (.writeInt data (count fields))
    (doseq [[attribute {:keys [type components values valid]}] (sort-by key fields)]
      (.writeUTF data (str attribute))
      (.writeUTF data (str type))
      (.writeInt data components)
      (.writeInt data (alength ^doubles values))
      (dotimes [i (alength ^doubles values)]
        (.writeLong data (Double/doubleToRawLongBits (aget ^doubles values i))))
      (.writeInt data (alength ^booleans valid))
      (dotimes [i (alength ^booleans valid)] (.writeBoolean data (aget ^booleans valid i)))))

(require '[afterglow.render.coverage :as coverage]
         '[afterglow.render.frame :as render]
         '[afterglow.output.scheduler :as scheduler]
         '[tolglow.bench-show :as bench]
         '[tolglow.perf.venue-rig :as venue]
         '[tolglow.perf.weighted-live.scene :as scene]
         '[tolglow.perf.weighted-venue :as weighted]
         '[tolglow.show :as show])
(import '[java.util BitSet])

(defn initial-scene [pixels]
  (let [create show/create-runtime]
    (with-redefs [show/create-runtime #(create (assoc % :worker-timeout-ms 10000))]
      (scene/build pixels))))

(defn deterministic-commands [run]
  (let [ordinary @#'show/command
        sequence-number (volatile! 0)
        command (fn [model payload time-ms & [authority]]
                  (ordinary model
                            (cond-> payload
                              (not (:command-id payload))
                              (assoc :command-id (str "coverage-internal-" (vswap! sequence-number inc))))
                            time-ms authority))]
    (with-redefs-fn {#'show/command command} run)))

(defn add-overlays [{:keys [model] :as scenario} pixels mode]
  (let [ids (mapv :id (take pixels (get-in model [:rig :fixtures])))
        width (quot pixels 4)
        target-indices (fn [i]
                         (let [offset (if (= mode :disjoint) (* i width) (if (= i 0) 18 16))]
                           (subvec ids offset (+ offset width))))
        definitions (mapv (fn [i]
                            {:id (keyword (str "indexed-cover-" i)) :version 1
                             :params {:level {:type :number :bounds [0 1] :default (+ 0.15 (* 0.17 i))}}
                             :targets (target-indices i)
                             :outputs (zipmap [:red :green :blue]
                                              (:args (venue/spatial-color :sculpture)))})
                          (range 4))
        prepared (reduce (fn [m [i {:keys [id] :as effect}]]
                           (-> m
                               (bench/command [id :publish] {:op :registry/publish :kind :effects :definition effect})
                               (bench/command [id :cue] {:op :cue/put :cue {:id id :effect-id id :priority (+ 50 i)
                                                                           :reload-policy :preserve-state}})
                               (bench/command [id :run] {:op :cue/launch :cue-id id})))
                         model (map-indexed vector definitions))
        instance-ids (mapv (fn [{:keys [id]}]
                             (:id (first (filter #(= id (:cue-id %)) (vals (:instances prepared)))))) definitions)]
    (assoc scenario :model prepared :overlays definitions :overlay-instances instance-ids)))

(defn setup [pixels mode]
  (let [{:keys [model] :as scenario} (cond-> (initial-scene pixels)
                                      (not= mode :canonical) (add-overlays pixels mode))
        clock (volatile! 0.0)
        sink (bench/capture-sink)
        runtime (show/create-runtime {:model model :workspace-options nil :worker-timeout-ms 10000
                                      :workers 2 :batch? true :independent-output? true
                                      :sink sink :effect-log! (fn [_]) :physical-now-ms #(deref clock)})]
    (assoc scenario :runtime runtime :sink sink :clock clock)))

(defn submit! [runtime i id payload]
  (show/submit! runtime (assoc payload :command-id (str "coverage-" id "-" i))))

(defn capture-restore! [runtime sink clock i]
  ;; Restore changes the epoch. Complete that boundary before submitting
  ;; host-step!'s periodic master command, which belongs to the new epoch.
  (let [now (* 25.0 (+ i 0.5))]
    (vreset! clock now)
    (vreset! (:latest sink) [])
    (show/tick! runtime now)
    (scheduler/publish! (:publisher runtime))
    (let [{:keys [model status]} @(:state runtime)
          packets @(:latest sink)]
      (check! (and (:restored? status) (= 1 (:epoch model)) (seq packets))
              "Expected the restored epoch and its captured packets"
              {:status status :epoch (:epoch model) :packets (count packets)})
      {:packets (count packets) :artdmx (capture #(write-packets! % packets))
       :model (digest model true)})))

(defn advance! [{:keys [runtime sink clock volume-ids overlays overlay-instances]} i parity?]
  (let [plain (fn [id payload] (submit! runtime i id payload))
        current (:model @(:state runtime))
        targets (get-in current [:rig :fixtures])
        cue-instances (into {} (map (juxt :cue-id :id)) (vals (:instances current)))
        edits (when parity?
                (cond
                  (and (= i 2) (seq overlays))
                  [(show/submit! runtime :definition {:kind :effects :definition
                                                     (assoc-in (assoc (first overlays) :version 2) [:outputs :red] 2.0)})]
                  (and (= i 3) (seq overlays))
                  [(show/submit! runtime :definition {:kind :effects :definition
                                                     (assoc-in (assoc (first overlays) :version 3) [:outputs :red] 0.22)})]
                  (= i 5)
                  [(show/submit! runtime :rig (update-in (:rig current) [:fixtures 0 :position 2] + 0.125))]
                  (and (= i 6) (seq overlays))
                  (mapv #(plain % {:op :instance/end :instance-id % :force? true}) (rest overlay-instances))
                  (= i 8)
                  [(show/submit! runtime :import {:source (show/export-show-source runtime)})]))
        moved (when-not (and parity? (= i 8))
                (mapv (fn [id volume]
                        (plain id {:op :param/set :instance-id id :param :position :value (:position volume)}))
                      (if (zero? (:epoch current))
                        volume-ids
                        (mapv (comp cue-instances weighted/field-id) (range 4)))
                      (weighted/volumes 4 scene/selection (/ i 16.0))))
        indices (if parity? (vec (range (- (count targets) 64) (count targets))) [])
        restore (when (and parity? (= i 8)) (capture-restore! runtime sink clock i))
        frame (bench/projected-host-step! runtime sink clock indices i)
        ;; Import intentionally rekeys the runtime. Check successful admission before capturing.
        replies (mapv deref (concat edits moved))]
    (check! (every? #(= :accepted (:status %)) replies) "Replay edit was rejected"
            {:frame i :replies replies})
    (assoc frame :restore restore)))

(defn coverage-receipt [blocks]
  (reduce (fn [acc {:keys [compiled]}]
            (let [{:keys [target-ids target-indices columns]} compiled
                  count (count target-ids)]
              (reduce (fn [acc {:keys [attribute components]
                                ^BitSet covered ::coverage/validate-targets}]
                        (if (and covered (not-any? #(#{:aim :direction} (:attribute %)) columns))
                          (let [n (loop [row 0 total 0]
                                    (if (< row count)
                                      (let [index (if target-indices (aget ^ints target-indices row) (int row))]
                                        (recur (inc row) (+ total (if (.get covered index) 1 0))))
                                      total))]
                            (update acc attribute (fnil + 0) (* n components)))
                          acc))
                      acc columns)))
          {} blocks))

(defn measure! [scenario warmup samples]
  (dotimes [i warmup] (advance! scenario i false))
  (let [{:keys [allocated cpu thread-count]} (bench/worker-counters)
        gc-before (bench/gc-snapshot)
        reads (mapv (fn [i]
                      (let [b (allocated) c (cpu) start (System/nanoTime)
                            result (advance! scenario i false)
                            t (System/nanoTime) elapsed (/ (- t start) 1.0e6)
                            cpu-ms (/ (- (cpu) c) 1.0e6) bytes (- (allocated) b)]
                        (check! (not-any? :fault (vals (get-in result [:model :instances])))
                                "Timed show contained effect faults" {:frame i})
                        {:frame i :cpu-ms cpu-ms :wall-ms elapsed :bytes bytes
                         :tick-ms (get-in result [:stages-ms :tick])
                         :publish-ms (get-in result [:stages-ms :publish])
                         :artdmx (capture #(write-packets! % (:packets result)))}))
                    (range warmup (+ warmup samples)))
        gc-after (bench/gc-snapshot)]
    {:threads thread-count :warmup warmup :samples reads :gc-before gc-before :gc-after gc-after
     :distributions (into {}
                          (for [k [:cpu-ms :wall-ms :bytes :tick-ms :publish-ms]]
                            [k (bench/distribution (map k reads))]))}))

(defn replay! [{:keys [model overlays runtime] :as scenario} mode capture-path]
  (let [plan coverage/plan
        marked (volatile! [])
        trace (fn [blocks]
                (let [planned (plan blocks)]
                  (vswap! marked conj (coverage-receipt planned))
                  planned))
        positions (mapv :position (get-in model [:rig :fixtures]))
        fault-for (fn [state]
                    (some #(when (= (get-in (first overlays) [:id]) (:effect-id %))
                             (select-keys % [:effect-id :effect-version :fault :reload-fault]))
                          (vals (get-in state [:model :instances]))))]
    (with-open [output (DataOutputStream. (BufferedOutputStream. (java.io.FileOutputStream. (str capture-path ".artdmx"))))]
      (with-redefs [coverage/plan trace]
        (let [frames (mapv (fn [i]
                             (vreset! marked [])
                             (let [{:keys [model intents packets preview restore]} (advance! scenario i true)
                                   state @(:state runtime)
                                   compact (:compact (:output state))
                                   fault (fault-for state)]
                               (when (and (seq overlays) (= i 2))
                                 (check! (= 1 (:effect-version fault)) "Failed reload displaced the previous effect"
                                         {:fault fault})
                                 (check! (= :evaluate (get-in fault [:reload-fault :stage]))
                                         "Invalid authored emitter level did not fault during evaluation" {:fault fault}))
                               (when (and (seq overlays) (= i 3))
                                 (check! (and (= 3 (:effect-version fault)) (nil? (:reload-fault fault)))
                                         "Corrected effect did not reload" {:fault fault}))
                               (when (= i 8) (check! (= 1 (:epoch model)) "Import did not adopt a new show epoch" {}))
                               (write-packets! output packets)
                               {:frame i :restore restore :packets (count packets)
                                :artdmx (capture #(write-packets! % packets))
                                :compact (capture #(write-compact! % compact))
                                :model (digest model true) :intents (digest intents true)
                                :raw-digests [(digest model) (digest intents) (digest (:fault-events state))]
                                :fault-events (digest (:fault-events state) true)
                                :fault fault :marked @marked :movers preview
                                :epoch (:epoch model)}))
                           (range 12))]
          (when (and (= mode :overlap) (= :candidate (keyword (System/getenv "COVERAGE_VARIANT"))))
            (check! (pos? (reduce + 0 (mapcat vals (:marked (first frames)))))
                    "The overlap replay did not exercise indexed coverage" {}))
          {:positions positions :frames frames})))))


(defn run-one! [scope mode pixels prefix warmup samples]
  (println "Running" scope mode pixels)
  (flush)
  (let [scenario (setup pixels mode)
        output (str prefix "-" (name mode))]
    (try
      (spit (str output ".json")
            (json/write-str
             (merge {:variant (System/getenv "COVERAGE_VARIANT") :mode mode :pixels pixels :movers 64}
                    (if (= scope "timing")
                      (measure! scenario warmup samples)
                      (replay! scenario mode output)))))
      (finally (show/stop! (:runtime scenario))))))

(let [[scope modes pixels prefix warmup samples] *command-line-args*]
  (try
    (doseq [mode (map keyword (str/split modes #","))]
      (deterministic-commands
       #(run-one! scope mode (parse-long pixels) prefix (parse-long warmup) (parse-long samples))))
    (finally (shutdown-agents))))
