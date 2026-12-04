(def ^:dynamic *phase-samples* nil)

(def phase-vars
  {:render 'tolglow.show/render-frame
   :advance 'afterglow.runtime.engine/advance
   :resolve 'afterglow.render.frame/resolve-contributions
   :compose 'afterglow.render.frame/compose-layers
   :rich-pack 'afterglow.render.frame/pack-general-state
   :light-scenes 'tolglow.show/advance-light-scenes
   :send 'tolglow.show/send-output!})

(defn phase-wrapper [phase original]
  (fn [& args]
    (if *phase-samples*
      (let [before (System/nanoTime)]
        (try
          (apply original args)
          (finally
            (let [after (System/nanoTime)]
              (vswap! *phase-samples* update phase (fnil conj []) [before after])))))
      (apply original args))))

(defn phase-hooks []
  (into {}
        (for [[phase name] phase-vars
              :let [v (find-var name)]]
          (do (assert (var? v) name)
              [v (phase-wrapper phase @v)]))))

(defn partition-owner [{:keys [tick-wall-ns batches]} samples]
  (doseq [phase (keys phase-vars)]
    (assert (= 1 (count (samples phase))) [phase (keys samples) (count (samples phase))]))
  (let [{[render-start render-end] :render [advance-start advance-end] :advance
         [resolve-start resolve-end] :resolve [compose-start compose-end] :compose
         [pack-start pack-end] :rich-pack [scenes-start scenes-end] :light-scenes
         [send-start send-end] :send} (update-vals samples first)
        batch (:wall-ns (first batches))
        compose (- compose-end compose-start)
        pack (- pack-end pack-start)
        scenes (- scenes-end scenes-start)
        send (- send-end send-start)
        result {:input-and-render-prep (- advance-start render-start)
                :engine-outside-batch (- advance-end advance-start batch)
                :before-resolve (- resolve-start advance-end)
                :native-layer-composition compose
                :rich-values-and-dmx-packing pack
                :other-resolve (- resolve-end resolve-start compose pack)
                :light-scenes scenes
                :other-after-resolve (- render-end resolve-end scenes)
                :output-handoff-with-capture send
                :other-owner (- tick-wall-ns (- render-end render-start) send)}]
    (assert (<= render-start advance-start advance-end resolve-start compose-start compose-end
                pack-start pack-end resolve-end scenes-start scenes-end render-end send-start send-end))
    (assert (every? (comp not neg?) (vals result)) result)
    (assert (= (- tick-wall-ns batch) (reduce + (vals result))))
    result))

(defn rehearsal [capture-dir profile trial warmup?]
  (let [runtime ((fixture 'runtime) ((fixture 'cases) :keyhole) false true)
        instrumented? (= profile :instrumented)]
    (assert (= 500 (get-in runtime [:executor :timeout-ms])))
    (assert (false? (:independent-output? runtime)))
    (try
      (let [run (fn []
                  (mapv (fn [i]
                          (binding [*phase-samples* (when instrumented? (volatile! {}))]
                            (let [row (tick runtime i)
                                  status-frame-ms (get-in @(:state runtime) [:status :frame-ms])]
                              (cond-> (assoc row :stock-frame-ms status-frame-ms)
                                (and instrumented? (:capture row))
                                (assoc :phase-ns (partition-owner row @*phase-samples*))))))
                        (range 1 (inc frames-per-rehearsal))))
            frames (if instrumented? (with-redefs-fn (phase-hooks) run) (run))]
        {:profile profile :trial trial :warmup? warmup?
         :frames (mapv (partial verify-frame! capture-dir false) frames)})
      (finally (show/stop! runtime)))))

(defn summarize-rehearsal [{:keys [frames] :as trial}]
  (let [healthy (filter :packets-match? frames)
        metrics (for [row healthy
                      :let [batch (:wall-ns (first (:batches row)))]]
                  (merge {:owner (:tick-wall-ns row)
                          :batch batch
                          :outside-batch (- (:tick-wall-ns row) batch)}
                         (:phase-ns row)))]
    (merge (dissoc trial :frames)
           {:commits (count (remove :render-error frames))
            :cpu-matches (count (filter :cpu-matches? frames))
            :packet-matches (count healthy)
            :metrics-ns (into (sorted-map)
                              (for [metric (keys (first metrics))]
                                [metric (distribution (map metric metrics))]))
            :faults (vec (filter #(or (:render-error %) (:output-error? %)
                                      (seq (:faulted-effects %)) (false? (:packets-match? %))
                                      (false? (:cpu-matches? %))) frames))})))

(let [[capture-dir results] *command-line-args*
      counters (ref test/*initial-report-counters*)]
  (.mkdirs (io/file capture-dir))
  (try
    (let [trials (binding [test/*report-counters* counters]
                   (with-redefs [executor/map-work observed-map-work]
                     (mapv (fn [i mode] (rehearsal capture-dir mode i (< i 2)))
                           (range)
                           [:control :instrumented :control :instrumented :instrumented :control])))
          summary (mapv summarize-rehearsal trials)]
      (spit results (str (pr-str {:summary summary :trials trials}) "\n"))
      (run! prn summary)
      (assert (zero? (+ (:fail @counters) (:error @counters))))
      (assert (every? #(and (= 40 (:commits %) (:cpu-matches %) (:packet-matches %))
                            (empty? (:faults %))) summary)))
    (finally (shutdown-agents))))
