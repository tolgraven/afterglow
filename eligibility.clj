(require '[afterglow.render.coverage :as coverage]
         '[afterglow.render.layers :as layers]
         '[tolglow.bench-show :as bench]
         '[tolglow.perf.weighted-live.scene :as scene]
         '[tolglow.perf.weighted-venue :as weighted]
         '[tolglow.show :as show])

(defn columns [block]
  (when-let [{:keys [target-ids target-indices blend opacity columns ::layers/opacities]} (:compiled block)]
    {:source (:source block) :rows (count target-ids) :indexed? (some? target-indices)
     :blend blend :opacity opacity :fields (mapv :attribute columns)
     :weighted (when opacities
                 (frequencies (map #(cond (zero? %) :zero (== 1.0 %) :opaque :else :fractional) opacities)))}))

(let [ordinary coverage/plan
      create show/create-runtime
      runtime-builder #(create (assoc % :worker-timeout-ms 10000))
      records (atom [])
      report (fn [blocks] (swap! records conj (mapv columns blocks)) (ordinary blocks))
      {:keys [model volume-ids]} (with-redefs [show/create-runtime runtime-builder] (scene/build 20000))
      {:keys [runtime sink clock]} (#'weighted/new-show model false)]
  (try
    (with-redefs [coverage/plan report]
      (dotimes [i 4]
        (scene/move! runtime volume-ids (/ i 20.0))
        (bench/projected-host-step! runtime sink clock [] i)))
    (spit (first *command-line-args*) (pr-str @records))
    (finally (show/stop! runtime) (shutdown-agents))))
