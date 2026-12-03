(let [root (first *command-line-args*)]
  (binding [*command-line-args* [root]]
    (load-file (str root "/frame-pair.clj"))))

(require '[afterglow.output.artnet :as artnet]
         '[afterglow.render.coverage :as coverage])
(import '[java.io DataOutputStream BufferedOutputStream FileOutputStream]
        '[java.util BitSet])

(defn save-packets! [^DataOutputStream output universes]
  (.writeInt output (count universes))
  (doseq [[u payload] universes]
    (let [^bytes packet (artnet/artdmx-packet u 1 payload)]
      (.writeInt output (alength packet))
      (.write output packet))))

(defn marked-fields [blocks]
  (into {}
        (for [{:keys [attribute]
               ^BitSet mask ::coverage/validate-targets} (mapcat #(get-in % [:compiled :columns]) blocks)
              :when mask]
          [attribute (.cardinality mask)])))

(defn render-inputs [tick]
  (cond-> (input :overlap tick)
    (>= tick 6) (subvec 0 14)))

(defn fail-covered [evaluate patch options blocks]
  (let [row (assoc (nth blocks 13) :source :covered-revision)
        bad (assoc-in row [:batch :outputs :red :values] (double-array (cons 1.5 (repeat 4999 0.25))))]
    (try
      (evaluate patch (assoc blocks 13 bad) options)
      nil
      (catch clojure.lang.ExceptionInfo error
        (assoc (ex-data error) :message (.getMessage error))))))

(defn write-replay [base a?]
  (with-open [output (DataOutputStream. (BufferedOutputStream. (FileOutputStream. (str base ".artdmx"))))]
    (let [records
          (loop [tick 0 previous nil results []]
            (if (= tick 12) results
              (let [edited (update-in fixtures [0 :position 2] + 0.125)
                    baseline (if (>= tick 5)
                               ((requiring-resolve 'afterglow.render.frame-reference/compile-patch) edited)
                               patch-a)
                    candidate (if (>= tick 5) (frame/compile-patch edited) patch-b)
                    options {:master 0.65 :include-values? false :compact-values? true :previous-compact previous}
                    blocks (render-inputs tick)
                    invalid (when (= 2 tick)
                              (let [a (fail-covered evaluate-a baseline options blocks)
                                    b (fail-covered evaluate-b candidate options blocks)]
                                (when-not (and (= :afterglow.render.frame-reference/invalid-frame (:type a))
                                               (= :afterglow.render.frame/invalid-frame (:type b))
                                               (= (assoc a :type (:type b)) b
                                                  (assoc b :attribute :red :row 0 :value 1.5 :effect-source :covered-revision)))
                                  (throw (ex-info "Hidden input fault parity failed" {:a a :b b})))
                                b))
                    trace (volatile! [])
                    ordinary coverage/plan
                    reference (evaluate-a baseline blocks options)
                    tested (with-redefs [coverage/plan (fn [blocks]
                                                       (let [planned (ordinary blocks)]
                                                         (vreset! trace (mapv marked-fields planned))
                                                         planned))]
                             (evaluate-b candidate blocks options))
                    _ (when-not (equal-frame? reference tested)
                        (throw (ex-info "Unmatched whole render-stage frames" {:frame tick})))
                    chosen (if a? reference tested)]
                (save-packets! output (:universes chosen))
                (recur (inc tick) (:compact reference)
                       (conj results {:frame tick
                                      :marked @trace
                                      :movers (frame/project-compact (:compact chosen) (range pixels (+ pixels movers)))
                                      :fault invalid})))))]
      (spit (str base ".json")
            (json/write-str {:pixels pixels :positions (mapv :position fixtures) :frames records})))))

(write-replay (str root "/stage-reference-overlap") true)
(write-replay (str root "/stage-candidate-overlap") false)
