(require '[afterglow.spatial.geometry :as geometry]
         '[afterglow.spatial.shape :as shape]
         '[tolglow.bench-show :as bench]
         '[tolglow.perf.weighted-live.scene :as scene]
         '[tolglow.perf.weighted-venue :as venue]
         '[tolglow.show :as show]
         '[clojure.test :as test])
(import '[java.security MessageDigest]
        '[java.util Arrays HexFormat Random])

(defn check! [condition context]
  (when-not condition
    (throw (ex-info "Sphere test differs from the original predicate" context))))

(defn original [rig volume]
  (let [{:keys [inside? bounds]} (shape/prepare volume)]
    (into #{} (keep (fn [[id point]] (when (inside? point) id)))
          (geometry/candidates rig bounds))))

(defn sphere [position radius]
  {:shape :sphere :position position :radius radius})

(defn edge!
  []
  (let [rng (Random. 387)
        private-predicate (requiring-resolve 'afterglow.spatial.geometry/sphere-membership)
        samples (volatile! 0)
        fallbacks (volatile! 0)
        radii [0.0 Double/MIN_VALUE Double/MIN_NORMAL 1.0e-101 1.0e-100 1.0e-10
               0.125 1.0 4.7 12.0 1.0e10 1.0e90 1.0e100 1.0e101 1.0e200]
        centers [[0.0 -0.0 0.0] [3.125 -4.25 14.5] [1 2 3] [1.0e200 -1.0e200 0.0]]]
    (doseq [r radii center centers]
      (let [volume (cond-> (sphere center r)
                     (zero? (.nextInt rng 2)) (assoc :scale [1 1 1] :translation [0 0 0]))
            inside? (:inside? (shape/prepare volume))
            choose (private-predicate volume
                      (fn [point] (vswap! fallbacks inc) (inside? point)))
            offsets (let [near-r [r (Math/nextUp (double r)) (Math/nextDown (double r))]]
                      (concat (for [d near-r axis (range 3) sign [-1.0 1.0]]
                                (assoc [0.0 0.0 0.0] axis (* d sign)))
                              (for [i (range 200)]
                                (let [xyz (repeatedly 3 #(- (.nextDouble rng) 0.5))
                                      length (geometry/length3 xyz)
                                      multiplier (if (even? i) (* 2.0 (.nextDouble rng))
                                                     (Math/nextAfter 1.0 (if (zero? (mod i 3)) 0.0 2.0)))]
                                  (mapv #(* r multiplier (/ % length)) xyz)))))]
        (doseq [point (concat (map #(mapv + center %) offsets)
                              [[1 2 3] [1M 2M 3M] [1/2 1/3 1/5] [1.0e250 0.0 -1.0e250]])]
          (check! (= (inside? point) (choose point)) {:volume volume :point point})
          (vswap! samples inc))))
    (let [fixtures (mapv (fn [i p] {:id (str i) :position p}) (range)
                         [[0 0 0] [0.0 0.0 0.0] [1.0 0.0 0.0] [1M 0M 0M]
                          [3/4 -1/2 0] [0.0 1.0 0.0] [0.0 (Math/nextUp 1.0) 0.0]
                          [0.0 0.0 1.0] [0.0 0.0 (Math/nextDown 1.0)]])
          rig (geometry/prepare-rig fixtures)
          volume (sphere [0.0 0.0 0.0] 1.0)
          volumes [volume (assoc volume :scale [3.0 0.5 2.0]) (assoc volume :translation [0.0 0.0 0.5])
                   (assoc volume :radius 0.0) (assoc volume :radius 1) (assoc volume :radius 1M)
                   (assoc volume :shape :ball)
                   {:shape :difference :parts [volume (assoc volume :radius 0.25)]}]]
      (doseq [v volumes]
        (check! (= (original rig v) (geometry/fixtures-in rig v)) {:volume v :case :rig}))
      {:points @samples :fallbacks @fallbacks :mixed-rig-cases (count volumes)})))

(defn runtime [model]
  (let [sink (bench/capture-sink)
        clock (volatile! 0.0)
        events (volatile! [])
        rt (show/create-runtime {:model model :workers 2 :workspace-options nil :recovery false
                                 :worker-timeout-ms 10000 :sink sink :independent-output? false
                                 :spatial-sampling {:workers 1} :physical-now-ms #(deref clock)})]
    (show/attach-observer! rt :parity
      (fn [] {:tracing? (constantly false)
              :events! (fn [_ e _ _] (vreset! events (filterv #(= "spatial" (namespace (:type %))) e)))
              :frame! (fn [_]) :close! (fn [])}))
    {:runtime rt :sink sink :clock clock :events events}))

(defn replay-frame! [{:keys [runtime sink clock events]} ids frame repatch?]
  (let [move (fn [i id volume]
               (show/submit! runtime {:op :param/set :param :position :instance-id id
                                      :command-id (str "move-" frame "-" i) :value (:position volume)}))
        receipts (mapv move (range) ids (venue/volumes 4 scene/selection (/ frame 20.0)))
        patch (when repatch?
                (show/submit! runtime :rig (update-in (get-in @(:state runtime) [:model :rig])
                                                       [:fixtures 0 :position 2] + 0.125)))
        result (bench/projected-host-step! runtime sink clock [] frame)
        state @(:state runtime)]
    (check! (and (every? #(= :accepted (:status @%)) (cond-> receipts patch (conj patch)))
                 (empty? (filter :fault (vals (get-in result [:model :instances]))))
                 (= 158 (count (:packets result)))
                 (some? (get-in state [:output :compact])))
            {:frame frame :phase :commands :patch (some-> patch deref)})
    (let [volumes (mapv val (sort-by key (get-in state [:spatial-cache :settings :volumes])))
          predicate (requiring-resolve 'afterglow.spatial.geometry/sphere-membership)
          fallback (constantly nil)]
      (check! (and (= 4 (count volumes))
                   (every? #(not (identical? fallback (predicate % fallback))) volumes))
              {:frame frame :phase :ordinary-sphere-reader :volumes (vec volumes)})
      (assoc result :events @events :compact (get-in state [:output :compact])
             :volumes volumes :prepared-rig (get-in state [:spatial-cache :rig])))))

(defn assert-compact! [a b frame]
  (check! (= (dissoc a :fields) (dissoc b :fields)) {:frame frame :part :compact-metadata})
  (check! (= (set (keys (:fields a))) (set (keys (:fields b))))
          {:frame frame :part :compact-field-names})
  (reduce-kv
    (fn [bytes attr field]
      (let [other (get-in b [:fields attr])
            ^doubles av (:values field)
            ^doubles bv (:values other)
            ^booleans valid (:valid field)]
        (check! (and (= (dissoc field :values :valid) (dissoc other :values :valid))
                     (Arrays/equals valid ^booleans (:valid other))
                     (= (alength av) (alength bv)))
                {:frame frame :part attr :component :meta-and-valid-mask})
        (dotimes [i (alength av)]
          (when-not (= (Double/doubleToRawLongBits (aget av i))
                       (Double/doubleToRawLongBits (aget bv i)))
            (throw (ex-info "Compact value bits differ" {:frame frame :attribute attr :row i}))))
        (+ bytes (* 8 (alength av)) (alength valid))))
    0 (:fields a)))

(defn replay! []
  (let [{:keys [model volume-ids]} (with-redefs [geometry/fixtures-in original] (scene/build 20000))
        candidate (runtime model)
        baseline (runtime model)
        packet-hash (MessageDigest/getInstance "SHA-256")]
    (try
      (let [matched (loop [i 0 packet-count 0 compact-count 0 event-count 0 previous nil frozen []]
                      (if (= i 16)
                        {:frames i :packets packet-count :compact-value-and-validity-bytes compact-count
                         :ordered-spatial-events event-count :frozen-volumes frozen
                         :packet-sha256 (.formatHex (HexFormat/of) (.digest packet-hash))}
                        (let [edit? (= i 8)
                              a (with-redefs [geometry/fixtures-in original]
                                  (replay-frame! baseline volume-ids i edit?))
                              b (replay-frame! candidate volume-ids i edit?)]
                          (bench/check! a b)
                          (check! (= (:events a) (:events b)) {:frame i :part :ordered-spatial-events})
                          (check! (= (:volumes a) (:volumes b)) {:frame i :part :admitted-volumes})
                          (when previous
                            (check! (= edit? (not (identical? previous (:prepared-rig b))))
                                    {:frame i :part :rig-rebuild}))
                          (doseq [^bytes packet (:packets a)] (.update packet-hash packet))
                          (recur (inc i) (+ packet-count (count (:packets a)))
                                 (+ compact-count (assert-compact! (:compact a) (:compact b) i))
                                 (+ event-count (count (:events a))) (:prepared-rig b)
                                 (cond-> frozen (contains? #{0 2 4 6} i) (conj (:volumes a)))))))]
        (check! (pos? (:ordered-spatial-events matched)) {:part :events-really-exercised})
        matched)
      (finally
        (show/stop! (:runtime baseline))
        (show/stop! (:runtime candidate))))))

(defn fixture-count! [volumes output]
  (let [fixtures (get-in (venue/venue 20000) [:model :rig :fixtures])
        rig (geometry/prepare-rig fixtures)
        predicate (requiring-resolve 'afterglow.spatial.geometry/sphere-membership)]
    (spit output
          (pr-str {:fixtures (mapv #(select-keys % [:id :position]) fixtures) :volumes volumes}))
    (reduce (fn [counts volume]
              (let [{:keys [inside? bounds]} (shape/prepare volume)
                    fallback (volatile! 0)
                    choose (predicate volume (fn [p] (vswap! fallback inc) (inside? p)))
                    rows (geometry/candidates rig bounds)]
                (doseq [[_ point] rows]
                  (check! (= (inside? point) (choose point)) {:volume volume :point point}))
                (-> counts
                    (update :queries inc)
                    (update :queried-origins + (count rows))
                    (update :original-predicate-calls + @fallback))))
            {:queries 0 :queried-origins 0 :original-predicate-calls 0} (mapcat identity volumes))))

(let [[output origins-output] *command-line-args*]
  (try
    (let [geometry (edge!)
          replay (replay!)
          counts (fixture-count! (:frozen-volumes replay) origins-output)
          result {:geometry geometry :call-counts counts :weighted-show (dissoc replay :frozen-volumes)}]
      (spit output (pr-str result))
      (prn result)
      (require 'afterglow.spatial-test 'afterglow.spatial-field-test 'afterglow.spatial.beam-test 'afterglow.render.hdr-test)
      (let [{:keys [fail error] :as tests}
            (test/run-tests 'afterglow.spatial-test 'afterglow.spatial-field-test 'afterglow.spatial.beam-test 'afterglow.render.hdr-test)]
        (spit output (pr-str (assoc result :focused tests)))
        (check! (zero? (+ fail error)) tests)))
    (catch Throwable failure (.printStackTrace failure) (throw failure))
    (finally (shutdown-agents))))
