(require '[clojure.test :as test]
         '[clojure.java.io :as io]
         '[tolglow.show :as show]
         '[tolglow.studio.modulation-host-test :as regression])

(let [packets (atom [])
      receipts (atom [])
      trace (atom [])
      connect! show/connect-device!
      tick! show/tick!
      submit! show/submit!]
  (with-redefs [show/connect-device!
                (fn [runtime kind options]
                  (connect! runtime kind
                            (update-in options [:midi :open!]
                                       (fn [open!]
                                         (fn [callback]
                                           (open! (fn [bytes]
                                                    (swap! packets conj (vec bytes))
                                                    (callback bytes))))))))
                show/submit!
                (fn
                  ([runtime command] (submit! runtime command))
                  ([runtime kind command authority]
                   (let [receipt (submit! runtime kind command authority)]
                     (swap! receipts conj [command authority receipt])
                     receipt)))
                show/tick!
                (fn
                  ([runtime] (tick! runtime))
                  ([runtime time]
                   (tick! runtime time nil)
                   (let [model (:model @(:state runtime))
                         instance (first (vals (:instances model)))
                         history (get-in model [:control :edit-history])]
                     (when (and (#{160 170} time) (first *command-line-args*))
                       (let [projection (:operator-history (show/snapshot runtime))
                             sanitized (assoc-in projection [:identity 0] "virtual-push-205")]
                         (spit (io/file (first *command-line-args*) (str "projection-" time ".edn"))
                               (pr-str sanitized))))
                     (swap! trace conj {:time-ms time
                                        :midi-packets (first (reset-vals! packets []))
                                        :x-y-z (get-in instance [:params :offset])
                                        :open-components (sort (map peek (keys (:open history))))
                                        :cursor (:cursor history)
                                        :receipts (mapv (fn [[command authority receipt]]
                                                          (merge (select-keys command [:op :component :sequence :last-sequence])
                                                                 {:trusted-operator? (some? (:operator-id authority))}
                                                                 (select-keys (deref receipt 0 {}) [:status :code :discarded])))
                                                        (first (reset-vals! receipts [])))})))
                  ([runtime time output] (tick! runtime time output)))]
    (binding [test/*report-counters* (ref test/*initial-report-counters*)]
      (test/test-vars [#'regression/captured-compound-push-3-releases-through-the-durable-owner-queue])
      (doseq [entry @trace] (prn entry))
      (prn @test/*report-counters*)
      (shutdown-agents)
      (System/exit (if (test/successful? @test/*report-counters*) 0 1)))))
