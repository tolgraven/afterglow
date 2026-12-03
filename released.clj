(require '[afterglow.control.params :as params]
         '[clojure.data.json :as json]
         '[tolglow.controllers.push-variations :as variations])
(let [schema {:gradient {:type :gradient :default [{:position 0.0 :color [0.2 0.3 0.4]}]}
              :tint {:type :color :default [1 0 0]}
              :xyz {:type :vector :size 3 :bounds [0 8] :default [0 1 2]}
              :ratio {:type :number :unit :beats :bounds [0.125 8] :default 1}}
      cue-id :wash
      model {:instances {"live" {:phase :running :cue-id cue-id :effect-version 1
                                 :definition {:params schema} :params (update-vals schema :default)}}
             :registry {:cues {cue-id {:id cue-id :version 1}}}}
      cells (vec (for [y (range 8) x (range 8)] [x y]))
      open (:open-encoder variations/push-3-pad-overlay)
      results (update-vals (zipmap (keys schema) (keys schema))
                           (fn [k] (let [spec (schema k)]
                                     {:accepted (boolean (params/valid-value? spec (:default spec)))
                                      :layout (:layout (open model "live" k cells))})))]
  (assert (every? :accepted (vals results)))
  (assert (= [:xyz-pads :beat-ratios nil nil] (mapv #(get-in results [% :layout]) [:xyz :ratio :gradient :tint])))
  (spit (first *command-line-args*) (json/write-str results)))
