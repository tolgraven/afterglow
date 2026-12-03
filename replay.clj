(require '[afterglow.control.codecs.push-3 :as codec]
         '[afterglow.control.devices.push-3 :as push]
         '[afterglow.control.devices.session :as session]
         '[clojure.data.json :as json]
         '[clojure.java.io :as io]
         '[tolglow.demo :as demo]
         '[tolglow.show :as show]
         '[tolglow.show.push-scene :as scene]
         '[tolglow.studio.parameter-precision :as precision]
         '[tolglow.waveforms :as waveforms])

;; The pre-existing Naut replay's synthetic User Mode addresses. The buttons
;; omitted here are unused by this replay. The site operator still needs to
;; record equivalent physical MIDI on the Push 3 User port.
(def controls [{:id :spare :position 0 :param :spare}
               {:id :left-z :position 1 :param :offset :component 2 :step 0.125}
               {:id :middle-y :position 4 :param :offset :component 1 :step 0.125}
               {:id :level :position 6 :param :level :step 0.125}
               {:id :right-z :position 7 :param :offset :component 2 :step 0.125}])

(def samples
  (into [{:kind :pad :id [0 0] :bytes [0x90 36 127]}]
        (mapcat (fn [{:keys [id position]}]
                  [{:kind :encoder-touch :id id :bytes [0x90 position 127]}
                   (cond-> {:kind :encoder :id id :bytes [0xb0 (+ 71 position) 1]}
                     (not= :spare id) (assoc :slot position))]))
        controls))

(defn send! [receive kind position]
  (@receive (case kind
              :touch [0x90 position 127]
              :lift [0x80 position 0]
              :clockwise [0xb0 (+ 71 position) 1]
              :counterclockwise [0xb0 (+ 71 position) 127])))

(defn fixture []
  (let [m (demo/model)
        fillers (mapv #(keyword (str "preview-" %)) (range 7))
        scalar {:type :number :default 0.5 :bounds [0 1]}]
    (-> m
        (update-in [:registry :effects :ember :params] into (zipmap fillers (repeat scalar)))
        (assoc-in [:registry :effects :ember :params :spare] scalar)
        (assoc-in [:registry :effects :ember :params :level :name] "Level")
        (assoc-in [:registry :effects :ember :params :offset]
                  {:name "Offset" :type :vector :size 3 :default [0.25 0.5 0.75] :bounds [0 1]})
        (assoc-in [:registry :effects :ember :param-order] (into [:spare] (concat fillers [:level :offset :tint]))))))

(def states
  [{:label "untouched" :actions [] :slots [] :offset [0.25 0.5 0.75] :level 0.7}
   {:label "first-z" :actions [[:touch 1] [:clockwise 1]] :slots [1] :offset [0.25 0.5 0.875] :level 0.7}
   {:label "three-touches" :actions [[:touch 4] [:clockwise 4] [:touch 7] [:counterclockwise 7]]
    :slots [1 4 7] :offset [0.25 0.625 0.75] :level 0.7}
   {:label "one-lift" :actions [[:lift 1] [:touch 6] [:clockwise 6]] :slots [4 6 7] :offset [0.25 0.625 0.75] :level 0.825}
   {:label "released" :actions [[:lift 4] [:lift 6] [:lift 7]] :slots [] :offset [0.25 0.625 0.75] :level 0.825}])

(defn replay! [layout bindings check-slots?]
  (let [runtime (show/create-runtime {:model (fixture) :workspace-options nil :workers 1 :recovery false})
        time (atom 0)
        receive (atom nil)
        current (atom nil)
        midi (atom [])
        waveform-cache (waveforms/create-cache)
        precision-cache (atom nil)
        scene-cache (scene/create-cache)
        tick! #(show/tick! runtime (swap! time + 50))
        device (push/connect!
                 {:session-id "virtual-midi-slot-replay" :user-mode? true :expression-mode :poly-aftertouch
                  :layout layout :encoder-bindings bindings
                  :display {:device :push-3 :input :view :open! (constantly :headless)
                            :render! (fn [_ view] (reset! current view)) :close! (fn [_])}
                  :midi {:open! #(do (reset! receive %) :virtual) :close! (fn [_] (reset! receive nil))
                         :send! (fn [_ messages] (swap! midi into messages))}
                  :model! #(:model @(:state runtime)) :now-ms! #(get-in @(:state runtime) [:model :time-ms])
                  :dispatch! (fn [command]
                               (let [result (show/submit! runtime command)]
                                 (tick!)
                                 (deref result 1500 {:status :timeout})))})]
    (try
      (@receive [0x90 36 127])
      (let [results
            (mapv (fn [{:keys [label actions slots offset level]}]
                    (doseq [[kind position] actions] (send! receive kind position))
                    (tick!)
                    (session/refresh! device)
                    (let [snapshot (assoc @(:state runtime) :runtime-id (:id runtime))
                          model (:model snapshot)
                          view @current
                          values (get-in model [:instances (:instance-id view) :params])
                          touched (mapv :encoder (:touched-parameters view))
                          parameters (->> (waveforms/project-display waveform-cache snapshot (assoc view :display-mode :parameters) nil)
                                          (precision/push-view precision-cache model))
                          room (merge view (scene/project-display scene-cache snapshot
                                                                   (assoc view :display-mode :simulator :runtime-id (:id runtime)))
                                      (precision/push-view precision-cache model (waveforms/project-room-display snapshot view))
                                      {:room-parameter-overlay? true})]
                      (assert (:instance-id view) (pr-str view))
                      (when check-slots?
                        (assert (= slots (vec (sort touched))) (pr-str [label touched]))
                        (assert (= offset (:offset values)) (pr-str [label (:offset values)]))
                        (assert (< (abs (- level (:level values))) 1e-9) (pr-str [label (:level values)]))
                        (assert (= [nil :offset nil nil :offset nil :level :offset] (mapv :param (:parameters parameters))))
                        (assert (= (mapv nil? (:parameters parameters)) (mapv nil? (:parameters room)))))
                      {:state label :serial-actions actions :touched-slots touched :offset (:offset values)
                       :level (:level values) :parameters parameters :room room}))
                  (if check-slots? states (take 1 states)))]
        (assert (empty? @midi) (pr-str @midi))
        (assert (empty? (:errors (session/snapshot device))) (pr-str (session/snapshot device)))
        results)
      (finally (session/close! device) (show/stop! runtime)))))

(defn await! [label pred]
  (let [deadline (+ (System/nanoTime) 2000000000)]
    (loop []
      (when-not (pred)
        (assert (< (System/nanoTime) deadline) label)
        (Thread/sleep 2)
        (recur)))))

(defn owner-admission-replay! [layout bindings]
  (let [runtime (show/create-runtime {:model (fixture) :workspace-options nil :workers 1 :recovery false})
        receive (atom nil)
        millis (atom 0)
        workers (atom [])
        queue (:queue runtime)
        tick! #(show/tick! runtime (swap! millis + 50))
        send-in-thread! (fn [packet]
                          (let [worker (doto (Thread. (fn [] (@receive packet)) "virtual-push-3-detent")
                                         (.setDaemon true) (.start))]
                            (swap! workers conj worker)
                            worker))]
    (try
      (let [device (show/connect-device! runtime :push-3
                     {:session-id "owner-admission-177" :user-mode? true :expression-mode :poly-aftertouch
                      :layout layout :encoder-bindings bindings :schedule! (fn [_] (fn []))
                      :midi {:open! #(do (reset! receive %) :virtual) :close! (fn [_] (reset! receive nil))
                             :send! (fn [_ _] (throw (ex-info "Unexpected hardware message" {})))}})]
        (let [launch (send-in-thread! [0x90 36 127])]
          (await! "The cue launch did not enter the owner queue" #(= 1 (.size queue)))
          (tick!)
          (.join launch 1500)
          (assert (not (.isAlive launch))))
        (@receive [0x90 4 127])
        (@receive [0x90 1 127])
        (let [id (-> (session/snapshot device) :local :selected-instance)
              offset #(get-in @(:state runtime) [:model :instances id :params :offset])
              pair! (fn [first-cc second-cc]
                      (let [before (offset)
                            first-turn (send-in-thread! [0xb0 first-cc 1])
                            _ (await! "The first detent did not enter the owner queue" #(= 1 (.size queue)))
                            second-turn (send-in-thread! [0xb0 second-cc 1])]
                        ;; Both transport callbacks have arrived before the tick. The second
                        ;; must still be waiting on the session's lock with no stale write queued.
                        (await! "The second detent did not wait on session ownership"
                                #(= java.lang.Thread$State/BLOCKED (.getState second-turn)))
                        (assert (= 1 (.size queue)))
                        (assert (= before (offset)))
                        (tick!)
                        (await! "The second detent did not enter after the first receipt" #(= 1 (.size queue)))
                        (let [after-first (offset)]
                          (tick!)
                          (doseq [worker [first-turn second-turn]]
                            (.join worker 1500)
                            (assert (not (.isAlive worker))))
                          {:before before :after-first after-first :after-both (offset)
                           :queued-before-first-tick 1 :second-callback-blocked-before-first-tick true})))
              cross-axis (pair! 75 72)
              same-axis (pair! 75 75)]
          (assert (= [0.25 0.625 0.75] (:after-first cross-axis)))
          (assert (= [0.25 0.625 0.875] (:after-both cross-axis)))
          (assert (= [0.25 0.75 0.875] (:after-first same-axis)))
          (assert (= [0.25 0.875 0.875] (:after-both same-axis)))
          (assert (empty? (:errors (session/snapshot device))))
          (@receive [0x80 4 0])
          (@receive [0x80 1 0])
          {:cross-axis cross-axis :same-axis same-axis}))
      (finally
        (show/stop! runtime)
        (doseq [worker @workers] (.join worker 1500))))))

(let [layout (reduce codec/capture {} samples)
      bindings (into {} (map (juxt :id #(select-keys % [:param :component :step]))) controls)
      legacy (first (replay! (dissoc layout :encoder-slots) (update-vals bindings #(dissoc % :component)) false))
      out (io/file (first *command-line-args*))]
  (assert (= [:spare :preview-0 :preview-1 :preview-2 :preview-3 :preview-4 :preview-5 :preview-6]
             (mapv :param (get-in legacy [:parameters :parameters]))))
  (spit (io/file out "captured-layout.edn") (pr-str layout))
  (spit (io/file out "replay.json") (json/write-str {:legacy legacy :states (replay! layout bindings true)
                                                    :owner-admission (owner-admission-replay! layout bindings)}))
  (println "Verified five paired display states, the legacy bank and serialized detents.")
  (shutdown-agents))
