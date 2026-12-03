(require '[afterglow.control.devices.push-3 :as push]
         '[afterglow.control.devices.push-3-test :as fixture]
         '[afterglow.control.devices.session :as session]
         '[clojure.data.json :as json]
         '[clojure.test :as test])
(defn replay []
  ;; Use the archived virtual MIDI device's exact layout and model, without a display sink.
  (let [{:keys [show log receive device]} (fixture/harness (#'fixture/compound-options :mpe))
        frame #(push/control-view (:local (session/snapshot device)) @show)
        sample (fn [id] {:stored (get-in @show [:instances id :params :gradient])
                         :draft (get-in (frame) [:pad-overlay :value])
                         :operations (mapv :op @log)})]
    (try
      (#'fixture/add-compound-params show)
      (swap! show update-in [:pages :main :cells] assoc [5 7] :held [2 7] :latched)
      (session/open! device)
      (@receive [0x93 42 100])
      (let [id (:selected-instance (frame))
            stages [[:encoder-down [[0x96 9 127]]]
                    [:two-pads [[0x91 40 100] [0x92 41 96]]]
                    [:first-finger [[0x82 40 0] [0xe1 127 127] [0xb1 74 32]]]
                    [:second-finger [[0xe2 0 0] [0xb2 74 95]]]
                    [:release-first [[0x81 40 0] [0xe1 0 0]]]
                    [:commit [[0x96 9 0]]]
                    [:release-tail [[0xb2 74 36] [0x92 41 0] [0x96 9 0]]]
                    [:back-to-grid [[0x91 41 96]]]]
            events (into (array-map)
                         (for [[label packets] stages]
                           (do (run! @receive packets) [label (assoc (sample id) :midi packets)])))
            stops #(get-in events [% :draft])]
        (assert (= [0.0 1.0] (mapv :position (stops :two-pads))))
        (assert (= (second (stops :two-pads)) (second (stops :first-finger))))
        (assert (not= (first (stops :two-pads)) (first (stops :first-finger))))
        (assert (= (first (stops :first-finger)) (first (stops :second-finger))))
        (assert (not= (second (stops :first-finger)) (second (stops :second-finger))))
        (assert (= (stops :second-finger) (stops :release-first) (get-in events [:commit :stored])))
        (assert (= (get-in events [:encoder-down :stored]) (get-in events [:release-first :stored])))
        (assert (= [:cue/launch :param/set] (get-in events [:release-tail :operations])))
        (assert (= [:cue/launch :param/set :cue/launch] (get-in events [:back-to-grid :operations])))
        (assert (empty? (:errors (session/snapshot device))))
        {:display-sink-installed false :stages events})
      (finally (session/close! device)))))
(let [results (binding [test/*report-counters* (ref test/*initial-report-counters*)]
                (test/test-vars [#'fixture/synthetic-mpe-replay-commits-two-independent-stops-once
                                 #'fixture/synthetic-poly-fallback-retains-drafts-for-simultaneous-touches])
                @test/*report-counters*)]
  (assert (and (= 2 (:test results)) (zero? (+ (:fail results) (:error results)))))
  (spit (first *command-line-args*) (json/write-str (assoc (replay) :stock-tests results))))
