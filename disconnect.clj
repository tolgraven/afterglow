(require '[tolglow.demo :as demo] '[tolglow.show :as show])

(with-redefs [show/device-command-wait-ms 0]
  (let [receive (atom nil)
        packets (atom [])
        model (assoc-in (demo/model) [:registry :effects :ember :params :offset]
                        {:type :vector :size 3 :bounds [0 1] :default [0.25 0.5 0.75]})
        runtime (show/create-runtime {:model model :workspace-options nil :workers 1 :recovery false})
        send! (fn [time bytes] (swap! packets conj bytes) (@receive bytes) (show/tick! runtime time))]
    (try
      (let [launch (show/submit! runtime {:op :cue/launch :cue-id :ember})
            _ (show/tick! runtime 90)
            id (:instance-id @launch)
            values #(get-in @(:state runtime) [:model :instances id :params :offset])
            history #(get-in @(:state runtime) [:model :control :edit-history])]
        (show/connect-device! runtime :push-3
                              {:session-id "compound-disconnect" :user-mode? true :expression-mode :poly-aftertouch
                               :layout {:encoder-touches {:x {:channel 2 :note 9} :y {:channel 2 :note 10}}
                                        :encoders {:x {:channel 2 :controller 19} :y {:channel 2 :controller 20}}
                                        :encoder-slots {:x 0 :y 1}}
                               :encoder-bindings {:x {:param :offset :component 0 :step 0.125}
                                                  :y {:param :offset :component 1 :step 0.125}}
                               :schedule! (fn [_] (fn []))
                               :display {:device :push-3 :input :view :open! (constantly :memory)
                                         :render! (fn [_ _]) :close! (fn [_])}
                               :midi {:open! (fn [callback] (reset! receive callback) :capture)
                                      :send! (fn [_ _] (throw (ex-info "Unexpected MIDI output" {})))
                                      :close! (fn [_])}})
        (send! 100 [0x92 10 127])
        (send! 110 [0xb0 57 127])
        (send! 120 [0x92 9 127])
        (send! 130 [0xb2 19 1])
        (send! 140 [0xb2 20 1])
        (let [before (values)]
          (assert (= [0.375 0.625 0.75] before))
          (show/disconnect-device! runtime "compound-disconnect")
          (let [terminals (sort-by (comp :component :payload) (vals @(:push-gesture-ends runtime)))
                commands (mapv #(select-keys (:payload %) [:op :component]) terminals)]
            (assert (= [{:component 0 :op :gesture/cancel} {:component 1 :op :gesture/end}] commands))
            (show/tick! runtime 150)
            (let [statuses (mapv #(get @(:reply %) :status) terminals)]
              (assert (= [:accepted :accepted] statuses))
              (assert (= [0.25 0.625 0.75] (values)))
              (assert (empty? (:open (history))))
              (assert (= 1 (:cursor (history))))
              (prn {:midi @packets :before-disconnect before :terminals commands :receipts statuses
                    :after-disconnect (values) :open (:open (history)) :cursor (:cursor (history))})))))
      (finally (show/stop! runtime)))))
(shutdown-agents)
