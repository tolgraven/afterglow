(ns afterglow.control.devices.push-3-test
  (:require [afterglow.control.encoder-feel :as feel]
            [clojure.test :refer [deftest is testing]]
            [afterglow.control.model :as model]
            [afterglow.control.params :as params]
            [afterglow.control.pages :as pages]
            [afterglow.control.display :as presentation]
            [afterglow.control.devices.push-3 :as push]
            [afterglow.control.devices.repl :as devices]
            [afterglow.control.devices.transports :as transports]
            [afterglow.control.devices.session :as session]))

(def layout
  {:pads {[0 0] {:channel 3 :note 12} [1 0] {:channel 3 :note 13}}
   :encoder-touches {:level {:channel 2 :note 9}}
   :encoders {:level {:channel 2 :controller 19} :master {:channel 2 :controller 20}}
   :buttons {:blackout {:channel 4 :controller 22} :right {:channel 4 :controller 23}}
   :touch-strip {:channel 5} :mono-pressure {:channel 3}})

(def options {:layout layout :user-mode? true :expression-mode :poly-aftertouch
              :encoder-bindings {:level {:param :level} :master {:target :master}}
              :button-bindings {:blackout :blackout :right :page-right}
              :pressure-param :level :touch-strip-param :count})

(defn initial-model []
  (model/new-show
    {:registry {:effects {:wash {:id :wash :version 1
                                 :params {:level {:type :number :default 0.5 :bounds [0 1]}
                                          :count {:type :integer :default 5 :bounds [0 10]}}}}
                :cues {:held {:id :held :version 1 :effect-id :wash :held true}
                       :latched {:id :latched :version 1 :effect-id :wash}}}
     :pages {:main {:id :main :cells {[0 0] :held [1 0] :latched}}}}))

(defn harness [profile-options]
  (let [show (atom (initial-model)) log (atom []) receive (atom nil)
        device (session/create
                 {:session-id "push3-capture-test" :profile (push/profile (merge options profile-options))
                  :display (:display profile-options)
                  :model! #(deref show) :now-ms! (or (:now-ms! profile-options) (constantly 0))
                  :dispatch! (fn [command]
                               (let [result (model/apply-command @show command (:authority profile-options))]
                                 (swap! log conj command) (reset! show (:model result)) result))
                  :midi {:open! #(do (reset! receive %) :capture)
                         :send! (fn [_ _] (throw (ex-info "Push 3 must not emit unverified bytes" {})))
                         :close! (fn [_] (swap! log conj :closed))}})]
    {:show show :log log :receive receive :device device}))

(deftest actual-session-launches-and-edits-without-outbound-protocol
  (let [{:keys [show log receive device]} (harness {})]
    (try
      (is (= [] @log))
      (session/open! device)
      (@receive [0x93 12 127])
      (let [id (get-in (session/snapshot device) [:local :selected-instance])]
        (is (= :push-3 (get-in @show [:instances id :source :adapter])))
        (@receive [0xb2 19 10])
        (is (= 0.6 (get-in @show [:instances id :params :level])))
        (@receive [0xb2 19 127])
        (is (= 0.59 (get-in @show [:instances id :params :level])))
        (@receive [0xa3 12 127])
        (is (= 1.0 (get-in @show [:instances id :params :level])))
        (@receive [0xe5 127 127])
        (is (= 10 (get-in @show [:instances id :params :count])))
        (@receive [0x92 9 127])
        (is (= #{:level} (get-in (session/snapshot device) [:local :touches])))
        (@receive [0x82 9 0])
        (is (= #{} (get-in (session/snapshot device) [:local :touches])))
        (@receive [0x83 12 0])
        (is (= :releasing (get-in @show [:instances id :phase])))
        (is (= [] (:errors (session/snapshot device)))))
      (finally (session/close! device)))
    (is (= :closed (last @log)))))

(deftest without-a-display-the-encoders-follow-a-launch-made-elsewhere
  (let [{:keys [show receive device]} (harness {})]
    (try
      (session/open! device)
      (is (nil? (get-in (session/snapshot device) [:local :selected-instance])))
      (swap! show #(:model (model/apply-command % (merge (select-keys % [:show-id :epoch])
                                                          {:command-id "studio-launch" :time-ms 0 :source :studio
                                                           :op :cue/launch :cue-id :latched :launch {:mode :persistent}}))))
      (let [id (first (keys (:instances @show)))]
        (session/refresh! device)
        (is (= id (get-in (session/snapshot device) [:local :selected-instance])) "The new launch is selected")
        (is (= :latched (get-in (session/snapshot device) [:local :selected-cue])))
        (@receive [0xb2 19 10])
        (is (= 0.6 (get-in @show [:instances id :params :level])) "and the level encoder edits it")
        (let [before (:local @(:state device))]
          (session/refresh! device)
          (is (identical? before (:local @(:state device))) "An unchanged selection leaves the state alone")))
      (is (= [] (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest button-and-pad-presses-are-edges-not-repeat-triggers
  (let [{:keys [show receive device]} (harness {})]
    (try
      (session/open! device)
      (doseq [_ (range 3)] (@receive [0x93 13 127]))
      (is (= 1 (count (:instances @show))))
      (is (= :running (:phase (first (vals (:instances @show))))))
      (@receive [0x83 13 0]) (@receive [0x93 13 127])
      (is (= :releasing (:phase (first (vals (:instances @show))))))
      (doseq [_ (range 3)] (@receive [0xb4 22 127]))
      (is (true? (:blackout? @show)))
      (@receive [0xb4 22 0]) (@receive [0xb4 22 127])
      (is (false? (:blackout? @show)))
      (@receive [0xb4 23 127]) (@receive [0xb4 23 127])
      (is (= [8 0] (get-in (session/snapshot device) [:local :origin])))
      (finally (session/close! device)))))

(deftest poly-pressure-is-owned-by-each-held-pad
  (let [{:keys [show receive device]} (harness {:launch-mode :held})]
    (try
      (session/open! device)
      (@receive [0x93 12 127])
      (let [a (get-in (session/snapshot device) [:local :selected-instance])]
        (@receive [0x93 13 127])
        (let [b (get-in (session/snapshot device) [:local :selected-instance])]
          (@receive [0xa3 12 0])
          (is (= 0.0 (get-in @show [:instances a :params :level])))
          (is (= 0.5 (get-in @show [:instances b :params :level])))
          (@receive [0x83 12 0])
          (is (= :releasing (get-in @show [:instances a :phase])))
          (is (= :running (get-in @show [:instances b :phase])))
          (session/suspend! device)
          (is (= :releasing (get-in @show [:instances b :phase])))))
      (finally (session/close! device)))))

(deftest delayed-launch-ack-cannot-reassign-a-repressed-pad
  (let [profile (push/profile options) show (initial-model)
        event ((:decode profile) [0x93 12 127])
        press ((:input profile) (:initial-state profile) event show {:command-id "a"})
        release ((:input profile) (:state press) (assoc event :pressed? false) show {:command-id "release"})
        next-press ((:input profile) (:state release) event show {:command-id "b"})
        late ((:ack profile) (:state next-press) (first (:commands press)) {:status :accepted :instance-id "old"})]
    (is (nil? (get-in late [:state :selected-instance])))
    (is (nil? (get-in late [:state :pads [3 12] :instance-id])))
    (is (= [{:command-id "release" :op :instance/end :instance-id "old"}] (:commands late)))
    (is (= "b" (get-in late [:state :pads [3 12] :gesture-id])))))

(deftest restart-and-old-callback-cannot-release-new-instances
  (let [{:keys [show receive device]} (harness {})]
    (try
      (session/open! device)
      (let [old @receive]
        (old [0x93 12 127])
        (reset! show (model/new-show (assoc (dissoc @show :control) :epoch 1 :instances {})))
        (session/refresh! device)
        (is (= {} (get-in (session/snapshot device) [:local :holds])))
        (old [0x83 12 0])
        (is (= {} (:instances @show)))
        (session/reconnect! device)
        (old [0x93 12 127])
        (is (= {} (:instances @show)))
        (@receive [0x93 12 127])
        (is (= 1 (count (:instances @show)))))
      (finally (session/close! device)))))

(deftest unsupported-modes-and-implicit-mappings-are-rejected
  (doseq [override [{:user-mode? false} {:expression-mode :mpe} {:layout {}}
                    {:encoder-bindings {:unknown {:param :level}}}
                    {:encoder-bindings {:level {:param :level :step -1}}}
                    {:button-bindings {:blackout :invented}}]]
    (is (thrown? clojure.lang.ExceptionInfo (push/profile (merge options override)))))
  (is (thrown? clojure.lang.ExceptionInfo (push/connect! (assoc options :display {})))))

(defn- overlay-options [display]
  {:layout (-> layout
               (assoc-in [:pads [0 1]] {:channel 3 :note 14})
               (assoc-in [:buttons :variation] {:channel 4 :controller 28}))
   :button-bindings {:variation :variation/cycle :right :page-right}
   :display display
   :pad-overlay {:project (fn [selection _ _]
                            {:view selection
                             :display {:layout (:layout selection)
                                       :cells [{:position [1 0]} {:position [7 7]}]}})
                 :input (fn [selection {:keys [action position]} _ {:keys [presented selected-instance]}]
                          (cond
                            (= :variation/cycle action)
                            {:state (case (:layout selection)
                                      :full (assoc selection :layout :rows)
                                      :rows nil
                                      (when selected-instance {:layout :full :instance-id selected-instance}))}
                            (and presented (= [1 0] position))
                            {:state selection
                             :commands [{:op :param/set :instance-id (:instance-id presented)
                                         :param :count :value 8}]}))}})

(deftest variation-overlay-honors-pad-ownership-and-display-receipts
  (doseq [[mode gesture?] [[:poly-aftertouch false] [:mono-aftertouch true]]]
    (let [frames (atom []) clock (atom 0)
          display {:presentation-receipts? true :open! (constantly :capture) :close! (fn [_])
                   :render! (fn [_ view] (swap! frames conj view))}
          {:keys [show log receive device]}
          (harness (merge (overlay-options display)
                          {:expression-mode mode :cue-gestures? gesture? :hold-ms 100
                           :now-ms! #(deref clock)}))
          cycle! (fn [] (@receive [0xb4 28 127]) (@receive [0xb4 28 0]))
          press! #(@receive [0x93 % 100])
          lift! #(@receive [0x93 % 0])
          pressure! #(if gesture? (@receive [0xd3 %]) (@receive [0xa3 12 %]))
          value #(get-in @show [:instances "0:1" :params %])]
      (testing (name mode)
        (try
          (session/open! device)
          (press! 12)
          (reset! clock 100)
          (session/refresh! device)
          (is (= :running (get-in @show [:instances "0:1" :phase])))
          (cycle!)
          (let [full (peek @frames)]
            (is (= {:layout :full :cells [{:position [1 0]}]} (:pad-overlay full)))
            (press! 13)
            (pressure! 127)
            (is (= 5 (value :count)))
            (is (= (if gesture? 0.5 1.0) (value :level)))
            (lift! 13)
            (pressure! 0)
            (is (zero? (value :level)))
            (cycle!)
            (presentation/presented! full)
            (press! 13)
            (lift! 13)
            (is (= 5 (value :count)))
            (let [rows (peek @frames)]
              (is (= :rows (get-in rows [:pad-overlay :layout])))
              (presentation/presented! (assoc rows :display-mode :pages))
              (press! 13)
              (lift! 13)
              (is (= 5 (value :count)))
              (presentation/presented! rows)
              (press! 13)
              (is (= 8 (value :count)))
              (cycle!)
              (let [live-view (peek @frames)
                    commands (count @log)]
                (is (nil? (:pad-overlay live-view)))
                (press! 13)
                (press! 14)
                (lift! 12)
                (is (= :instance/end (:op (last @log))))
                (is (= (inc commands) (count @log)))
                (is (= :releasing (get-in @show [:instances "0:1" :phase])))
                (presentation/presented! live-view)
                (press! 14)
                (lift! 14)
                (lift! 13)
                (is (= (inc commands) (count @log)))
                (press! 13)
                (lift! 13)
                (is (= [:held :latched] (mapv :cue-id (filter #(= :cue/launch (:op %)) @log)))))))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest variation-overlay-requires-receipts-and-dedicated-captures
  (let [config (merge options (overlay-options {:presentation-receipts? true}))]
    (doseq [invalid [(dissoc config :display)
                     (assoc config :expression-mode :mpe)
                     (assoc config :button-bindings {})
                     (assoc-in config [:layout :buttons :variation] {:channel 0 :controller 57})
                     (assoc-in config [:layout :buttons :variation] {:channel 0 :controller 49})]]
      (is (thrown? clojure.lang.ExceptionInfo (push/profile invalid))))))

(deftest encoder-overlay-keeps-the-opening-touch-and-captured-pad-owners
  (let [surface (atom nil)
        display {:presentation-receipts? true :open! (constantly :capture) :close! (fn [_])
                 :render! (fn [_ view] (reset! surface view))}
        config (-> (overlay-options display)
                   (assoc-in [:layout :encoder-touches :master] {:channel 2 :note 10})
                   (assoc-in [:pad-overlay :open-encoder]
                             (fn [_ id param positions]
                               (when (and (= :level param) (some #{[1 0]} positions))
                                 {:layout :from-touch :instance-id id}))))
        {:keys [show log receive device]} (harness config)
        press! #(@receive [0x93 % 100])
        lift! #(@receive [0x83 % 0])
        frame! #(presentation/presented! @surface)
        overlay #(get-in @surface [:pad-overlay :layout])]
    (try
      (session/open! device)
      (press! 12)
      (@receive [0x92 9 127])
      (is (= :from-touch (overlay)))
      (let [chooser @surface]
        (press! 13)
        (frame!)
        (press! 13)
        (is (= 5 (get-in @show [:instances "0:1" :params :count])))
        (lift! 13)
        (@receive [0x92 10 127])
        (@receive [0xb2 20 127])
        (@receive [0x82 10 0])
        (is (< (:master @show) 1))
        (@receive [0xb4 28 127])
        (@receive [0xb4 28 0])
        (is (= :from-touch (overlay)))
        (frame!)
        (press! 13)
        (is (= 8 (get-in @show [:instances "0:1" :params :count])))
        (@receive [0x82 9 0])
        (is (nil? (overlay)))
        (presentation/presented! chooser)
        (press! 14)
        (lift! 12)
        (is (= :instance/end (:op (last @log))))
        (frame!)
        (lift! 13)
        (lift! 14)
        (press! 13)
        (is (= [:held :latched] (mapv :cue-id (filter #(= :cue/launch (:op %)) @log)))))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest old-display-receipts-cannot-arm-choices-after-epoch-reset
  (let [surface (atom nil)
        display {:presentation-receipts? true :open! (constantly :capture) :close! (fn [_])
                 :render! (fn [_ view] (reset! surface view))}
        {:keys [show log receive device]} (harness (overlay-options display))]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (@receive [0xb4 28 127])
      (@receive [0xb4 28 0])
      (@receive [0x93 13 100])
      (let [old @surface]
        (reset! show (model/new-show (assoc (initial-model) :epoch 1)))
        (session/refresh! device)
        (is (nil? (:pad-overlay @surface)))
        (presentation/presented! old)
        (@receive [0x93 13 100])
        (is (empty? (:instances @show)))
        (presentation/presented! @surface)
        (@receive [0x93 13 100])
        (is (empty? (:instances @show)))
        (@receive [0x93 13 0])
        (@receive [0x93 13 100])
        (is (= [[:held 0] [:latched 1]]
               (mapv (juxt :cue-id :epoch) (filter #(= :cue/launch (:op %)) @log)))))
      (finally (session/close! device)))))

(deftest unchanged-choices-keep-their-receipt-until-the-pad-meaning-changes
  (let [surface (atom nil)
        display {:presentation-receipts? true :open! (constantly :capture) :close! (fn [_])
                 :render! (fn [_ view] (reset! surface view))}
        overlay {:open-encoder (fn [_ _ _ _] {:count 0})
                 :project (fn [{:keys [count]} _ _]
                            {:stable-pad-choices? true
                             :view {:palette (if (< count 2) :first :second)}
                             :display {:layout :palette :count count :cells [{:position [1 0]}]}})
                 :input (fn [selection _ _ {:keys [presented]}]
                          (when presented {:state (update selection :count inc)}))}
        {:keys [receive device]} (harness (assoc (overlay-options display) :pad-overlay overlay))
        press! #(@receive [0x93 13 100])
        lift! #(@receive [0x83 13 0])
        count-shown #(get-in @surface [:pad-overlay :count])]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (@receive [0x92 9 127])
      (let [first-palette @surface]
        (presentation/presented! first-palette)
        (press!)
        (is (= 1 (count-shown)))
        (lift!)
        (press!)
        (is (= 2 (count-shown)))
        (lift!)
        (presentation/presented! first-palette)
        (press!)
        (is (= 2 (count-shown)))
        (lift!)
        (presentation/presented! @surface)
        (press!)
        (is (= 3 (count-shown))))
      (finally (session/close! device)))))

(deftest mpe-pads-crossing-an-epoch-only-settle-voice-ownership
  (let [display {:presentation-receipts? true}
        overlay (overlay-options display)
        profile (push/profile (merge options overlay
                                      {:expression-mode :mpe :zone {:manager-channel 0 :member-channels [1]}
                                       :mpe-note-cells {40 [0 0] 41 [1 0]} :note-cues {42 :held}}))
        stale (:stale-input profile)
        model (initial-model)
        envelope {:command-id "crossing-epoch" :show-id (:show-id model) :epoch (:epoch model)}
        pressed (stale (:initial-state profile) [0x91 40 127] envelope)
        reset ((:reset-model profile) pressed)
        expression ((:input profile) reset [0xe1 127 127] model envelope)
        released (stale (:state expression) [0x81 40 0] envelope)]
    (is (= #{[1 40 1]} (get-in pressed [:controls :pad-overlay-pads])))
    (is (= #{[1 40 1]} (get-in reset [:controls :pad-overlay-pads])))
    (is (empty? (:commands expression)))
    (is (empty? (get-in released [:controls :pad-overlay-pads])))
    (is (empty? (get-in released [:mpe :decoder :voices])))
    (is (= [:cue/launch] (mapv :op (:commands ((:input profile) released [0x91 40 127] model envelope)))))
    (let [closing (assoc-in released [:controls :pad-overlay-generation] "closing")
          unseen ((:input profile) closing [0x91 42 100] model envelope)]
      (is (empty? (:commands unseen)) "An unmapped pad cannot launch a cue behind the palette")
      (is (= #{[1 42 2]} (get-in unseen [:state :controls :pad-overlay-pads]))))))

(deftest captured-browse-button-routes-a-single-user-or-mpe-pad-launch
  (doseq [[mode note-a note-b] [[:poly-aftertouch [0x93 12] [0x93 13]] [:mpe [0x91 40] [0x92 41]]]]
    (let [selector {:group-id :wash}
          settings (cond-> {:expression-mode mode :button-bindings {:right :target-picker}
                            :target-search (fn [_ _] [{:label "Wash" :kind :group :selector selector}])}
                     (= :mpe mode) (assoc :zone {:manager-channel 0 :member-channels [1 2]}
                                          :mpe-note-cells {40 [0 0] 41 [1 0]}))
          {:keys [show log receive device]} (harness settings)
          launches #(filter (fn [c] (= :cue/launch (:op c))) @log)]
      (try
        (session/open! device)
        (@receive [0xb4 23 127])
        (@receive (conj note-b 127))
        (@receive (conj note-b 127))
        (is (empty? (launches)))
        (is (= "Wash" (get-in (push/control-view (:local (session/snapshot device)) @show) [:target-picker :armed :label])))
        (@receive (conj note-b 0))
        (@receive (conj note-a 127))
        (is (= selector (get-in (first (launches)) [:launch :selector])))
        (is (nil? (:target-picker (push/control-view (:local (session/snapshot device)) @show))))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device))))))

(deftest repeated-mpe-picker-notes-stay-owned-with-the-palette-enabled
  (doseq [gestures? [false true]]
    (let [selector {:group-id :wash}
          display {:presentation-receipts? true :open! (constantly :capture)
                   :render! (fn [_ _]) :close! (constantly nil)}
          choices (overlay-options display)
          options (-> choices
                      (assoc :expression-mode :mpe :cue-gestures? gestures?
                             :zone {:manager-channel 0 :member-channels [1 2]}
                             :mpe-note-cells {40 [0 0] 41 [1 0]}
                             :target-search (fn [_ _] [{:label "Wash" :kind :group :selector selector}]))
                      (assoc-in [:button-bindings :right] :target-picker))
          {:keys [show log receive device]} (harness options)
          launches #(filter (comp #{:cue/launch} :op) @log)]
      (try
        (session/open! device)
        (@receive [0xb4 23 127])
        (@receive [0x92 41 127])
        (@receive [0x92 41 127])
        (@receive [0xe2 127 127])
        (is (empty? (launches)))
        (is (= "Wash" (get-in (push/control-view (:local (session/snapshot device)) @show) [:target-picker :armed :label])))
        (@receive [0x82 41 0])
        (@receive [0x91 40 127])
        (is (= [:held] (mapv :cue-id (launches))))
        (is (= selector (get-in (first (launches)) [:launch :selector])))
        (finally (session/close! device))))))

(deftest repeated-mpe-palette-notes-stay-owned-after-the-closing-receipt
  (doseq [gestures? [false true]]
    (let [frame (atom nil)
          display {:presentation-receipts? true :open! (constantly :capture)
                   :render! (fn [_ view] (reset! frame view)) :close! (constantly nil)}
          options (-> (overlay-options display)
                      (assoc :expression-mode :mpe :cue-gestures? gestures?
                             :zone {:manager-channel 0 :member-channels [1 2]}
                             :mpe-note-cells {40 [0 0] 41 [1 0]})
                      (assoc-in [:layout :encoder-touches :level :channel] 8)
                      (assoc-in [:pad-overlay :open-encoder]
                                (fn [_ id _ _] {:layout :palette :instance-id id})))
          {:keys [log receive device]} (harness options)
          launches #(mapv :cue-id (filter (comp #{:cue/launch} :op) @log))]
      (try
        (session/open! device)
        (@receive [0x92 41 127])
        (@receive [0x98 9 127])
        (is (= :palette (get-in @frame [:pad-overlay :layout])))
        (presentation/presented! @frame)
        (@receive [0x91 40 127])
        (@receive [0x88 9 0])
        (is (nil? (:pad-overlay @frame)))
        (presentation/presented! @frame)
        (@receive [0x91 40 127])
        (@receive [0xe1 127 127])
        (is (= [:latched] (launches)))
        (@receive [0x81 40 0])
        (@receive [0x91 40 127])
        (is (= [:latched :held] (launches)))
        (finally (session/close! device))))))

(defn- mpe-palette-options [frame gestures?]
  (-> (overlay-options {:presentation-receipts? true :open! (constantly :capture)
                       :render! (fn [_ view] (reset! frame view)) :close! (constantly nil)})
      (assoc :expression-mode :mpe :cue-gestures? gestures?
             :zone {:manager-channel 0 :member-channels [1 2]}
             :mpe-note-cells {40 [0 0] 41 [1 0]})
      (assoc-in [:layout :encoder-touches :level :channel] 8)
      (assoc-in [:pad-overlay :open-encoder] (fn [_ id _ _] {:layout :palette :instance-id id}))))

(deftest a-live-mpe-pad-cannot-retrigger-into-a-palette
  (doseq [gestures? [false true]]
    (testing (str "cue gestures " gestures?)
      (let [frame (atom nil)
            {:keys [show log receive device]} (harness (mpe-palette-options frame gestures?))
            voice #(get-in (session/snapshot device) [:local :mpe :decoder :voices [2 41] :voice-id])
            owners #(get-in (session/snapshot device) [:local :controls :pad-overlay-pads])
            press! #(@receive [0x92 41 127])
            lift! #(@receive [0x82 41 0])]
        (try
          (session/open! device)
          (press!)
          (let [live-voice (voice)
                instance-id (some (fn [[id instance]] (when (= :running (:phase instance)) id)) (:instances @show))]
            (is (and (some? live-voice) (some? instance-id)))
            (@receive [0x98 9 127])
            (is (= :palette (get-in @frame [:pad-overlay :layout])))
            (presentation/presented! @frame)
            (let [before @log]
              (press!)
              (is (= before @log))
              (is (= live-voice (voice)))
              (is (empty? (owners)))
              (is (= :running (get-in @show [:instances instance-id :phase]))))
            (@receive [0x88 9 0])
            (let [before @log]
              (press!)
              (is (= before @log) "The closing palette keeps the same ownership fence")
              (is (= live-voice (voice))))
            (presentation/presented! @frame)
            (@receive [0x98 9 127])
            (presentation/presented! @frame)
            (let [before (count @log)]
              (lift!)
              (is (= [{:op :instance/end :instance-id instance-id}]
                     (mapv #(select-keys % [:op :instance-id]) (drop before @log))))
              (is (nil? (voice))))
            (let [before (count @log)]
              (press!)
              (is (= [{:op :param/set :param :count :value 8}]
                     (mapv #(select-keys % [:op :param :value]) (drop before @log))))
              (is (= #{(voice)} (owners))))
            (lift!)
            (is (empty? (owners))))
          (@receive [0x88 9 0])
          (presentation/presented! @frame)
          (@receive [0x91 40 127])
          (let [grid-voice #(get-in (session/snapshot device) [:local :mpe :decoder :voices [1 40] :voice-id])
                first-voice (grid-voice)]
            (@receive [0x91 40 127])
            (is (and (some? first-voice) (not= first-voice (grid-voice)))
                "A live pad can re-articulate on the cue grid"))
          (@receive [0x81 40 0])
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest mpe-palette-cycle-keeps-member-slide-and-fixed-button-separate
  (doseq [gestures? [false true]]
    (let [frame (atom nil)
          settings (assoc-in (mpe-palette-options frame gestures?) [:layout :buttons :variation]
                             {:channel 4 :controller 74})
          member-button (assoc-in settings [:layout :buttons :variation :channel] 2)
          {:keys [receive device]} (harness settings)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Button bindings need a captured ID"
                            (push/profile (merge options member-button))))
      (try
        (session/open! device)
        (@receive [0x92 41 127])
        (@receive [0xb2 74 127])
        (is (nil? (:pad-overlay @frame)))
        (@receive [0xb4 74 127])
        (is (= :full (get-in @frame [:pad-overlay :layout])))
        (finally (session/close! device))))))

(deftest a-live-mpe-pad-retains-its-lift-when-the-target-picker-opens
  (doseq [gestures? [false true] palette? [false true]]
    (testing (str "cue gestures " gestures? ", palette configured " palette?)
      (let [frame (atom nil)
            selector {:group-id :wash}
            settings (cond-> (-> (mpe-palette-options frame gestures?)
                                 (assoc-in [:button-bindings :right] :target-picker)
                                 (assoc :target-search (fn [_ _] [{:label "Wash" :kind :group :selector selector}])))
                       (not palette?) (dissoc :pad-overlay)
                       (not palette?) (update :button-bindings dissoc :variation))
            {:keys [show log receive device]} (harness settings)
            voice #(get-in (session/snapshot device) [:local :mpe :decoder :voices [2 41] :voice-id])
            armed #(get-in (push/control-view (:local (session/snapshot device)) @show) [:target-picker :armed :label])]
        (try
          (session/open! device)
          (@receive [0x92 41 127])
          (let [live-voice (voice)
                instance-id (some (fn [[id instance]] (when (= :running (:phase instance)) id)) (:instances @show))]
            (is (and (some? live-voice) (some? instance-id)))
            (@receive [0xb4 23 127])
            (is (get-in (session/snapshot device) [:local :controls :target-picker]))
            (let [before @log]
              (@receive [0x92 41 127])
              (is (= before @log))
              (is (nil? (armed)))
              (is (= live-voice (voice)))
              (is (= :running (get-in @show [:instances instance-id :phase]))))
            (let [before (count @log)]
              (@receive [0x82 41 0])
              (is (= [{:op :instance/end :instance-id instance-id}]
                     (mapv #(select-keys % [:op :instance-id]) (drop before @log))))
              (is (nil? (voice))))
            (@receive [0x92 41 127])
            (is (= "Wash" (armed)) "A fresh physical press can choose a target")
            (@receive [0x82 41 0]))
          (@receive [0x91 40 127])
          (is (= selector (get-in (last (filter (comp #{:cue/launch} :op) @log)) [:launch :selector])))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest presented-mpe-palette-diagnoses-unmapped-notes-without-changing-ownership
  (doseq [gestures? [false true]]
    (let [frame (atom nil)
          display {:presentation-receipts? true :open! (constantly :capture)
                   :render! (fn [_ view] (reset! frame view)) :close! (constantly nil)}
          options (-> (overlay-options display)
                      (assoc :expression-mode :mpe :cue-gestures? gestures?
                             :zone {:manager-channel 0 :member-channels [1 2]}
                             :mpe-note-cells {40 [0 0] 41 [1 0]} :note-cues {42 :held})
                      (assoc-in [:layout :encoder-touches :level :channel] 8)
                      (assoc-in [:pad-overlay :open-encoder]
                                (fn [_ id _ _] {:layout :palette :instance-id id})))
          {:keys [log receive device]} (harness options)
          diagnostics #(-> (session/snapshot device) :local :mpe :diagnostics)
          owner #(-> (session/snapshot device) :local :controls :pad-overlay-pads)
          entry {:code :unmapped-overlay-note :note 42 :channel 1}]
      (try
        (session/open! device)
        (@receive [0x92 41 127])
        (@receive [0x98 9 127])
        (let [initial-diagnostics (diagnostics)
              initial-commands @log]
          (@receive [0x91 42 100])
          (presentation/presented! @frame)
          (@receive [0x91 42 100])
          (is (= initial-diagnostics (diagnostics)))
          (@receive [0x81 42 0])
          ;; Note 40 is mapped but absent from this palette's displayed choices.
          (@receive [0x91 40 100])
          (@receive [0x81 40 0])
          (is (= initial-diagnostics (diagnostics)))
          (@receive [0x91 42 100])
          (is (= [entry] (filterv #(= :unmapped-overlay-note (:code %)) (diagnostics))))
          (is (= #{[1 42]} (into #{} (map #(subvec % 0 2)) (owner))))
          (@receive [0x91 42 100])
          (@receive [0xe1 127 127])
          (@receive [0xb1 74 40])
          (@receive [0x88 9 0])
          (presentation/presented! @frame)
          (@receive [0x91 42 100])
          (@receive [0x81 42 0])
          (is (= [entry] (filterv #(= :unmapped-overlay-note (:code %)) (diagnostics))))
          (is (empty? (owner)))
          (is (= initial-commands @log)))
        (finally (session/close! device))))))

(deftest captured-buttons-select-pages-without-launching-cues
  (let [config (assoc options :button-bindings {:blackout :display/pages :right [:display/select-page 1]})
        profile (push/profile config)
        show (assoc-in (initial-model) [:pages :wash] {:id :wash :cells {}})
        press (fn [state cc] ((:input profile) state ((:decode profile) [0xb4 cc 127]) show {}))
        overview (press (:initial-state profile) 22)
        selected (press (:state overview) 23)]
    (is (empty? (:commands selected)))
    (is (= :pages (:display-mode (push/control-view (:state overview) show))))
    (is (= :wash (:page (push/control-view (:state selected) show))))))

(deftest recent-page-selection-routes-user-mode-and-mpe-pads
  (doseq [[mode original recent] [[:poly-aftertouch [0x93 12] [0x93 14]]
                                  [:mpe [0x91 40] [0x92 41]]]]
    (let [bindings {:blackout :display/pages :right [:display/select-page 1]}
          config (cond-> {:expression-mode mode :button-bindings bindings}
                   (= :poly-aftertouch mode) (assoc :layout (assoc-in layout [:pads [0 7]] {:channel 3 :note 14}))
                   (= :mpe mode) (assoc :zone {:manager-channel 0 :member-channels [1 2]}
                                        :mpe-note-cells {40 [0 0] 41 [0 7]}))
          {:keys [show log receive device]} (harness config)]
      (try
        (session/open! device)
        (@receive (conj original 127))
        (let [before @show]
          (@receive [0xb4 22 127])
          (@receive [0xb4 23 127])
          (let [view (push/control-view (:local (session/snapshot device)) @show)]
            (is (= pages/recent-page-id (:page view)))
            (is (= :held (get-in view [:cells 56 :cue :id]))))
          (is (identical? before @show)))
        (@receive (conj recent 127))
        (is (= [:held :held] (mapv :cue-id (filter #(= :cue/launch (:op %)) @log))))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device))))))

(deftest mpe-page-selection-retains-held-voices-and-routes-new-presses
  (let [options {:expression-mode :mpe :zone {:manager-channel 0 :member-channels [1 2]}
                 :mpe-note-cells {40 [0 0]}
                 :button-bindings {:blackout :display/pages :right [:display/select-page 1]}}
        {:keys [show log receive device]} (harness options)
        launched #(filter (fn [command] (= :cue/launch (:op command))) @log)]
    (try
      (swap! show assoc-in [:pages :wash] {:id :wash :cells {[0 0] :latched}})
      (session/open! device)
      (@receive [0x91 40 100])
      (let [first-instance (:id (first (vals (:instances @show))))]
        (@receive [0xb4 22 127])
        (@receive [0xb4 23 127])
        (@receive [0x92 40 100])
        (is (= [:held :latched] (mapv :cue-id (launched))))
        (@receive [0x81 40 0])
        (is (= first-instance (:instance-id (last (filter #(= :instance/end (:op %)) @log)))))
        (is (empty? (:errors (session/snapshot device)))))
      (finally (session/close! device)))))

(deftest stepped-parameters-take-live-s-fifteen-steps-per-value
  (let [{:keys [show receive device]} (harness {:layout (-> layout
                                                            (assoc-in [:encoders :count] {:channel 2 :controller 21})
                                                            (assoc-in [:encoder-touches :count] {:channel 2 :note 10}))
                                                :encoder-bindings (assoc (:encoder-bindings options) :count {:param :count})})]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (let [id (first (keys (:instances @show)))
            value #(get-in @show [:instances id :params :count])]
        (@receive [0x92 10 127])
        (dotimes [_ 14] (@receive [0xb2 21 1]))
        (is (= 5 (value)) "14 steps stay under one value")
        (@receive [0xb2 21 1])
        (is (= 6 (value)) "the 15th moves it")
        (@receive [0xb2 21 30])
        (is (= 8 (value)) "a fast turn moves two")
        (@receive [0xb2 21 (- 128 7)])
        (is (= 8 (value)))
        (@receive [0x82 10 0])
        (@receive [0x92 10 127])
        (@receive [0xb2 21 (- 128 8)])
        (is (= 8 (value)) "a new touch starts its part-turn again")
        (@receive [0xb2 21 (- 128 7)])
        (is (= 7 (value)))
        (@receive [0xb2 21 63])
        (is (= 10 (value)) "a wild spin clamps at the top")
        (@receive [0xb2 21 (- 128 15)])
        (is (= 9 (value)) "and 15 steps come back one value"))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest a-host-can-step-a-number-like-an-option-list
  (let [inputs (atom [])
        {:keys [show receive device]}
        (harness {:stepped? #(= :number (:type %))
                  :parameter-editor (fn [_ instance param input _]
                                      (swap! inputs conj input)
                                      ;; Places a quarter apart; a spin past 1 changes nothing.
                                      {:value (min 1.0 (+ (get-in instance [:params param]) (* 0.25 input)))})})]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (let [instance (first (keys (:instances @show)))
            level #(get-in @show [:instances instance :params :level])]
        (dotimes [_ 14] (@receive [0xb2 19 1]))
        (is (= 0.5 (level)) "14 steps stay in place")
        (is (empty? @inputs) "and never ask the editor")
        (@receive [0xb2 19 1])
        (is (= 0.75 (level)) "the 15th moves one place")
        (is (= [1] @inputs) "as one whole input")
        (@receive [0xb2 19 63])
        (is (= 1.0 (level)) "a wild spin stops at the editor's bound")
        (@receive [0xb2 19 (- 128 15)])
        (is (= 0.75 (level)) "and 15 steps come back one place")
        (@receive [0xb2 19 63])
        (dotimes [_ 10] (@receive [0xb2 19 1]))
        (is (= 1.0 (level)))
        (@receive [0xb2 19 (- 128 15)])
        (is (= 0.75 (level)) "a part-turn pushed against the bound is not kept"))
      (is (thrown? clojure.lang.ExceptionInfo (harness {:stepped? 3})))
      (finally (session/close! device)))))

(deftest a-long-list-takes-fewer-steps-per-place
  (testing "the shared rule: a list keeps 15 steps per place up to 34 places, then about 2.3 turns in all"
    (is (= 15 (feel/steps-per-value nil) (feel/steps-per-value 2) (feel/steps-per-value 32) (feel/steps-per-value 34)))
    (is (= 14 (feel/steps-per-value 35)))
    (is (= 4 (feel/steps-per-value 130)))
    (is (= 1 (feel/steps-per-value 5000)))
    (testing "a part-turn keeps its share of a place when the list changes length"
      (let [[state whole] (feel/accumulate {} :e [:i :p] 14 15)
            [_ after] (feel/accumulate state :e [:i :p] 1 3)]
        (is (zero? whole))
        (is (= 1 after) "14/15 of a place, then one step of a 3-step place: one place, not five"))))
  (let [inputs (atom [])
        counts (atom [])
        {:keys [show receive device]}
        (harness {:stepped? #(= :number (:type %))
                  ;; 130 places, as a free beat-ratio list.
                  :value-count (fn [model instance param schema]
                                 (swap! counts conj [(map? model) (:cue-id instance) param (:type schema)])
                                 130)
                  :parameter-editor (fn [_ instance param input _]
                                      (swap! inputs conj input)
                                      {:value (min 1.0 (+ (get-in instance [:params param]) (* 0.125 input)))})})]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (let [instance (first (keys (:instances @show)))
            level #(get-in @show [:instances instance :params :level])]
        (dotimes [_ 3] (@receive [0xb2 19 1]))
        (is (= 0.5 (level)) "3 steps stay in place")
        (@receive [0xb2 19 1])
        (is (= 0.625 (level)) "the 4th moves one place")
        (is (= [1] @inputs))
        (@receive [0xb2 19 9])
        (is (= 0.875 (level)) "9 more move two and keep one")
        (@receive [0xb2 19 (- 128 5)])
        (is (= 0.75 (level)) "the kept step and 5 back make one place back")
        (is (= [true :held :level :number] (first @counts)) "the host counts with the model, instance, param and schema"))
      (is (thrown? clojure.lang.ExceptionInfo (harness {:value-count 3})))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest an-encoder-turns-an-unbounded-number
  (testing "a count of bars has no top: a host steps it one place per 15 steps"
    (let [{:keys [show receive device]}
          (harness {:layout (-> layout
                                (assoc-in [:encoders :count] {:channel 2 :controller 21})
                                (assoc-in [:encoder-touches :count] {:channel 2 :note 10}))
                    :encoder-bindings (assoc (:encoder-bindings options) :count {:param :count})
                    :stepped? #(= :integer (:type %))
                    :parameter-editor (fn [_ instance param input _]
                                        (when (= :count param) {:value (+ (get-in instance [:params param]) input)}))})]
      (try
        (swap! show update-in [:registry :effects :wash :params :count] dissoc :bounds)
        (session/open! device)
        (@receive [0x93 12 100])
        (let [id (first (keys (:instances @show)))
              value #(get-in @show [:instances id :params :count])]
          (@receive [0x92 10 127])
          (dotimes [_ 14] (@receive [0xb2 21 1]))
          (is (= 5 (value)))
          (@receive [0xb2 21 1])
          (is (= 6 (value)) "the 15th moves it")
          (@receive [0xb2 21 60])
          (is (= 10 (value)) "past where its old bound was"))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device)))))
  (testing "without a host, an unbounded number turns by its own step"
    (let [{:keys [show receive device]} (harness {})]
      (try
        (swap! show update-in [:registry :effects :wash :params :level] dissoc :bounds)
        (session/open! device)
        (@receive [0x93 12 100])
        (let [id (first (keys (:instances @show)))
              level #(get-in @show [:instances id :params :level])]
          (@receive [0xb2 19 5])
          (is (< (Math/abs (- 0.55 (level))) 1e-9) "a hundredth a step")
          (@receive [0xb2 19 60])
          (is (< (Math/abs (- 1.15 (level))) 1e-9) "a fast turn is not capped"))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device)))))
  (testing "a binding's step on an unbounded number is not capped, and Shift is 100x finer"
    (let [{:keys [show receive device]} (harness {:encoder-bindings (assoc-in (:encoder-bindings options) [:level :step] 5)
                                                  :button-bindings {:right :shift}})]
      (try
        (swap! show update-in [:registry :effects :wash :params :level] dissoc :bounds)
        (session/open! device)
        (@receive [0x93 12 100])
        (let [id (first (keys (:instances @show)))
              level #(get-in @show [:instances id :params :level])]
          (@receive [0xb2 19 1])
          (is (== 5.5 (level)))
          (@receive [0xb4 23 127])
          (@receive [0xb2 19 1])
          (is (< (Math/abs (- 5.55 (level))) 1e-9)))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device))))))

(deftest shift-on-an-8-bit-patch-moves-one-code
  (let [{:keys [show receive device]} (harness {:button-bindings {:right :shift}})]
    (try
      (swap! show assoc :rig {:fixtures [{:id :light :channels {:pan 1}}]})
      (swap! show assoc-in [:registry :effects :wash :outputs] {:pan {:op :param :key :level}})
      (session/open! device)
      (@receive [0x93 12 100])
      (let [instance (first (keys (:instances @show)))
            level #(get-in @show [:instances instance :params :level])]
        (@receive [0xb4 23 127])
        (@receive [0xb2 19 1])
        (is (= (+ 0.5 (/ 1.0 255)) (level)) "never finer than a code the rig can show"))
      (finally (session/close! device)))))

(deftest captured-shift-encoder-edits-one-patched-code
  (let [views (atom [])
        display {:device :push-3 :input :view :open! (constantly :capture-display)
                 :render! (fn [_ view] (swap! views conj view)) :close! (fn [_])}
        {:keys [show receive device]} (harness {:button-bindings {:right :shift} :display display})]
    (try
      (swap! show assoc :rig {:fixtures [{:id :light :channels {:pan [1 2]}}]})
      (swap! show assoc-in [:registry :effects :wash :outputs] {:pan {:op :param :key :level}})
      (session/open! device)
      (@receive [0x93 12 100])
      (let [instance (first (keys (:instances @show)))
            level #(get-in @show [:instances instance :params :level])]
        (@receive [0xb2 19 1])
        (is (= 0.51 (level)))
        (let [normal (level) before-shift (peek @views)]
          (is (false? (:fine? before-shift)))
          (@receive [0xb4 23 127])
          (is (= (assoc before-shift :fine? true) (peek @views)))
          (@receive [0xb2 19 1])
          (is (= (+ normal (/ 0.01 feel/fine-factor)) (level))
              "Shift: 100x finer, as Live, while that is coarser than one 16-bit code")
          (let [fine (level) before-release (peek @views)]
            (is (true? (:fine? before-release)))
            (@receive [0xb4 23 0])
            (is (= (assoc before-release :fine? false) (peek @views)))
            (@receive [0xb2 19 1])
            (is (= (+ fine 0.01) (level))))))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest momentary-encoders-own-independent-samples-and-restore-on-their-own-lifts
  (let [now (atom 0)
        settings {:layout (-> layout
                             (assoc-in [:encoders :count] {:channel 2 :controller 21})
                             (assoc-in [:encoder-touches :count] {:channel 2 :note 10})
                             (assoc :encoder-slots {:count 2 :level 7}))
                  :encoder-bindings (assoc (:encoder-bindings options) :count {:param :count})
                  :operator-gestures? true
                  :authority {:operator-id :push-3-test} :now-ms! #(deref now)}
        {:keys [show log receive device]} (harness settings)]
    (try
      (swap! show assoc :rig {:fixtures [{:id :light :channels {:pan [1 2]}}]})
      (swap! show assoc-in [:registry :effects :wash :outputs] {:pan {:op :param :key :level}})
      (session/open! device)
      (@receive [0x93 12 100])
      (let [id (first (keys (:instances @show)))
            params #(get-in @show [:instances id :params])
            history #(get-in @show [:control :edit-history])]
        (@receive [0xb0 49 127])
        (@receive [0xb0 57 127])
        (@receive [0x92 9 127])
        (@receive [0x92 10 127])
        (@receive [0x92 9 127])
        (@receive [0xb2 19 1])
        (@receive [0xb2 21 feel/stepped-steps])
        (is (= (+ 0.5 (/ 0.01 feel/fine-factor)) (:level (params))))
        (is (= 6 (:count (params))))
        (is (= 2 (count (:open (history)))))
        (@receive [0xb0 57 0])
        (@receive [0xb0 49 0])
        (@receive [0xb2 19 1])
        (is (= (+ 0.5 (/ 0.01 feel/fine-factor) 0.01) (:level (params))))
        (@receive [0x92 9 0])
        (@receive [0xb2 19 1])
        (is (= {:level 0.5 :count 6} (params)))
        (@receive [0x82 10 0])
        (is (= {:level 0.5 :count 5} (params)))
        (is (= [:level :count] (mapv :control-id (filter #(= :gesture/cancel (:op %)) @log))))
        (is (every? #(= {:adapter :push-3 :session-id "push3-capture-test"} (:source %)) @log))
        (is (empty? (:open (history))))
        (is (= [0 0] ((juxt :cursor :position) (history))))
        (reset! now 210)
        (@receive [0xb0 49 127])
        (@receive [0x92 9 127])
        (@receive [0xb2 19 1])
        (@receive [0x82 9 0])
        (@receive [0xb0 49 0])
        (is (= (+ 0.5 (/ 0.01 feel/fine-factor)) (:level (params))))
        (is (= [1 1] ((juxt :cursor :position) (history))))
        (is (empty? (:errors (session/snapshot device)))))
      (finally (session/close! device)))))

(deftest accent-default-keeps-captured-addresses-and-migrates-shift-configuration
  (doseq [[settings press] [[{:temporary-encoder-modifier :shift} [0xb0 57]]
                            [{:temporary-encoder-modifier :right} [0xb0 57]]
                            [{:layout (assoc-in layout [:buttons :shift-capture] {:channel 0 :controller 49})
                              :temporary-encoder-modifier :shift-capture} [0xb0 57]]
                            [{:layout (assoc-in layout [:buttons :accent] {:channel 6 :controller 42})} [0xb6 42]]
                            [{:layout (assoc-in layout [:buttons :emphasis] {:channel 0 :controller 57})} [0xb0 57]]]]
    (let [{:keys [show log receive device]}
          (harness (merge {:operator-gestures? true :authority {:operator-id :push-3-test}
                           :button-bindings {:right :shift}} settings))]
      (try
        (session/open! device)
        (@receive [0x93 12 100])
        (let [level #(get-in @show [:instances "0:1" :params :level])]
          (@receive (conj press 127))
          (@receive [0x92 9 127])
          (@receive [0xb2 19 1])
          (is (= 0.51 (level)))
          (@receive (conj press 0))
          (@receive [0x82 9 0])
          (is (= 0.5 (level)))
          (is (= [:cue/launch :gesture/begin :gesture/sample :gesture/cancel] (mapv :op @log))))
        (finally (session/close! device))))))

(deftest factory-accent-keeps-occupied-ccs-and-mpe-member-routing
  (let [base (assoc options :operator-gestures? true)
        address {:channel 0 :controller 57}
        occupied-button (-> base (assoc-in [:layout :buttons :occupied] address)
                            (assoc-in [:button-bindings :occupied] :blackout))
        occupied-encoder (assoc-in base [:layout :encoders :master] address)
        occupied-shift (assoc-in base [:layout :encoders :master] {:channel 0 :controller 49})
        member-zone (assoc base :expression-mode :mpe :mpe-note-cells {40 [0 0]}
                                 :zone {:manager-channel 15 :member-channels (vec (range 15))})]
    (doseq [settings [occupied-button occupied-encoder member-zone]]
      (is (not (contains? (get-in (push/profile settings) [:capabilities :controls]) :temporary-encoder-edits))))
    (is (= :occupied (:control-id ((:decode (push/profile occupied-button)) [0xb0 57 127]))))
    (is (= :master (:control-id ((:decode (push/profile occupied-encoder)) [0xb0 57 127]))))
    (is (= :master (:control-id ((:decode (push/profile occupied-shift)) [0xb0 49 127]))))
    (is (contains? (get-in (push/profile (assoc occupied-button :temporary-encoder-modifier :right))
                           [:capabilities :controls]) :temporary-encoder-edits))
    (is (nil? ((:decode (push/profile options)) [0xb0 57 127])))))

(deftest momentary-encoder-fails-closed-without-an-admitted-touch
  (doseq [[label overrides expected-rejection]
          [["missing touch capture" {:layout (dissoc layout :encoder-touches) :launch? true} nil]
           ["missing selected instance" {} nil]
           ["untrusted host" {:launch? true :authority nil} :operator-required]
           ["unsupported schema" {:launch? true :encoder-bindings {:level {:param :flag}}} nil]]]
    (testing label
      (let [{:keys [show log receive device]}
            (harness (merge {:operator-gestures? true
                             :authority {:operator-id :push-3-test}} overrides))]
        (try
          (swap! show assoc-in [:registry :effects :wash :params :flag] {:type :boolean :default false})
          (session/open! device)
          (when (:launch? overrides) (@receive [0x93 12 100]))
          (@receive [0xb0 57 127])
          (is (= [0 0] (get-in (session/snapshot device) [:local :origin])))
          (@receive [0x92 9 127])
          (when expected-rejection
            (is (= expected-rejection (get-in (session/snapshot device) [:last-ack :code]))))
          (@receive [0xb2 19 12])
          (when (= label "missing selected instance")
            (@receive [0x93 12 100])
            (@receive [0x92 9 127])
            (@receive [0xb0 57 0])
            (@receive [0xb2 19 12]))
          (@receive [0x82 9 0])
          (is (not-any? #(#{:param/set :gesture/sample} (:op %)) @log))
          (is (empty? (get-in @show [:control :edit-history :open])))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device))))))
  (is (thrown? clojure.lang.ExceptionInfo
               (push/profile (assoc options :temporary-encoder-modifier :right))))
  (is (thrown? clojure.lang.ExceptionInfo
               (push/profile (assoc options :temporary-encoder-modifier :unknown :operator-gestures? true)))))

(deftest epoch-adoption-blocks-a-still-held-temporary-encoder-until-lift
  (let [now (atom 0)
        {:keys [show log receive device]}
        (harness {:temporary-encoder-modifier :right :operator-gestures? true
                  :authority {:operator-id :push-3-test} :now-ms! #(deref now)})]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (@receive [0xb4 23 127])
      (@receive [0x92 9 127])
      (@receive [0xb2 19 1])
      (@receive [0xb4 23 0])
      (is (= 0.51 (get-in @show [:instances "0:1" :params :level])))
      (reset! show (assoc (initial-model) :epoch 1))
      (@receive [0x93 12 100])
      (@receive [0x92 9 127])
      (@receive [0xb2 19 14])
      (@receive [0x82 9 0])
      (@receive [0xb2 19 14])
      (is (= 0.5 (get-in @show [:instances "1:1" :params :level])))
      (is (= [:cue/launch] (mapv :op (filter #(= 1 (:epoch %)) @log))))
      (reset! now 210)
      (@receive [0xb2 19 1])
      (is (= 0.51 (get-in @show [:instances "1:1" :params :level])))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest temporary-lift-remains-physical-when-reconciliation-adopts-a-new-show
  (doseq [replace-on [:touch :lift :after-lift]]
    (let [now (atom 1000)
          replace? (atom false)
          {:keys [show log receive device]}
          (harness {:temporary-encoder-modifier :right :operator-gestures? true
                    :authority {:operator-id :push-3-test} :now-ms! #(deref now)})
          replacement (assoc (initial-model) :epoch 1)
          device (update-in device [:options :profile :reconcile]
                           (fn [reconcile]
                             (fn [state model]
                               (if (compare-and-set! replace? true false)
                                 (do (reset! show replacement)
                                     {:state state :refresh-model? true})
                                 (reconcile state model)))))]
      (try
        (session/open! device)
        (@receive [0x93 12 100])
        (@receive [0xb4 23 127])
        (when (= :touch replace-on)
          (reset! now 10)
          (reset! replace? true))
        (@receive [0x92 9 127])
        (if (= :touch replace-on)
          (@receive [0x93 12 100])
          (@receive [0xb2 19 1]))
        (@receive [0xb4 23 0])
        (when (= :lift replace-on)
          (reset! now 10)
          (reset! replace? true))
        (when (= :touch replace-on)
          (@receive [0xb2 19 12])
          (is (= 0.5 (get-in @show [:instances "1:1" :params :level]))))
        (@receive [0x82 9 0])
        (when (= :after-lift replace-on)
          (reset! now 10)
          (reset! show replacement))
        (when-not (= :touch replace-on)
          (@receive [0x93 12 100]))
        (@receive [0xb2 19 1])
        (is (nil? (get-in (session/snapshot device) [:local :encoder-touch-modes :level])))
        (is (= 0.5 (get-in @show [:instances "1:1" :params :level])))
        (is (= [:cue/launch] (mapv :op (filter #(= 1 (:epoch %)) @log))))
        (reset! now 211)
        (@receive [0xb2 19 1])
        (is (= 0.51 (get-in @show [:instances "1:1" :params :level])))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device))))))

(deftest mpe-fixed-encoder-controls-restore-with-and-without-cue-gestures
  (doseq [cue-gestures? [false true] [modifier press] [[nil [0xb0 57 127]] [:right [0xb4 23 127]]]]
    (let [{:keys [show log receive device]}
          (harness {:expression-mode :mpe :zone {:manager-channel 0 :member-channels [1]}
                    :cue-gestures? cue-gestures? :mpe-note-cells {40 [0 0]}
                    :temporary-encoder-modifier modifier :operator-gestures? true
                    :authority {:operator-id :push-3-test}})]
      (try
        (session/open! device)
        (@receive [0x91 40 100])
        (let [id (first (keys (:instances @show)))
              level #(get-in @show [:instances id :params :level])
              baseline (level)]
          (is (number? baseline))
          (@receive press)
          (@receive [0x92 9 127])
          (@receive [0xb2 19 1])
          (is (= (+ baseline 0.01) (level)))
          (session/suspend! device)
          (is (= baseline (level)))
          (is (= 1 (count (filter #(= :gesture/cancel (:op %)) @log))))
          (is (empty? (:errors (session/snapshot device)))))
        (finally (session/close! device))))))

(deftest mpe-temporary-encoder-pairs-require-fixed-control-addresses
  (let [settings (assoc options :expression-mode :mpe :mpe-note-cells {40 [0 0]}
                                :zone {:manager-channel 0 :member-channels [1]}
                                :operator-gestures? true :temporary-encoder-modifier :right)]
    (is (= :push-3 (:id (push/profile settings))))
    (doseq [section [:encoder-touches :encoders]]
      (let [member-capture (assoc-in settings [:layout section :level :channel] 1)]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"fixed User Mode channels"
                              (push/profile member-capture)))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"fixed User Mode channels"
                              (push/profile (dissoc member-capture :temporary-encoder-modifier))))
        (doseq [candidate [member-capture (dissoc member-capture :temporary-encoder-modifier)]]
          (is (= :push-3 (:id (push/profile (update-in candidate [:layout :encoder-touches] dissoc :level))))))))))

(defn- launch-test-wash [show]
  (:model (model/apply-command show
            (merge (select-keys show [:show-id :epoch])
                   {:command-id "existing-wash" :time-ms 0 :source :fixture
                    :op :cue/launch :cue-id :held :launch {:mode :persistent}}))))

(deftest shared-parameter-editor-keeps-exact-values-through-momentary-turns
  (doseq [[mode pad] [[:poly-aftertouch [0x93 12 100]] [:mpe [0x91 40 100]]]]
    (testing (name mode)
      (let [calls (atom [])
            editor (fn [_ instance param delta {:keys [mode component fine?]}]
                     (swap! calls conj [param (get-in instance [:params param]) delta mode component fine?])
                     {:value (if fine? 7/11 2/3)})
            settings (cond-> {:expression-mode mode :parameter-editor editor
                              :operator-gestures? true :authority {:operator-id :push-3-test}}
                       (= :mpe mode) (assoc :zone {:manager-channel 0 :member-channels [1]}
                                            :mpe-note-cells {40 [0 0]}
                                            :mapping-policy {:enabled? false}))
            {:keys [show receive device]} (harness settings)
            level #(get-in @show [:instances "0:1" :params :level])]
        (try
          (swap! show assoc-in [:registry :effects :wash :params :level :default] 5/11)
          (session/open! device)
          (@receive pad)
          (is (= 5/11 (level)))
          (@receive [0xb2 19 1])
          (is (= 2/3 (level)))
          (@receive [0xb0 49 127])
          (@receive [0xb0 57 127])
          (@receive [0x92 9 127])
          (@receive [0xb2 19 1])
          (is (= 7/11 (level)))
          (@receive [0xb0 57 0])
          (@receive [0x82 9 0])
          (@receive [0xb0 49 0])
          (is (= 2/3 (level)))
          (is (= [[:level 5/11 1 :relative 0 false] [:level 2/3 1 :relative 0 true]] @calls))
          (is (empty? (get-in @show [:control :edit-history :open])))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest a-page-a-host-shows-drops-the-old-page-s-selection
  (let [{:keys [show receive device]} (harness {:cue-gestures? true})]
    (try
      (session/open! device)
      (@receive [0x93 12 100])
      (@receive [0x83 12 0])
      (let [local #(:local (session/snapshot device))]
        (is (some? (get-in (local) [:cue-gesture :selection])))
        (is (some? (:selected-cue (local))))
        (swap! (:state device) update :local assoc :page-id :other :origin [0 0])
        (session/refresh! device)
        (is (= [:other [0 0]] (get-in (local) [:cue-gesture :page])) "The next refresh sees the host's page")
        (is (nil? (get-in (local) [:cue-gesture :selection])) "and drops the old page's selection, as a page button does"))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(deftest dedicated-temporary-button-does-not-select-an-active-cue
  (doseq [[mode pad] [[:poly-aftertouch [0x93 12]] [:mpe [0x91 40]]]]
    (testing (name mode)
      (let [settings (cond-> {:expression-mode mode :cue-gestures? true
                              :temporary-encoder-modifier :right :operator-gestures? true
                              :button-bindings {:right :cue-gesture}}
                       (= :mpe mode) (assoc :zone {:manager-channel 0 :member-channels [1]}
                                            :mpe-note-cells {40 [0 0]}))
            {:keys [show log receive device]} (harness settings)]
        (try
          (swap! show launch-test-wash)
          (session/open! device)
          (@receive [0xb4 23 127])
          (@receive (conj pad 100))
          (@receive (conj pad 0))
          (is (= :instance/end (:op (first @log))))
          (is (= :releasing (get-in @show [:instances "0:1" :phase])))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest dedicated-temporary-button-does-not-enable-fine-adjustment
  (doseq [mode [:poly-aftertouch :mpe]]
    (testing (name mode)
      (let [views (atom [])
            display {:device :push-3 :input :view :open! (constantly :capture-display)
                     :render! (fn [_ view] (swap! views conj view)) :close! (fn [_])}
            settings (cond-> {:expression-mode mode :cue-gestures? true :display display
                              :temporary-encoder-modifier :right :operator-gestures? true
                              :button-bindings {:blackout :shift :right :page-right}
                              :authority {:operator-id :push-3-test}}
                       (= :mpe mode) (assoc :zone {:manager-channel 0 :member-channels [1]}
                                            :mpe-note-cells {40 [0 0]}))
            {:keys [show receive device]} (harness settings)
            level #(get-in @show [:instances "0:1" :params :level])]
        (try
          (swap! show assoc :rig {:fixtures [{:id :light :channels {:pan [1 2]}}]})
          (swap! show assoc-in [:registry :effects :wash :outputs] {:pan {:op :param :key :level}})
          (swap! show launch-test-wash)
          (session/open! device)
          (@receive [0xb4 23 127])
          (is (false? (:fine? (peek @views))))
          (@receive [0x92 9 127])
          (@receive [0xb2 19 1])
          (is (= 0.51 (level)))
          (@receive [0x82 9 0])
          (is (= 0.5 (level)))
          (@receive [0xb4 22 127])
          (is (true? (:fine? (peek @views))))
          (@receive [0xb4 23 0])
          (is (true? (:fine? (peek @views))))
          (@receive [0xb4 22 0])
          (is (false? (:fine? (peek @views))))
          (is (empty? (:errors (session/snapshot device))))
          (finally (session/close! device)))))))

(deftest tethered-display-follows-captured-controls-and-mpe-selection
  (doseq [[profile-options note] [[{} [0x93 12 100]]
                                  [{:expression-mode :mpe :zone {:manager-channel 0 :member-channels [1 2]}
                                    :mpe-note-cells {40 [0 0]}} [0x91 40 100]]]]
    (let [show (atom (initial-model)) receive (atom nil) views (atom []) lifecycle (atom [])
          surface {:device :push-3 :input :view :open! #(do (swap! lifecycle conj :acquire) :usb)
                   :render! (fn [_ view] (swap! views conj view))
                   :close! (fn [_] (swap! lifecycle conj :release))}
          device (push/connect!
                   (merge options profile-options
                          {:button-bindings {:blackout :display/simulator :right :display/camera}
                           :display surface :session-id "tethered-push" :now-ms! (constantly 0)
                           :model! #(deref show)
                           :dispatch! (fn [command]
                                        (let [ack (model/apply-command @show command)]
                                          (reset! show (:model ack)) ack))
                           :transport {:open! #(do (reset! receive %) :midi)
                                       :send! (fn [_ _] (throw (ex-info "Unexpected MIDI output" {})))
                                       :close! (fn [_])}}))]
      (try
        (is (= :ready (:status (last @views))))
        (session/refresh! device)
        (is (= 1 (count @views)))
        (@receive note)
        (is (= :held (get-in (last @views) [:cue :id])))
        (is (= (:params (get-in @show [:instances (:instance-id (last @views))]))
               (into {} (map (juxt :id :value)) (:parameters (last @views)))))
        (@receive [0xb4 22 127])
        (is (= :simulator (:display-mode (last @views))))
        (@receive [0xb4 23 127])
        (is (= :panorama (:camera (last @views))))
        (session/suspend! device)
        (session/resume! device)
        (is (= [:acquire :release :acquire] @lifecycle))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device)))
      (is (= [:acquire :release :acquire :release] @lifecycle)))))

(deftest displayed-fallback-instance-receives-encoder-edits
  (doseq [config [{} {:expression-mode :mpe :zone {:manager-channel 0 :member-channels [1 2]}
                      :mpe-note-cells {40 [0 0]}}]]
    (let [opts (assoc-in options [:layout :encoders :level :channel] 6)
          profile (push/profile (merge opts config {:display true}))
          m (initial-model)
          effect (get-in m [:registry :effects :wash])
          instance {:id :current :cue-id :held :effect-id :wash :order 1 :phase :running
                    :params {:level 0.5 :count 5} :definition effect}
          m (assoc-in m [:instances :current] instance)
          old-state (:initial-state profile)
          stale (if (:mpe old-state) (assoc-in old-state [:mpe :selected-instance] :ended)
                    (assoc old-state :selected-instance :ended))
          feedback ((:feedback profile) stale m {})
          raw [0xb6 19 1]
          edit ((:input profile) (:state feedback) ((:decode profile) raw) m {})]
      (is (= :current (get-in feedback [:display :instance-id])))
      (is (= :current (get-in edit [:commands 0 :instance-id])))
      (is (> (get-in edit [:commands 0 :value]) 0.5)))))

(deftest explicit-midi-reaches-the-repl-facade-through-both-input-options
  (doseq [port [:midi :transport]]
    (let [opened (atom [])
          capture {:open! (fn [_] (swap! opened conj :open) :midi)
                   :close! (fn [_] (swap! opened conj :close))}
          config (assoc options port capture :model! initial-model :now-ms! (constantly 0)
                        :session-id "manual-midi" :dispatch! (constantly {:status :accepted}))]
      (with-redefs [transports/midi-transport (fn [_] (throw (ex-info "Unexpected port enumeration" {})))]
        (devices/close! (devices/open-push-3! config)))
      (is (= [:open :close] @opened)))))

(defn- touch-display-harness [config model]
  (let [show (atom model) receive (atom nil) views (atom [])
        surface {:device :push-3 :input :view :open! (constantly :usb)
                 :render! (fn [_ view] (swap! views conj view)) :close! (fn [_])}
        device (push/connect!
                 (merge options config
                        {:display surface :session-id "push3-touches" :now-ms! (constantly 0)
                         :model! #(deref show)
                         :dispatch! (fn [command]
                                      (let [ack (model/apply-command @show command)]
                                        (reset! show (:model ack)) ack))
                         :transport {:open! #(do (reset! receive %) :midi)
                                     :send! (fn [_ _] (throw (ex-info "Unexpected MIDI output" {})))
                                     :close! (fn [_])}}))]
    {:show show :receive receive :views views :device device}))

(deftest simultaneous-touches-project-every-bound-parameter-in-stable-order
  (let [config {:layout (-> layout
                            (assoc-in [:encoders :count] {:channel 2 :controller 21})
                            (assoc-in [:encoder-touches :count] {:channel 2 :note 10}))
                :encoder-bindings (assoc (:encoder-bindings options) :count {:param :count})}
        {:keys [show receive views device]} (touch-display-harness config (initial-model))
        view #(last @views)]
    (try
      (@receive [0x93 12 100])
      (let [id (:instance-id (view))
            entry (fn [param] {:instance-id id :param param :component 0})]
        (is (= [:count :level] (mapv :param (:parameters (view)))))
        (is (= [] (:touched-parameters (view))))
        (@receive [0x92 9 127])
        (@receive [0x92 10 127])
        (testing "both touches are reported and the legacy key keeps the first in sorted order"
          (is (= [(entry :count) (entry :level)] (:touched-parameters (view))))
          (is (= (entry :count) (:touched-parameter (view))))
          (is (not-any? :encoder (:touched-parameters (view))) "Push 3 bindings name parameters, not bank slots"))
        (testing "touch order does not change the projected order"
          (@receive [0x82 9 0])
          (@receive [0x82 10 0])
          (@receive [0x92 10 127])
          (@receive [0x92 9 127])
          (is (= [(entry :count) (entry :level)] (:touched-parameters (view)))))
        (testing "releases remove their own entries"
          (@receive [0x82 10 0])
          (is (= [(entry :level)] (:touched-parameters (view))))
          (is (= (entry :level) (:touched-parameter (view)))))
        (testing "an instance going away clears its entries"
          (@receive [0x92 10 127])
          (@receive [0x83 12 0])
          (swap! show #(:model (model/apply-command % {:command-id "remove-touched" :show-id (:show-id %)
                                                       :epoch (:epoch %) :time-ms 0 :source {:adapter :web}
                                                       :op :instance/remove :instance-id id})))
          (session/refresh! device)
          (is (empty? (:instances @show)))
          (is (nil? (:touched-parameter (view))))
          (is (= [] (:touched-parameters (view))))))
      (finally (session/close! device)))))

(deftest encoder-touch-display-keeps-the-gesture-owner-when-selection-changes
  (doseq [gestures? [true false]]
    (let [views (atom [])
          display {:device :push-3 :input :view :open! (constantly :capture-display)
                   :render! (fn [_ view] (swap! views conj view)) :close! (fn [_])}
          {:keys [show log receive device]} (harness {:operator-gestures? gestures?
                                                     :authority {:operator-id :push-3-test}
                                                     :display display})
          view #(peek @views)
          level #(get-in @show [:instances % :params :level])
          touch (fn [id] {:instance-id id :param :level :component 0})]
      (try
        (session/open! device)
        (@receive [0x93 12 100])
        (let [a (:instance-id (view))]
          (@receive [0x92 9 127])
          (is (= [(touch a)] (:touched-parameters (view))))
          (@receive [0x93 13 100])
          (let [b (:instance-id (view))
                owner (if gestures? a b)]
            (is (not= a b))
            (is (= [:running :running] (mapv #(get-in @show [:instances % :phase]) [a b])))
            (is (= [(touch owner)] (:touched-parameters (view))))
            (is (= (touch owner) (:touched-parameter (view))))
            (@receive [0xb2 19 1])
            (is (= 0.51 (level owner)))
            (is (= 0.5 (level (if gestures? b a))))
            (is (= owner (:instance-id (peek @log))))
            (@receive [0x82 9 0])
            (is (= [] (:touched-parameters (view))))
            (is (nil? (:touched-parameter (view))))
            (when gestures?
              (is (= {:op :gesture/end :instance-id a} (select-keys (peek @log) [:op :instance-id]))))
            (@receive [0x92 9 127])
            (is (= [(touch b)] (:touched-parameters (view))))
            (@receive [0x82 9 0])))
        (is (empty? (:errors (session/snapshot device))))
        (finally (session/close! device))))))

(deftest simultaneous-touches-are-capped-at-eight
  (let [params (mapv #(keyword (str "p" %)) (range 10))
        model (-> (initial-model)
                  (assoc-in [:registry :effects :wash :params]
                            (into {} (map (fn [k] [k {:type :number :default 0.5 :bounds [0 1]}])) params)))
        config {:layout (reduce (fn [l [i k]]
                                  (-> l (assoc-in [:encoders k] {:channel 2 :controller (+ 30 i)})
                                      (assoc-in [:encoder-touches k] {:channel 2 :note (+ 30 i)})))
                                (assoc layout :encoders {} :encoder-touches {})
                                (map-indexed vector params))
                :encoder-bindings (into {} (map (fn [k] [k {:param k}])) params)
                :pressure-param :p0 :touch-strip-param :p1}
        {:keys [receive views device]} (touch-display-harness config model)]
    (try
      (@receive [0x93 12 100])
      (doseq [i (reverse (range 10))] (@receive [0x92 (+ 30 i) 127]))
      (is (= (subvec params 0 8) (mapv :param (:touched-parameters (last @views)))))
      (is (= :p0 (get-in (last @views) [:touched-parameter :param])))
      (@receive [0x82 30 0])
      (is (= (subvec params 1 9) (mapv :param (:touched-parameters (last @views)))))
      (finally (session/close! device)))))

(deftest fixed-slots-project-the-bound-bank-and-edit-independent-compound-components
  (let [extras (mapv #(keyword (str "extra-" %)) (range 7))
        scalar {:type :number :default 0.5 :bounds [0 1]}
        show (-> (initial-model)
                 (update-in [:registry :effects :wash :params] into (zipmap extras (repeat scalar)))
                 (assoc-in [:registry :effects :wash :params :position] {:type :vector :size 3 :default [0.25 0.5 0.75] :bounds [0 1]})
                 (assoc-in [:registry :effects :wash :param-order] (into [:count] (concat extras [:level :position]))))
        controls [[:axis-left 1 {:param :position :component 2 :step 0.125}]
                  [:axis-mid 4 {:param :position :component 1 :step 0.125}]
                  [:axis-right 7 {:param :position :component 2 :step 0.125}]
                  [:level 6 {:param :level :step 0.125}]
                  [:count nil {:param :count}]
                  [:invalid-axis 0 {:param :position :component 9}]]
        config {:layout (reduce (fn [layout [i [id slot]]]
                                  (cond-> (-> layout
                                              (assoc-in [:encoders id] {:channel 2 :controller (+ 30 i)})
                                              (assoc-in [:encoder-touches id] {:channel 2 :note (+ 30 i)}))
                                    (some? slot) (assoc-in [:encoder-slots id] slot)))
                                (assoc layout :encoders {} :encoder-touches {})
                                (map-indexed vector controls))
                :encoder-bindings (into {} (map (fn [[id _ binding]] [id binding])) controls)}
        {:keys [receive views device] model :show} (touch-display-harness config show)
        view #(peek @views)
        midi! (fn [status i value] (@receive [status (+ 30 i) value]))
        values #(mapv (comp :value (partial get (:parameters (view)))) [1 4 6 7])]
    (try
      (@receive [0x93 12 100])
      (let [id (:instance-id (view))
            touch (fn [slot param component] {:instance-id id :param param :component component :encoder slot})]
        (is (= [nil :position nil nil :position nil :level :position] (mapv :param (:parameters (view)))))
        (is (= [nil 2 nil nil 1 nil 0 2] (mapv :component (:parameters (view)))))
        (is (= {:index 0 :count 1 :offset 0 :total 4} (:parameter-bank (view))))
        (doseq [i [3 2 1 0]] (midi! 0x92 i 127))
        (is (= [(touch 1 :position 2) (touch 4 :position 1) (touch 7 :position 2) (touch 6 :level 0)]
               (:touched-parameters (view))))
        (doseq [[i delta] [[0 1] [1 1] [2 127] [3 1]]] (midi! 0xb2 i delta))
        (is (= [[0.25 0.625 0.75] [0.25 0.625 0.75] 0.625 [0.25 0.625 0.75]] (values)))
        (midi! 0x82 0 0)
        (is (= [(touch 4 :position 1) (touch 7 :position 2) (touch 6 :level 0)] (:touched-parameters (view))))
        (is (= (touch 4 :position 1) (:touched-parameter (view))))
        (doseq [i [4 5]] (midi! 0x92 i 127) (midi! 0xb2 i feel/stepped-steps))
        (is (= 6 (get-in @model [:instances id :params :count])))
        (is (= [0.25 0.625 0.75] (get-in @model [:instances id :params :position])))
        (is (= [(touch 4 :position 1) (touch 7 :position 2) (touch 6 :level 0)] (:touched-parameters (view))))
        (@receive [0x93 13 100])
        (let [other (:instance-id (view))]
          (is (not= id other))
          (is (= [(touch 4 :position 1) (touch 7 :position 2) (assoc (touch 6 :level 0) :instance-id other)]
                 (:touched-parameters (view))))
          (midi! 0xb2 1 1)
          (is (= [0.25 0.75 0.75] (get-in @model [:instances id :params :position])))
          (is (= [0.25 0.5 0.75] (get-in @model [:instances other :params :position]))))
        (doseq [i [1 2 3 4 5]] (midi! 0x82 i 0))
        (is (= [] (:touched-parameters (view))))
        (is (nil? (:touched-parameter (view)))))
      (is (empty? (:errors (session/snapshot device))))
      (finally (session/close! device)))))

(defn- compound-gesture-harness [param schema]
  (let [controls [[:first 0] [:second 1] [:duplicate 0]]
        settings {:layout (assoc layout
                                 :encoder-slots {:first 0 :second 1 :duplicate 2}
                                 :encoder-touches {:first {:channel 2 :note 9} :second {:channel 2 :note 10}
                                                   :duplicate {:channel 2 :note 11}}
                                 :encoders {:first {:channel 2 :controller 19} :second {:channel 2 :controller 20}
                                            :duplicate {:channel 2 :controller 21}})
                  :encoder-bindings (into {} (map (fn [[id axis]] [id {:param param :component axis :step 0.125}]))
                                          controls)
                  :operator-gestures? true :authority {:operator-id :push-3-test}}
        {:keys [show] :as result} (harness settings)]
    (swap! show assoc-in [:registry :effects :wash :params param] schema)
    result))

(deftest touched-compound-axes-undo-independently-and-external-writes-invalidate-previews
  (let [{:keys [show receive device]} (compound-gesture-harness
                                      :position {:type :vector :size 3 :default [0.25 0.5 0.75] :bounds [0 1]})
        path [:instances "0:1" :params :position]
        value #(get-in @show path)
        history #(get-in @show [:control :edit-history])
        midi! (fn [bytes] (@receive bytes))
        command! (fn [id payload]
                   (let [result (model/apply-command @show
                                                    (merge {:command-id id :show-id (:show-id @show)
                                                            :epoch (:epoch @show) :source :test} payload)
                                                    {:operator-id :console})]
                     (reset! show (:model result))
                     (:ack result)))
        travel! (fn [id op & [node]]
                  (command! id (cond-> {:op op :expected-cursor (:cursor (history))
                                        :expected-history-position (:position (history))}
                                 node (assoc :node-id node))))]
    (try
      (session/open! device)
      (midi! [0x93 12 100])
      (midi! [0x92 10 127])
      (midi! [0xb0 57 127])
      (midi! [0x92 9 127])
      (midi! [0xb0 57 0])
      (midi! [0x92 11 127])
      (is (= :gesture-active (get-in (session/snapshot device) [:last-ack :code])))
      (midi! [0xb2 21 1])
      (midi! [0xb2 19 1])
      (midi! [0xb2 20 1])
      (midi! [0xb2 20 1])
      (is (= [0.375 0.75 0.75] (value)))
      (is (= :gesture-active (:code (command! "blocked-whole-edit" {:op :history/set-vector
                                                                      :instance-id "0:1" :param :position
                                                                      :control-id :studio
                                                                      :expected-value (value)
                                                                      :value [0 0 0]}))))
      (midi! [0x82 9 0])
      (midi! [0x82 11 0])
      (is (= [0.25 0.75 0.75] (value)))
      (midi! [0x82 10 0])
      (is (= [:instance-param "0:1" :position 1] (get-in (history) [:nodes 1 :target])))
      (is (= [0.5 0.75] ((juxt :before :after) (get-in (history) [:nodes 1]))))
      (is (= 0 (:history-cursor (travel! "undo-y" :history/undo))))
      (is (= [0.25 0.5 0.75] (value)))
      (is (= 1 (:history-cursor (travel! "redo-y" :history/redo 1))))
      (is (= [0.25 0.75 0.75] (value)))
      (midi! [0x92 11 127])
      (midi! [0xb2 21 1])
      (midi! [0x82 11 0])
      (is (= [0.375 0.75 0.75] (value)))
      (is (= 3 (:history-cursor (command! "whole-edit" {:op :history/set-vector :instance-id "0:1"
                                                       :param :position :control-id :studio
                                                       :expected-value [0.375 0.75 0.75] :value [0 0 0]}))))
      (is (= 0 (:history-cursor (travel! "select-root" :history/select 0))))
      (is (= [0.25 0.5 0.75] (value)))
      (is (= 1 (:history-cursor (travel! "select-y" :history/select 1))))
      (midi! [0xb0 57 127])
      (midi! [0x92 9 127])
      (midi! [0xb2 19 1])
      (midi! [0x93 13 100])
      (midi! [0x82 9 0])
      (is (= [0.25 0.75 0.75] (value)))
      (is (= [0.25 0.5 0.75] (get-in @show [:instances "0:2" :params :position])))
      (midi! [0x92 9 127])
      (midi! [0xb2 19 1])
      (is (= :accepted (:status (command! "automation" {:op :param/set :instance-id "0:2"
                                                        :param :position :value [0.4 0.7 0.2]}))))
      (midi! [0xb2 19 1])
      (is (= :history-conflict (get-in (session/snapshot device) [:last-ack :code])))
      (midi! [0x82 9 0])
      (is (= :history-conflict (get-in (session/snapshot device) [:last-ack :discarded])))
      (is (= [0.4 0.7 0.2] (get-in @show [:instances "0:2" :params :position])))
      (is (empty? (:open (history))))
      (finally (session/close! device)))))

(deftest component-at-an-integer-bound-keeps-its-original-numeric-representation
  (let [{:keys [show receive device]} (compound-gesture-harness
                                      :position {:type :vector :size 2 :default [0.0 0.5] :bounds [0 1]})
        midi! (fn [bytes] (@receive bytes))
        value #(get-in @show [:instances "0:1" :params :position])
        history #(get-in @show [:control :edit-history])]
    (try
      (session/open! device)
      (midi! [0x93 12 100])
      (midi! [0x92 9 127])
      (midi! [0xb2 19 127])
      (is (= [0.0 0.5] (value)))
      (midi! [0xb2 19 1])
      (is (= [0.125 0.5] (value)))
      (midi! [0xb2 19 127])
      (midi! [0x82 9 0])
      (is (= [0.0 0.5] (value)))
      (is (= [0 0] ((juxt :cursor :position) (history))))
      (finally (session/close! device)))))

(deftest compound-accent-restores-valid-range-and-exact-color-coordinates
  (doseq [[param schema initial temporary ordinary stale restored]
          [[:window {:type :range :bounds [0 1] :default [0.5 0.75]}
            [0.5 0.75] 126 124 [0.25 0.5] [0.5 0.5]]
           [:tint {:type :color :bounds [0 1] :default [0.75 0.75 0.75]}
            [0.75 0.75 0.75] 25 50 [0.5625 0.75 0.375] [0.75 0.375 0.375]]]]
    (testing (name param)
      (let [{:keys [show receive device]} (compound-gesture-harness param schema)
            value #(get-in @show [:instances "0:1" :params param])
            midi! (fn [bytes] (@receive bytes))]
        (try
          (session/open! device)
          (midi! [0x93 12 100])
          (is (= initial (value)))
          (midi! [0x92 10 127])
          (midi! [0xb0 57 127])
          (midi! [0x92 9 127])
          (midi! [0xb0 57 0])
          (midi! [0xb2 19 temporary])
          (midi! [0xb2 20 ordinary])
          (is (= stale (value)))
          (is (params/valid-value? schema (value)))
          (midi! [0x82 9 0])
          (is (= restored (value)))
          (is (params/valid-value? schema (value)))
          (session/close! device)
          (let [history (get-in @show [:control :edit-history])]
            (is (= 1 (:cursor history)))
            (is (= 1 (get-in history [:nodes 1 :target 3])))
            (is (empty? (:open history))))
          (finally (session/close! device)))))))

(deftest host-encoder-bindings-route-turns-to-the-host-and-report-the-touch
  (let [config {:layout (-> layout
                            (assoc-in [:encoders :look] {:channel 2 :controller 21})
                            (assoc-in [:encoder-touches :look] {:channel 2 :note 10})
                            (assoc-in [:buttons :shift] {:channel 4 :controller 24}))
                :encoder-bindings (assoc (:encoder-bindings options) :look {:target :host :control {:knob-id :look}})
                :button-bindings (assoc (:button-bindings options) :shift :shift)
                :host-encoder (fn [control detents fine? _model]
                                [{:op :test/turn :control control :detents detents :fine? fine?}])
                :operator-gestures? true}
        host (atom [])
        show (atom (initial-model)) receive (atom nil) views (atom [])
        device (push/connect!
                 (merge options config
                        {:display {:device :push-3 :input :view :open! (constantly :usb)
                                   :render! (fn [_ view] (swap! views conj view)) :close! (fn [_])}
                         :session-id "push3-host" :now-ms! (constantly 0) :model! #(deref show)
                         :schedule! nil
                         :dispatch! (fn [command]
                                      (if (= :test/turn (:op command))
                                        (do (swap! host conj (select-keys command [:control :detents :fine?]))
                                            {:status :accepted})
                                        (let [ack (model/apply-command @show command)]
                                          (reset! show (:model ack)) ack)))
                         :transport {:open! #(do (reset! receive %) :midi)
                                     :send! (fn [_ _] (throw (ex-info "Unexpected MIDI output" {})))
                                     :close! (fn [_])}}))
        view #(last @views)]
    (try
      (@receive [0x93 12 100])
      (let [id (:instance-id (view))]
        (testing "a touch reports the host control and opens no parameter gesture"
          (@receive [0x92 10 127])
          (is (= {:knob-id :look} (:touched-control (view))) "the host's control is the touched control")
          (is (= [] (:touched-parameters (view))))
          (is (empty? (:encoder-gestures (:local (session/snapshot device))))))
        (testing "turns go to the host with their detents, and Shift marks them fine"
          (@receive [0xb2 21 3])
          (@receive [0xb4 24 127])
          (@receive [0xb2 21 127])
          (@receive [0xb4 24 0])
          (is (= [{:control {:knob-id :look} :detents 3 :fine? false}
                  {:control {:knob-id :look} :detents -1 :fine? true}] @host)))
        (testing "parameters stay untouched and the lift clears the control"
          (is (= 0.5 (get-in @show [:instances id :params :level])))
          (@receive [0x82 10 0])
          (is (nil? (:touched-control (view)))))
        (is (empty? (:errors (session/snapshot device)))))
      (finally (session/close! device)))))

(deftest host-encoder-bindings-are-validated
  (let [host {:host-encoder (fn [& _] [])}]
    (doseq [[binding extra] [[{:target :host} host] [{:target :host :control {:a 1}} {}]
                             [{:target :host :control :a} host]
                             [{:target :host :control {:a 1} :param :level} host]
                             [{:target :host :control {:a 1} :step 1} host]
                             [{:target :master :control {:a 1}} host] [{:param :level :control {:a 1}} host]]]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Encoder bindings"
                            (push/profile (merge options extra {:encoder-bindings {:level binding}})))
          (pr-str binding)))
    (is (map? (push/profile (merge options host {:encoder-bindings {:level {:target :host :control {}}}}))))))
