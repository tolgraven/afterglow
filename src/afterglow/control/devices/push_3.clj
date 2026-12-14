(ns afterglow.control.devices.push-3
  "Push 3 User Mode controls over the shared semantic model. Addresses are
  captured explicitly. An optional tethered display consumes the shared Push view."
  (:require [afterglow.control.bindings :as bindings]
            [afterglow.control.codecs.push-3 :as codec]
            [afterglow.control.codecs.mpe :as mpe-codec]
            [afterglow.control.devices.encoder-gesture :as encoder-gesture]
            [afterglow.control.devices.held-pad-overlay :as held-overlay]
            [afterglow.control.edit-history :as history]
            [afterglow.control.devices.mpe :as mpe]
            [afterglow.control.devices.push-cue-gesture :as gesture]
            [afterglow.control.devices.push-launch :as launch]
            [afterglow.control.devices.push-view :as push-view]
            [afterglow.control.devices.session :as session]
            [afterglow.control.devices.transports :as transports]
            [afterglow.control.display :as display]
            [afterglow.control.devices.target-picker :as targets]
            [afterglow.control.pages :as pages]
            [afterglow.control.params :as params]
            [afterglow.control.parameter-edit :as edit]
            [afterglow.control.resolution :as resolution]
            [afterglow.control.views :as views]))

(def capabilities
  (assoc codec/capabilities :adapter :composable-session
         :controls #{:pad-cues :held-release :parameter-encoders :master-encoder
                     :parameter-pressure :parameter-touch-strip :page-scroll
                     :manual-handoff :reconnect :shift-fine}
         :feedback :semantic-view :display-protocol :tethered-descriptor-replay))

(defn- valid! [condition message data]
  (when-not condition (throw (ex-info message (assoc data :type ::invalid-options)))))

(def ^:private accent-address {:channel 0 :controller 57})

(def ^:private shift-address {:channel 0 :controller 49})

(def ^:private variation-actions
  #{:variation/cycle :variation/ratio-mode :variation/previous-page
    :variation/next-page :variation/record})

(defn- factory-button [{:keys [layout button-bindings] :as options} name address]
  (let [{:keys [buttons encoders]} layout
        members (::mpe-members options)]
    (when (and (map? layout) (or (some #(and (map? %) (seq %)) (vals layout)) (seq (:mpe-note-cells options)))
               (map? (get layout :buttons {})) (map? (get layout :encoders {}))
               (map? (get options :button-bindings {})))
      (let [captured (if (contains? buttons name) name
                         (some (fn [[id capture]] (when (= address capture) id)) buttons))]
        (cond
          captured (when (and (not (contains? button-bindings captured))
                              (not (contains? members (get-in buttons [captured :channel]))))
                     [captured layout])
          (or (contains? members (:channel address))
              (contains? button-bindings name)
              (some #{address} (vals encoders))) nil
          :else [name (assoc-in layout [:buttons name] address)])))))

(defn- shift-options [{:keys [button-bindings] :as options}]
  (if (and (map? button-bindings) (some #{:shift} (vals button-bindings)))
    options
    (if-let [[id layout] (factory-button options :shift shift-address)]
      (-> options (assoc :layout layout) (assoc-in [:button-bindings id] :shift))
      options)))

(defn- encoder-modifier-options [{:keys [operator-gestures? temporary-encoder-modifier button-bindings] :as options}]
  (when (some? temporary-encoder-modifier)
    (valid! (and (true? operator-gestures?) (keyword? temporary-encoder-modifier))
            "Temporary encoder edits require operator gestures and a captured User Mode button"
            {:temporary-encoder-modifier temporary-encoder-modifier}))
  (if (and operator-gestures?
           (or (nil? temporary-encoder-modifier) (= :shift temporary-encoder-modifier)
               (= :shift (get button-bindings temporary-encoder-modifier))
               (= shift-address (get-in options [:layout :buttons temporary-encoder-modifier]))
               (and (= :accent temporary-encoder-modifier) (not (get-in options [:layout :buttons :accent])))))
    (if-let [[id layout] (factory-button options :accent accent-address)]
      (assoc options :layout layout :temporary-encoder-modifier id)
      (dissoc options :temporary-encoder-modifier))
    options))

(defn- reset-interactions [state]
  (assoc (dissoc (targets/clear-selection state) :encoder-gestures :encoder-releases :encoder-touch-modes
                 :encoder-component-targets :encoder-remainders
                 :temporary-release-tails :temporary-release-time-ms :pad-overlay :pad-overlay-pads
                 :pad-overlay-generation :pad-overlay-frame :pad-overlay-projection :pad-overlay-presented
                 :pad-overlay-encoder :pad-overlay-host-target :pad-overlay-held-targets)
         :pads {} :holds {} :buttons #{} :dedicated-modifier-down? false :touches #{}
         :selected-instance nil :selected-cue nil :selection-token nil :shift-patch nil :last-display nil))

(defn- cue-at [state model [x y]]
  (let [[left bottom] (:origin state)
        id (pages/cue-id-at model (:page-id state) [(+ left x) (+ bottom y)])]
    (get-in model [:registry :cues id])))

(defn- release-pad [state key envelope]
  (if-let [pad (get-in state [:pads key])]
    (let [release (when-let [gesture (:gesture-id pad)]
                    (bindings/end-hold (:holds state) gesture envelope))]
      {:state (cond-> (update state :pads dissoc key) release (assoc :holds (:state release)))
       :commands (:commands release)})
    {:state state}))

(defn- press-pad [options state event model envelope]
  (let [key (:gesture-key event)]
    (if (get-in state [:pads key])
      {:state state}
      (if-let [cue (cue-at state model (:control-id event))]
        (let [mode (if (launch/requires-hold? options model cue)
                     :held
                     (or (:launch-mode options) (:launch-mode cue) (when (:held cue) :held) :persistent))
              token (:command-id envelope)
              active (last (filter #(= (:id cue) (:cue-id %)) (views/active-instances model)))
              state (-> state
                        (assoc :selected-cue (:id cue) :selection-token token
                               :selected-instance nil)
                        (assoc-in [:pads key] {:token token :mode mode}))
              metadata {:control/pad-key key :control/selection-token token}]
          (cond
            (= mode :held)
            (let [hold (bindings/begin-hold (:holds state) (:id cue) envelope (::grid options))]
              {:state (-> state (assoc :holds (:state hold))
                          (assoc-in [:pads key :gesture-id] (:gesture-id hold)))
               :commands (mapv #(-> (merge % metadata)
                                    (assoc-in [:launch :velocity] (:value event))) (:commands hold))})
            (and (= mode :persistent) active (nil? (:target-once state)))
            {:state (-> state (assoc :selected-instance (:id active))
                        (assoc-in [:pads key :instance-id] (:id active)))
             :commands [{:op :instance/end :instance-id (:id active)
                         :force? (= :releasing (:phase active))}]}
            :else
            {:state state :commands [(merge metadata {:op :cue/launch :cue-id (:id cue)
                                                      :launch {:mode mode :velocity (:value event)}})]}))
        ;; Remember presses on empty cells too. A subsequent page edit must not
        ;; turn a repeated pressure-like note-on into an unintended launch.
        {:state (assoc-in state [:pads key] {:mode :empty})}))))

(defn- numeric-parameter [model instance-id parameter]
  (let [instance (get-in model [:instances instance-id])
        schema (get-in instance [:definition :params parameter])
        value (get-in instance [:params parameter])]
    (when (and instance (= :running (:phase instance))
               (#{:number :integer} (:type schema)) (:bounds schema)
               (params/finite-number? value))
      {:instance instance :schema schema :value value})))

(defn- component-parameter [model instance-id param component]
  (let [instance (get-in model [:instances instance-id])
        schema (get-in instance [:definition :params param])
        value (get-in instance [:params param])]
    (when (and (= :running (:phase instance)) (edit/component-schema? schema component)
               (params/valid-value? schema value))
      {:instance instance :schema schema :value value})))

(defn- bounded-value [schema value]
  (let [value (bindings/clamp value (:bounds schema))]
    (if (= :integer (:type schema)) (long (Math/round (double value))) value)))

(defn- parameter-command [model instance-id parameter transform]
  (when-let [{:keys [schema value]} (numeric-parameter model instance-id parameter)]
    (let [next-value (bounded-value schema (transform value (:bounds schema) schema))]
      (when (not= value next-value)
        {:op :param/set :instance-id instance-id :param parameter :value next-value}))))

(defn- shift-held? [options state]
  (some #(= :shift (get-in options [:button-bindings %])) (:buttons state)))

(defn- release-encoder [state control-id time-ms]
  (let [mode (get-in state [:encoder-touch-modes control-id])
        touched? (contains? (:touches state) control-id)
        state (cond-> (update state :touches disj control-id)
                (contains? (:encoder-component-targets state) control-id)
                (update :encoder-component-targets dissoc control-id)
                mode (update :encoder-touch-modes dissoc control-id)
                ;; A stepped value's part-turn starts again with the next touch.
                (contains? (:encoder-remainders state) control-id) (update :encoder-remainders dissoc control-id)
                (= :temporary mode) (encoder-gesture/start-temporary-tail control-id time-ms))]
    (encoder-gesture/release state control-id time-ms touched?)))

(defn- touch-encoder [options state {:keys [control-id pressed?]} model envelope]
  (let [mode (get-in state [:encoder-touch-modes control-id])
        touched? (or (contains? (:touches state) control-id) (= :temporary mode))]
    (cond
      (= pressed? touched?) {:state state}
      (not pressed?) (release-encoder state control-id (:time-ms envelope))
      :else
      (let [{:keys [param component]} (get-in options [:encoder-bindings control-id])
            instance-id (:selected-instance state)
            compound? (some? (component-parameter model instance-id param component))
            temporary? (and param (:dedicated-modifier-down? state))
            ;; A new touch starts a stepped value's part-turn again, whatever the last lift did.
            state (cond-> (update (update state :touches conj control-id) :encoder-remainders dissoc control-id)
                    compound?
                    (assoc-in [:encoder-component-targets control-id] {:instance-id instance-id :param param :component component})
                    (and param (:temporary-encoder-modifier options))
                    (assoc-in [:encoder-touch-modes control-id] (if temporary? :temporary :ordinary))
                    (contains? (:temporary-release-tails state) control-id)
                    (update :temporary-release-tails dissoc control-id))]
        (if (and (:operator-gestures? options) param
                 (or compound? (and (zero? (or component 0)) (numeric-parameter model instance-id param))))
          (encoder-gesture/start state control-id
                                 (cond-> {:instance-id instance-id :param param :encoder control-id}
                                   compound? (assoc :component component ::encoder-gesture/component component))
                                 envelope (boolean temporary?))
          {:state state})))))

(declare turn-parameter*)

(def coarse-steps
  "Encoder steps across a continuous parameter's whole range when its
  binding declares no :step (a schema :step is not used for turning). A Push encoder sends about 210 steps a turn, so a full
  sweep is about half a turn; Live's 7-bit Push mapping is near this
  (about 128 steps, unmeasured)."
  100)

(def fine-factor
  "Shift makes a continuous edit this many times finer, as Live's Push
  script (FINE_GRAINED_CONTINUOUS_MAPPING_SENSITIVITY 0.01), but never finer
  than one DMX code of the patch: finer changes nothing on the rig."
  100)

(def stepped-steps
  "Encoder steps per value of a stepped parameter, as Live's Push script
  (QUANTIZED_MAPPING_SENSITIVITY 1/15). Each encoder keeps its remainder."
  15)

(def stepped-values
  "An integer parameter with at most this many values steps like an option
  list; a wider one turns as a continuous one."
  32)

(defn- stepped?
  "True for a short integer range, or a schema the host's :stepped? marks
  (a musical number its :parameter-editor moves one place per whole value)."
  [options schema]
  (let [[low high] (:bounds schema)]
    (or (and (= :integer (:type schema)) (number? low) (number? high)
             (< (- (double high) (double low)) stepped-values))
        (boolean (when-let [host (:stepped? options)] (host schema))))))

(defn- accumulate
  "[state whole] for delta encoder steps on a stepped target: whole values
  to move now, the rest kept per encoder while it stays on that target."
  [state control-id target delta]
  (let [{previous :target steps :steps} (get-in state [:encoder-remainders control-id])
        ;; Whole encoder steps, so 15 single steps make exactly one value.
        total (+ (if (= previous target) (or steps 0) 0) (long delta))
        whole (quot total stepped-steps)]
    [(assoc-in state [:encoder-remainders control-id] {:target target :steps (rem total stepped-steps)}) whole]))

(defn- turn-parameter
  [options state model instance-id {:keys [param step component] :as binding} delta fine? component-sample?]
  (let [numeric (when (zero? (or component 0)) (numeric-parameter model instance-id param))
        stepped (when (and numeric (not step) (stepped? options (:schema numeric)) (::control-id binding))
                  (accumulate state (::control-id binding) [instance-id param] delta))]
    (if stepped
      (let [[low high] (:bounds (:schema numeric))
            result (if (zero? (second stepped))
                     {:state (first stepped) :commands []}
                     (turn-parameter* options (first stepped) model instance-id binding (second stepped) false component-sample?))
            value (or (some #(when (= :param/set (:op %)) (:value %)) (:commands result)) (:value numeric))
            steps (get-in result [:state :encoder-remainders (::control-id binding) :steps] 0)]
        ;; A part-turn pushing past the bound the value now rests on starts
        ;; again, so turning back always takes 15 steps. The value is compared,
        ;; not value + whole: a host's places need not be one unit apart.
        (cond-> result
          (and (:state result) (number? value)
               (or (and (number? high) (>= value high) (pos? steps)) (and (number? low) (<= value low) (neg? steps))))
          (assoc-in [:state :encoder-remainders (::control-id binding) :steps] 0)))
      (turn-parameter* options state model instance-id binding delta fine? component-sample?))))

(defn- turn-parameter*
  [{:keys [parameter-editor]} state model instance-id {:keys [param step component]} delta fine? component-sample?]
  (let [numeric (when (zero? (or component 0)) (numeric-parameter model instance-id param))]
    (if-let [{:keys [instance schema value]} (or numeric (component-parameter model instance-id param component))]
      (let [[cache bits] (when fine? (edit/patch-step (:shift-patch state) model instance param))
            edit-options {:mode :relative :component (or component 0) :fine? fine? :dmx-bits bits}
            custom (when parameter-editor (parameter-editor model instance param delta edit-options))
            coordinates (when component-sample?
                          (history/component-values (get-in model [:control :edit-history])
                                                    [:instance-param instance-id param] schema value))
            edit-options (cond-> edit-options
                           component-sample? (assoc :component-value? true :coordinates coordinates))
            current-value (if component-sample? (nth coordinates component) value)
            [low high] (:bounds schema)
            next-value (cond
                         custom (cond component-sample? (nth (edit/component-values schema (:value custom)) component)
                                      numeric (bounded-value schema (:value custom))
                                      :else (:value custom))
                         (not numeric) (edit/edit (cond-> schema step (assoc :step step)) value delta edit-options)
                         :else (let [coarse (or step (if (= :integer (:type schema)) 1 (/ (- high low) (double coarse-steps))))
                                     ;; Never finer than a code the rig shows, never coarser than no Shift.
                                     increment (if (and fine? (not= :integer (:type schema)))
                                                 (min coarse (max (/ coarse fine-factor) (or (resolution/fine-step bits [low high]) 0.0)))
                                                 coarse)]
                                 (bounded-value schema (+ value (* delta increment)))))
            unchanged? (if component-sample? (== current-value next-value) (= current-value next-value))]
        {:state (cond-> state fine? (assoc :shift-patch cache))
         :commands (if unchanged? [] [{:op :param/set :instance-id instance-id :param param :value next-value}])})
      {:state state})))

(defn- encoder [options state {:keys [control-id delta]} model envelope]
  (let [{:keys [target step control] :as binding} (get-in options [:encoder-bindings control-id])
        fine? (boolean (shift-held? options state))
        active (encoder-gesture/active state control-id)
        component-target (get-in state [:encoder-component-targets control-id])
        mode (get-in state [:encoder-touch-modes control-id])]
    (cond
      (zero? delta) {:state state}
      (= target :master)
      (let [increment (or step 0.01) value (bindings/clamp (+ (:master model) (* delta (if fine? (/ increment 10) increment))) [0 1])]
        {:state state :commands (if (= value (:master model)) [] [{:op :master/set :value value}])})
      (= target :host)
      {:state state :commands (vec ((:host-encoder options) control delta fine? model))}
      active (encoder-gesture/edit state active
               #(turn-parameter options state model (:instance-id active)
                                (merge binding (select-keys active [:param :component]) {::control-id control-id}) delta fine?
                                (and (= :accepted (:status active)) (some? (::encoder-gesture/component active)))))
      (or (= :temporary mode)
          (and (nil? mode) (:dedicated-modifier-down? state))
          (contains? (:temporary-release-tails state) control-id)
          (encoder-gesture/after-release? state control-id (:time-ms envelope))) {:state state}
      :else (turn-parameter options state model (or (:instance-id component-target) (:selected-instance state))
                            (assoc binding ::control-id control-id) delta fine? false))))

(defn- expression [options state event model]
  (let [poly? (= :poly-pressure (:type event))
        enabled? (case (:type event)
                   :poly-pressure (= :poly-aftertouch (:expression-mode options))
                   :mono-pressure (= :mono-aftertouch (:expression-mode options))
                   :touch-strip true)
        parameter (get options (if (= :touch-strip (:type event)) :touch-strip-param :pressure-param))
        instance-id (if poly? (get-in state [:pads (:gesture-key event) :instance-id])
                       (:selected-instance state))
        command (when (and enabled? parameter instance-id)
                  (parameter-command model instance-id parameter
                    (fn [_ bounds _] (bindings/scale (:value event) [0 1] bounds))))]
    {:state state :commands (if command [command] [])}))

(defn- set-held-button [options state id down?]
  (if (= id (:temporary-encoder-modifier options))
    (assoc state :dedicated-modifier-down? down?)
    (cond-> (update state :buttons (if down? conj disj) id)
      (and (not down?) (= :shift (get-in options [:button-bindings id]))) (dissoc :shift-patch))))

(def ^:private selection-actions
  {:effect-selection/solo :solo :effect-selection/mute :mute})

(defn- default-selection-bindings [{:keys [button-bindings layout effect-selection? effect-selection-reserved-buttons
                                           temporary-encoder-modifier] :as options}]
  (if (and (not (false? effect-selection?)) (map? (get options :button-bindings {})))
    (reduce-kv (fn [configured action id]
                 (let [address (get-in layout [:buttons id])]
                   (cond-> configured
                     (and address (not (#{shift-address accent-address} address))
                          (not= id temporary-encoder-modifier)
                          (not= id (get-in options [:pad-overlay :host-button]))
                          (not (contains? effect-selection-reserved-buttons id))
                          (not (contains? (::mpe-members options) (:channel address)))
                          (not (contains? button-bindings id))
                          (not (some #{action} (vals button-bindings))))
                     (assoc-in [:button-bindings id] action))))
               options selection-actions)
    options))

(defn- button [options state event model]
  (let [id (:control-id event) down? (:pressed? event)
        previously-down? (contains? (:buttons state) id)
        state (set-held-button options state id down?)
        [x y] (:origin state)]
    (if (and down? (not previously-down?) (not= id (:temporary-encoder-modifier options)))
      (let [action (get-in options [:button-bindings id])]
        (if (display/action? action) {:state (display/apply-action state model action)}
        (case action
        :blackout {:state state :commands [{:op :blackout/set :value (not (:blackout? model))}]}
        :transport {:state state :commands [{:op :transport/set :transport {:playing? (not (get-in model [:transport :playing?]))}}]}
        (:effect-selection/solo :effect-selection/mute)
        (let [command (push-view/effect-selection-command state model (selection-actions action) (shift-held? options state))]
          (cond-> {:state state} command (assoc :commands [command])))
        :target-picker {:state (targets/toggle state (:target-search options) model)}
        :page-left {:state (if (:target-picker state) (targets/page state -1) (assoc state :origin [(max 0 (- x 8)) y]))}
        :page-right {:state (if (:target-picker state) (targets/page state 1) (assoc state :origin [(+ x 8) y]))}
        :page-up {:state (assoc state :origin [x (+ y 8)])}
        :page-down {:state (assoc state :origin [x (max 0 (- y 8))])}
        :suspend {:state state :lifecycle :suspend}
        {:state state})))
      {:state state})))

(defn- input [options state event model envelope]
  (let [state (encoder-gesture/observe-temporary-tails state (:time-ms envelope))]
    (case (:type event)
      :pad (let [key (:gesture-key event)]
             (cond
               (contains? (:picker-pads state) key)
               {:state (if (:pressed? event) state (targets/release-pad state key))}
               (not (:pressed? event)) (release-pad state key envelope)
               (:target-picker state) {:state (targets/pad state key (:control-id event))}
               :else (targets/launch state (press-pad options state event model envelope))))
      :encoder (encoder options state event model envelope)
      :encoder-touch (touch-encoder options state event model envelope)
      (:poly-pressure :mono-pressure :touch-strip) (expression options state event model)
      :button (button options state event model)
      {:state state})))

(defn- gesture-result [state result]
  (let [next-gesture (:state result)
        selection (:selection next-gesture)]
    (assoc result :state
           (cond-> (assoc state :cue-gesture next-gesture)
             (not= (get-in state [:cue-gesture :selection]) selection)
             (assoc :selected-cue (:cue-id selection) :selected-instance (:instance-id selection))
             (:target-consumed? result) (dissoc :target-once)))))

(defn- gesture-step [options state event model envelope]
  (gesture-result state
    (gesture/step (::gesture options) (:cue-gesture state) event
                  (assoc (select-keys state [:page-id :origin])
                         :pressed-buttons (:buttons state)
                         :target-selector (get-in state [:target-once :selector]))
                  model envelope)))

(defn- gesture-pad [options state event model envelope]
  (let [{:keys [gesture-key pressed? cell]} event]
    (cond
      (contains? (:picker-pads state) gesture-key)
      {:state (if pressed? state (targets/release-pad state gesture-key))}

      (and pressed? cell (:target-picker state)
           (not (contains? (get-in state [:cue-gesture :pads]) gesture-key)))
      {:state (targets/pad state gesture-key cell)}

      :else (gesture-step options state event model envelope))))

(defn- gesture-axis [options state key axis value model envelope]
  (gesture-step options state {:type :axis :gesture-key key :axis axis :value value} model envelope))

(defn- gesture-input [options state event model envelope]
  (case (:type event)
    :pad (gesture-pad options state (assoc event :cell (:control-id event)) model envelope)
    :poly-pressure (if (= :poly-aftertouch (:expression-mode options))
                     (gesture-axis options state (:gesture-key event) :pressure (:value event) model envelope)
                     {:state state})
    :mono-pressure (let [pads (keys (get-in state [:cue-gesture :pads]))]
                     (if (and (= :mono-aftertouch (:expression-mode options)) (= 1 (count pads))
                              (empty? (:picker-pads state)))
                       (gesture-axis options state (first pads) :pressure (:value event) model envelope)
                       {:state state}))
    :button (let [result (input options state event model envelope)
                  page (juxt :page-id :origin)]
              (if (= (page state) (page (:state result)))
                result
                (assoc result :state (:state (gesture-step options (:state result) {:type :context} model envelope)))))
    (input options state event model envelope)))

(defn- live-pad? [state key]
  (or (contains? (:pads state) key)
      (contains? (get-in state [:cue-gesture :pads]) key)
      (contains? (:picker-pads state) key)))

(defn- browse-overlay [state selection generation]
  (-> state
      (assoc :pad-overlay selection :pad-overlay-generation generation)
      (dissoc :pad-overlay-frame :pad-overlay-presented :pad-overlay-encoder :pad-overlay-host-target)))

(defn- overlay-positions [{:keys [expression-mode layout mpe-note-cells]}]
  (if (= :mpe expression-mode) (vals mpe-note-cells) (keys (:pads layout))))

(defn- overlay-encoder [{:keys [pad-overlay encoder-bindings] :as options} underlying
                        state {:keys [control-id pressed?] :as event} model envelope]
  (let [result (underlying state event model envelope)
        generation (:command-id envelope)]
    (cond
      (and (not pressed?) (= control-id (:pad-overlay-encoder state)))
      (let [edit (:edit-encoder pad-overlay)
            commands (when edit (:commands (edit (:pad-overlay state) event)))]
        (cond-> (update result :state browse-overlay nil generation)
          (seq commands) (update :commands (fnil into [])
                                 (map #(merge % (select-keys envelope [:show-id :epoch])) commands))))

      (and pressed? (nil? (:pad-overlay-generation state)) (not (:target-picker state))
           (not (:dedicated-modifier-down? state)) (not (contains? (:touches state) control-id))
           (nil? (get-in result [:state :encoder-component-targets control-id])))
      (let [param (get-in encoder-bindings [control-id :param])
            instance-id (:selected-instance state)]
        (if-let [selection (when (and param instance-id)
                             ((:open-encoder pad-overlay) model instance-id param (overlay-positions options)))]
          (update result :state #(assoc (browse-overlay % selection generation) :pad-overlay-encoder control-id))
          result))

      :else result)))

(defn- overlay-transition [{:keys [pad-overlay button-bindings layout]}
                           state event model envelope]
  (let [selection (:pad-overlay state)
        open-held? (and (nil? selection) (= :host/overlay-toggle (:action event)))
        context (cond-> {:presented (:pad-overlay-presented state)
                         :selected-instance (:selected-instance state)
                         :record? (some #(= :variation/record (button-bindings %)) (:buttons state))}
                  (:host-button pad-overlay) (assoc :held-targets (held-overlay/held-targets state model)
                                                    :pad-positions (vec (sort-by (juxt second first) (keys (:pads layout))))))
        response ((:input pad-overlay) selection event model context)
        host-target (if open-held? (get (:held-targets context) (:hold-encoder response))
                        (:pad-overlay-host-target state))
        change (when (or (not open-held?) (and host-target (:state response))) response)
        next-selection (:state change selection)
        prior (:pad-overlay-projection state)
        next-projection (when (and (not= selection next-selection) next-selection
                                   (#{:pad :pad-axis :pad-lift} (:type event)) (:pad-overlay-presented state)
                                   (:stable-pad-choices? prior))
                          ((:project pad-overlay) next-selection model prior))
        result {:state (cond
                         (= selection next-selection) state
                         (and (:stable-pad-choices? next-projection)
                              (= (:view next-projection) (:pad-overlay-presented state)))
                         (assoc state :pad-overlay next-selection :pad-overlay-projection next-projection)
                         :else
                         (cond-> (browse-overlay state next-selection (:command-id envelope))
                           (and next-selection (:pad-overlay-encoder state))
                           (assoc :pad-overlay-encoder (:pad-overlay-encoder state))
                           (and next-selection host-target) (assoc :pad-overlay-host-target host-target)))
                :commands (mapv #(merge % (select-keys envelope [:show-id :epoch])) (:commands change))}
        owner (when (:encoder-sample? change)
                (encoder-gesture/active state (:pad-overlay-encoder state)))]
    (if owner
      (encoder-gesture/edit (:state result) owner (constantly result) (:sample-context change))
      result)))

(defn- overlay-mono-input [underlying state event model envelope]
  (let [channel (:channel event)
        on-channel? #(= channel (first %))
        pads (or (get-in state [:cue-gesture :pads]) (:pads state))
        live (filter (comp on-channel? key) pads)]
    (cond
      (some on-channel? (:pad-overlay-pads state)) {:state state}
      (nil? (:pad-overlay-generation state)) (underlying state event model envelope)
      (not= 1 (count live)) {:state state}
      (:cue-gesture state) (underlying state event model envelope)
      :else (assoc (underlying (assoc state :selected-instance (:instance-id (val (first live))))
                               event model envelope)
                   :state state))))

(defn- held-overlay-touch [{:keys [encoder-bindings] :as options} underlying state
                           {:keys [control-id pressed?] :as event} model envelope]
  (let [owned-lift? (and (not pressed?) (= control-id (get-in state [:pad-overlay-host-target :encoder])))
        result (if (get-in options [:pad-overlay :open-encoder])
                 (overlay-encoder options underlying state event model envelope)
                 (underlying state event model envelope))
        next-state (:state result)
        owner (encoder-gesture/active next-state control-id)
        binding (get encoder-bindings control-id)
        target (when (and (contains? (:touches next-state) control-id)
                          (not= :temporary (get-in next-state [:encoder-touch-modes control-id])))
                 (or owner (get-in next-state [:encoder-component-targets control-id])
                     (when (and (zero? (or (:component binding) 0))
                                (numeric-parameter model (:selected-instance state) (:param binding)))
                       {:instance-id (:selected-instance state) :param (:param binding)})))]
    (update result :state
            (fn [state]
              (cond-> (held-overlay/remember-touch state control-id pressed? target owner)
                owned-lift? (browse-overlay nil (:command-id envelope)))))))

(defn- overlay-input [{:keys [button-bindings pad-overlay encoder-bindings] :as options} underlying
                      state {:keys [type control-id gesture-key pressed?] :as event}
                      model envelope]
  (let [active? (some? (:pad-overlay-generation state))
        captured (:pad-overlay-pads state)
        action (get button-bindings control-id)]
    (cond
      (and (= :encoder-touch type) (:host-button pad-overlay))
      (held-overlay-touch options underlying state event model envelope)

      (and (= :encoder-touch type) (:open-encoder pad-overlay))
      (overlay-encoder options underlying state event model envelope)

      (and (= :encoder type) (= control-id (:pad-overlay-encoder state)) (:edit-encoder pad-overlay))
      (if-let [edited ((:edit-encoder pad-overlay) (:pad-overlay state)
                       (assoc event :fine? (boolean (shift-held? options state))
                                    :step (get-in encoder-bindings [control-id :step])))]
        {:state (assoc state :pad-overlay (:state edited))}
        (underlying state event model envelope))

      ;; A pad's owner is fixed at note-on, even after leaving the overlay.
      (and (= :pad type) (contains? captured gesture-key))
      {:state (cond-> state (not pressed?) (update :pad-overlay-pads disj gesture-key))}

      (and (= :poly-pressure type) (contains? captured gesture-key))
      {:state state}

      (and (= :pad type) pressed? active? (not (live-pad? state gesture-key)))
      (let [state (update state :pad-overlay-pads (fnil conj #{}) gesture-key)]
        (if (and (:pad-overlay-presented state) (held-overlay/live? state model)
                 (some #(= control-id (:position %)) (get-in state [:pad-overlay-frame :display :cells])))
          (overlay-transition options state {:type :pad :position control-id} model envelope)
          {:state state}))

      ;; Channel pressure cannot distinguish a held overlay pad from a live pad.
      (= :mono-pressure type)
      (overlay-mono-input underlying state event model envelope)

      (and (= :button type) (= control-id (:host-button pad-overlay)))
      (let [edge? (and pressed? (not (contains? (:buttons state) control-id)))
            state (set-held-button options state control-id pressed?)]
        (if (and edge? (not (:target-picker state))
                 (if active?
                   (and (:pad-overlay-host-target state) (:pad-overlay-presented state)
                        (held-overlay/live? state model))
                   (seq (held-overlay/held-targets state model))))
          (overlay-transition options state (held-overlay/button-event control-id) model envelope)
          {:state state}))

      (and (= :button type) (variation-actions action))
      (let [edge? (and pressed? (not (contains? (:buttons state) control-id)))
            state (set-held-button options state control-id pressed?)]
        (if (and edge? (not (:target-picker state))
                 (nil? (:pad-overlay-encoder state)) (nil? (:pad-overlay-host-target state))
                 (or (= :variation/cycle action) (:pad-overlay-presented state))
                 ;; A second cycle during closing must wait for the live view.
                 (or (not active?) (:pad-overlay state)))
          (overlay-transition options state {:type :button :action action} model envelope)
          {:state state}))

      ;; The owner of the visible grid gets its complete interaction.
      (and active? (= :button type)
           (or (#{:target-picker :page-left :page-right :page-up :page-down} action)
               (display/action? action)))
      {:state (set-held-button options state control-id pressed?)}

      :else (underlying state event model envelope))))

(defn- mpe-pad-owner [state {:keys [channel note]}]
  (some (fn [[owner-channel owner-note :as voice-id]]
          (when (and (= channel owner-channel) (= note owner-note)) voice-id))
        (:pad-overlay-pads state)))

(defn- overlay-mpe-input [options state {:keys [type voice-id channel note axis reason] :as event} model envelope]
  (let [position (get (:mpe-note-cells options) note)
        present? (:pad-overlay-presented state)
        owner (mpe-pad-owner state event)]
    (cond
      ;; The decoder replaces its voice on a duplicate note-on. The physical
      ;; pad remains held, so keep its draft owner through both events.
      (and owner (or (= :note-on type) (= :retrigger reason)))
      {:state state}

      (and (= :note-on type) (:pad-overlay-generation state))
      (let [state (update state :pad-overlay-pads (fnil conj #{}) voice-id)]
        (if (and position present? (some #(= position (:position %)) (get-in state [:pad-overlay-frame :display :cells])))
          (overlay-transition options state {:type :pad :position position :voice-id voice-id} model envelope)
          (cond-> {:state state}
            (and present? (nil? position))
            (assoc :diagnostic {:code :unmapped-overlay-note :note note :channel channel}))))

      (and (= :note-off type) owner)
      (let [state (update state :pad-overlay-pads disj owner)]
        (if present?
          (overlay-transition options state {:type :pad-lift :voice-id owner} model envelope)
          {:state state}))

      (and (= :axis type) owner)
      (if (and present? (#{:glide :slide} axis))
        (overlay-transition options state (assoc event :type :pad-axis :voice-id owner) model envelope)
        {:state state}))))

(defn- apply-mpe-control-result [state commands {controls :state emitted :commands :keys [diagnostic]}]
  {:state (cond-> (assoc state :controls controls)
            diagnostic (update :mpe mpe/diagnose [diagnostic]))
   :commands (into commands emitted)})

(defn- display-presented [state view]
  (let [{:keys [generation projection display] :as frame} (::overlay-frame (meta view))]
    (if (and generation (= frame (:pad-overlay-frame state)))
      (cond
        (and projection (= display (:pad-overlay view)) (= :parameters (:display-mode view)))
        (assoc state :pad-overlay-presented projection)
        (and (nil? projection) (nil? (:pad-overlay view)))
        (dissoc state :pad-overlay-generation :pad-overlay-frame)
        :else (dissoc state :pad-overlay-presented))
      state)))

(defn- midi-channel [bytes]
  (let [status (first bytes)]
    (when (and (integer? status) (<= 0x80 status 0xef)) (bit-and status 0x0f))))

(defn- stale-mpe-input [zone fallback state bytes envelope]
  (if (contains? (:member-channels zone) (midi-channel bytes))
    (let [{decoder :state :keys [events]} (mpe-codec/advance zone (get-in state [:mpe :decoder]) bytes)]
      ;; A packet crossing an epoch can only settle physical ownership. It
      ;; cannot pick a swatch or launch a cue in the replacement show.
      (reduce (fn [state {:keys [type voice-id reason] :as event}]
                (let [owner (mpe-pad-owner (:controls state) event)]
                  (cond
                    (and (= :note-on type) (nil? owner))
                    (update-in state [:controls :pad-overlay-pads] (fnil conj #{}) voice-id)
                    (and (= :note-off type) owner (not= :retrigger reason))
                    (update-in state [:controls :pad-overlay-pads] disj owner)
                    :else state)))
              (assoc-in state [:mpe :decoder] decoder) events))
    (if fallback (fallback state bytes envelope) state)))

(defn- with-pad-overlay [{:keys [input reset-model stale-input] :as profile}
                         {:keys [button-bindings expression-mode zone pad-overlay] :as options}]
  (let [host-button (:host-button pad-overlay)
        overlay-button? #(or (= host-button %) (variation-actions (button-bindings %)))]
    (cond-> (-> profile (update-in [:capabilities :controls] conj :pad-overlay)
                (assoc :fence-captured-commands? true :unique-command-prefix? true))
      (= :mpe expression-mode)
      (assoc :display-presented (fn [state view] (update state :controls display-presented view))
             :stale-input (partial stale-mpe-input (mpe-codec/compile-zone zone) stale-input)
             :reset-model (fn [state]
                            (let [next (reset-model state)
                                  controls (:controls state)]
                              (cond-> (assoc-in next [:mpe :decoder] (get-in state [:mpe :decoder]))
                                (seq (:pad-overlay-pads controls))
                                (assoc-in [:controls :pad-overlay-pads] (:pad-overlay-pads controls))
                                (:pad-overlay-generation controls)
                                (update :controls browse-overlay nil (:pad-overlay-generation controls))))))
      (not= :mpe expression-mode)
      (assoc :input (partial overlay-input options input)
               :display-presented display-presented
               :reset-model (fn [state]
                              (cond-> (assoc (reset-model state)
                                             :pad-overlay-pads (:pad-overlay-pads state)
                                             :buttons (into #{} (filter overlay-button?) (:buttons state)))
                                host-button (held-overlay/reset-touches state)
                                (:pad-overlay-generation state)
                                (browse-overlay nil (:pad-overlay-generation state))))
               :stale-input (fn [state {:keys [type control-id pressed? gesture-key] :as event} envelope]
                              (cond
                                (and (= :button type) (overlay-button? control-id))
                                (set-held-button options state control-id pressed?)
                                (and (= :pad type) (not pressed?))
                                (update state :pad-overlay-pads disj gesture-key)
                                (and (= :pad type) (:pad-overlay-generation state))
                                (update state :pad-overlay-pads (fnil conj #{}) gesture-key)
                                (and host-button (= :encoder-touch type))
                                (held-overlay/remember-touch (if stale-input (stale-input state event envelope) state)
                                                            control-id pressed? nil nil)
                                stale-input (stale-input state event envelope)
                                :else state))))))

(defn- surface-state [state]
  (if-let [controls (:controls state)]
    (cond-> controls (and (not (:cue-gesture controls)) (get-in state [:mpe :selected-instance]))
      (assoc :selected-instance (get-in state [:mpe :selected-instance])))
    state))

(defn control-view
  "Pure grid and keyed parameter values for an external UI."
  [state model]
  (let [state (surface-state state)]
   (merge (display/view-options state model)
          {:page (:page-id state) :origin (:origin state)
   :selected-cue (:selected-cue state) :selected-instance (:selected-instance state)
   :target-picker (targets/view state)
   :touches (:touches state) :master (:master model) :blackout? (:blackout? model)
   :parameters (get-in model [:instances (:selected-instance state) :params] {})
   :cells (mapv (fn [[x y]] {:x x :y y :cue (some->> (cue-at state model [x y]) :id (views/cue-view model))})
                (for [y (range 8) x (range 8)] [x y]))})))

(defn- acknowledge [state command ack]
  (let [hold (when-let [gesture (:gesture-id command)]
               (bindings/acknowledge-hold (:holds state) gesture ack))
        key (:control/pad-key command) token (:control/selection-token command)
        accepted? (and (= :cue/launch (:op command)) (= :accepted (:status ack)) (:instance-id ack))]
    {:state (cond-> state
              hold (assoc :holds (:state hold))
              (and accepted? token (= token (:selection-token state))) (assoc :selected-instance (:instance-id ack))
              (and accepted? token (= token (get-in state [:pads key :token]))) (assoc-in [:pads key :instance-id] (:instance-id ack)))
     :commands (:commands hold)}))

(defn- paired-parameter-encoders [layout bindings]
  (keep (fn [[id {:keys [param]}]]
          (when (and param (contains? (:encoder-touches layout) id)) id))
        bindings))

(defn- reset-encoder-model [reset-model state]
  ;; A fresh show drops the gesture and its target. Held temporary touches need
  ;; their physical lift before a detent may edit the new selection.
  (merge (reset-model state)
         (select-keys (encoder-gesture/reset-ownership state)
                      [:encoder-touch-modes :temporary-release-tails :dedicated-modifier-down?])))

(defn- stale-encoder-input [options state {:keys [type control-id pressed?]} time-ms]
  (cond
    (and (= :encoder-touch type) (not pressed?)
         (= :temporary (get-in state [:encoder-touch-modes control-id])))
    (:state (release-encoder (encoder-gesture/observe-temporary-tails state time-ms) control-id time-ms))
    (and (= :encoder-touch type) pressed?
         (get-in options [:encoder-bindings control-id :param])
         (:dedicated-modifier-down? state))
    (assoc-in state [:encoder-touch-modes control-id] :temporary)
    (and (= :button type) (= (:temporary-encoder-modifier options) control-id))
    (set-held-button options state control-id pressed?)
    :else state))

(defn- touched-host-control
  "The first touched encoder bound to a host control, in the touch list's stable order."
  [options touches]
  (some (fn [id]
          (let [{:keys [target control]} (get-in options [:encoder-bindings id])]
            (when (= :host target) control)))
        touches))

(defn- user-profile
  "Construct a pure profile from a captured :layout. Explicit :user-mode? true
  confirms manual User Mode; :expression-mode is :poly-aftertouch or
  :mono-aftertouch. Optional :encoder-bindings maps captured IDs to {:param k,
  :step n}, {:target :master} or {:target :host :control c}, where c is a map
  the host chooses. A host target calls the :host-encoder option with c, the
  detents, fine? (Shift) and the model, and dispatches the commands it returns;
  its touch starts no parameter gesture and c is the view's :touched-control. :button-bindings maps IDs to semantic actions.
  :pressure-param and :touch-strip-param opt into expression parameter control."
  [{:keys [layout user-mode? expression-mode page-id encoder-bindings button-bindings temporary-encoder-modifier]
    :or {page-id :main encoder-bindings {} button-bindings {}} :as options}]
  (valid! (true? user-mode?) "Manually enable Push 3 User Mode before connecting" {})
  (valid! (#{:poly-aftertouch :mono-aftertouch} expression-mode)
          "Select Poly Aftertouch or Mono Aftertouch; MPE routing is not implemented" {})
  (let [compiled (codec/compile-layout layout)]
    (valid! (or (some seq (vals layout)) (seq (:mpe-note-cells options))) "Capture at least one control before connecting" {})
    (valid! (and (map? encoder-bindings) (map? button-bindings)) "Control bindings must be maps" {})
    (doseq [[id binding] encoder-bindings]
      (valid! (and (contains? (:encoders layout) id) (map? binding)
                   (every? #{:param :target :step :control :component} (keys binding))
                   (or (and (keyword? (:param binding)) (nil? (:target binding)) (not (contains? binding :control)))
                       (and (= :master (:target binding)) (nil? (:param binding)) (not (contains? binding :control)))
                       (and (= :host (:target binding)) (nil? (:param binding)) (nil? (:step binding))
                            (map? (:control binding)) (ifn? (:host-encoder options))))
                   (or (nil? (:step binding)) (and (params/finite-number? (:step binding)) (pos? (:step binding)))))
              "Encoder bindings need a captured ID, parameter/master/host target and positive step" {:id id})
      (when (contains? binding :component)
        (let [component (:component binding)]
          (valid! (and (keyword? (:param binding)) (contains? (:encoder-slots layout) id)
                       (integer? component) (<= 0 component Integer/MAX_VALUE))
                  "A fixed component needs a slotted parameter binding and a nonnegative component index"
                  {:id id :component component}))))
    (doseq [[id action] button-bindings
            :let [fixed? (not (contains? (::mpe-members options) (get-in layout [:buttons id :channel])))]]
      (valid! (and (contains? (:buttons layout) id)
                   (or (display/action? action)
                       (#{:shift :blackout :transport :page-left :page-right :page-up :page-down :suspend :target-picker} action)
                       (and (selection-actions action) (not= id temporary-encoder-modifier) fixed?)
                       (and (::gesture options) (= action (get-in options [::gesture :gesture-modifier])))
                       (and (:pad-overlay options) (variation-actions action) fixed?)))
              "Button bindings need a captured ID and supported semantic action" {:id id}))
    (when (some? temporary-encoder-modifier)
      (let [members (::mpe-members options)]
        (valid! (and (contains? (:buttons layout) temporary-encoder-modifier)
                     (not (contains? members (get-in layout [:buttons temporary-encoder-modifier :channel]))))
                "Temporary encoder edits require operator gestures and a captured User Mode button"
                {:temporary-encoder-modifier temporary-encoder-modifier})
        (doseq [id (paired-parameter-encoders layout encoder-bindings)
                section [:encoder-touches :encoders]
                :let [channel (get-in layout [section id :channel])]]
          (valid! (not (contains? members channel))
                  "Temporary encoder touch and turn require fixed User Mode channels outside MPE members"
                  {:id id :layout-section section :channel channel}))))
    (doseq [key [:pressure-param :touch-strip-param] :when (contains? options key)]
      (valid! (keyword? (get options key)) "Expression targets must be parameter keywords" {:key key}))
    (when (contains? options :launch-mode)
      (valid! (#{:held :persistent :one-shot} (:launch-mode options)) "Invalid launch-mode override" {}))
    (let [reset-model (fn [state]
                        (cond-> (reset-interactions state)
                          (::gesture options) (assoc :cue-gesture (gesture/initial-state))))]
      (cond-> {:id :push-3 :capabilities capabilities
               :initial-state (reset-model {:page-id page-id :origin [0 0]})
               :decode (partial codec/decode compiled)
               :input (partial input options)
               :ack acknowledge
               :reset-model (partial reset-encoder-model reset-model)
               :stop (fn [state _model envelope _disconnected?]
                       {:state (reset-model state)
                        :commands (bindings/release-holds (:holds state) envelope)})}
        (::gesture options)
        (assoc :capabilities (update capabilities :controls conj :cue-gestures)
               :input (partial gesture-input options)
               :ack (fn [state command ack]
                      (gesture-result state (gesture/acknowledge (:cue-gesture state) command ack)))
               :advance (fn [state model envelope]
                          (when-let [deadline (gesture/next-deadline-ms (:cue-gesture state))]
                            (when (<= deadline (:time-ms envelope))
                              (gesture-step options state {:type :tick} model envelope))))
               :unique-command-prefix? true
               :fence-captured-commands? true
               :stop (fn [state _model envelope _disconnected?]
                       (assoc (gesture/stop (:cue-gesture state) envelope) :state (reset-model state))))))))

(defn- mpe-picker-input [options state {:keys [type channel note reason] :as event}]
  (let [key [channel note]
        position (get (:mpe-note-cells options) note)]
    (cond
      (contains? (:picker-pads state) key)
      {:state (if (and (= :note-off type) (not= :retrigger reason)) (targets/release-pad state key) state)}

      (and (:target-picker state) (= :note-on type) position (not (mpe-pad-owner state event)))
      {:state (targets/pad state key position)})))

(defn- fenced-live-retrigger? [state events]
  (let [{:keys [voice-id reason]} (first events)
        {:keys [pad-overlay-generation target-picker cue-gesture]} (:controls state)]
    ;; A synthetic release and press cannot transfer a held cue to a picker or palette.
    ;; Keep the decoder's original voice so motion and a real lift reach it.
    (and (= :retrigger reason)
         (or pad-overlay-generation target-picker)
         (or (get-in state [:mpe :voices voice-id])
             (get-in cue-gesture [:pads voice-id])))))

(defn- mpe-member-input [notes options state bytes model envelope]
  (let [{note-state :state :keys [events]} ((:decode-events notes) (:mpe state) bytes)]
    (if (fenced-live-retrigger? state events)
      {:state state}
      (reduce (fn [{:keys [state commands]} event]
                (let [controls (:controls state)]
                  (if-let [result (or (mpe-picker-input options controls event)
                                      (when (:pad-overlay options)
                                        (overlay-mpe-input options controls event model envelope)))]
                    (apply-mpe-control-result state commands result)
                    (let [note-state (merge (:mpe state) (select-keys controls [:page-id :origin]))
                          result ((:input-event notes) note-state event model envelope)
                          routed (targets/launch controls (assoc result :state controls))]
                      {:state (assoc state :controls (:state routed) :mpe (:state result))
                       :commands (into commands (:commands routed))}))))
              {:state (assoc state :mpe note-state) :commands []} events))))

(defn- mpe-control-input [options input state event model envelope]
  (if (:pad-overlay options)
    (overlay-input options input state event model envelope)
    (input state event model envelope)))

(defn- mpe-profile [options]
  (valid! (seq (:mpe-note-cells options))
          "MPE needs explicit note-to-pad captures independent of rotating channels" {})
  (let [zone (mpe-codec/compile-zone (:zone options))
        controls (user-profile (assoc options :expression-mode :poly-aftertouch))
        notes (mpe/profile (assoc options :note-cells (:mpe-note-cells options)
                                 ::mpe/launch-grid (::grid options)
                                 :axes #{:strike :pressure :glide :slide}))
        initial {:controls (:initial-state controls) :mpe (:initial-state notes)}
        combine (fn [a b] {:state {:controls (:state a) :mpe (:state b)}
                          :commands (into (vec (:commands a)) (:commands b))})]
    {:id :push-3 :initial-state initial
     :capabilities (assoc capabilities :mpe :explicit-zone-and-note-captures
                          :available-axes (select-keys mpe-codec/axes [:strike :pressure :glide :slide])
                          :supported-expression-modes #{:mpe :poly-aftertouch :mono-aftertouch})
     :decode identity
     :input (fn [state bytes model envelope]
              (let [channel (midi-channel bytes)
                    control-event ((:decode controls) bytes)
                    ;; Member channels belong exclusively to the expressive
                    ;; receiver. Do not collapse their rotating channel IDs.
                    member? (contains? (:member-channels zone) channel)
                    control-state (cond-> (:controls state)
                                    (get-in state [:mpe :selected-instance])
                                    (assoc :selected-instance (get-in state [:mpe :selected-instance])))]
                (cond
                  member? (mpe-member-input notes options (assoc state :controls control-state) bytes model envelope)
                  (and control-event (not (#{:pad :poly-pressure :mono-pressure} (:type control-event))))
                  (let [result (mpe-control-input options (:input controls) control-state control-event model envelope)]
                    (assoc result :state (assoc state :controls (:state result))))
                  :else {:state state})))
     :ack (fn [state command ack]
            (combine ((:ack controls) (:controls state) command ack)
                     ((:ack notes) (:mpe state) command ack)))
     :reset-model (fn [state] {:controls ((:reset-model controls) (:controls state))
                               :mpe ((:reset-model notes) (:mpe state))})
     :stop (fn [state model envelope disconnected?]
             (combine ((:stop controls) (:controls state) model envelope disconnected?)
                      ((:stop notes) (:mpe state) model envelope disconnected?)))}))

(defn- mpe-gesture-member [options zone state bytes model envelope]
  (let [{decoder :state :keys [events diagnostics]} (mpe-codec/advance zone (get-in state [:mpe :decoder]) bytes)]
    (if (fenced-live-retrigger? state events)
      {:state state}
      (reduce (fn [{:keys [state commands]} {:keys [type voice-id note axis value reason] :as event}]
                (let [controls (:controls state)
                      result (or (mpe-picker-input options controls event)
                                 (when (:pad-overlay options)
                                   (overlay-mpe-input options controls event model envelope))
                                 (case type
                                   (:note-on :note-off)
                                   (gesture-pad options controls
                                                {:type :pad :gesture-key voice-id :cell (get (:mpe-note-cells options) note)
                                                 :pressed? (= :note-on type) :axes (:axes event)
                                                 :cancelled? (and (= :note-off type) (not= :released reason))}
                                                model envelope)
                                   :axis (gesture-axis options controls voice-id axis value model envelope)
                                   {:state controls}))]
                  (apply-mpe-control-result state commands result)))
              {:state (-> state (assoc-in [:mpe :decoder] decoder)
                          (update :mpe mpe/diagnose diagnostics))
               :commands []}
              events))))

(defn- mpe-gesture-profile [options]
  (let [note-cells (:mpe-note-cells options)
        zone (mpe-codec/compile-zone (:zone options))
        surface (user-profile (assoc options :expression-mode :poly-aftertouch))
        initial-mpe {:decoder (mpe-codec/initial-state) :diagnostics []}
        lift (fn [state result]
               (when result (update result :state #(assoc state :controls %))))]
    (valid! (and (seq note-cells)
                 (every? (fn [[note cell]]
                           (and (integer? note) (<= 0 note 127) (vector? cell) (= 2 (count cell))
                                (every? #(and (integer? %) (<= 0 %)) cell))) note-cells))
            "MPE needs captured notes mapped to Push pad cells" {})
    (assoc surface
           :initial-state {:controls (:initial-state surface) :mpe initial-mpe}
           :capabilities (assoc (:capabilities surface) :mpe :explicit-zone-and-note-captures
                                :available-axes (select-keys mpe-codec/axes [:strike :pressure :glide :slide])
                                :supported-expression-modes #{:mpe :poly-aftertouch :mono-aftertouch})
           :decode identity
           :input (fn [state bytes model envelope]
                    (let [channel (midi-channel bytes)]
                      (if (contains? (:member-channels zone) channel)
                        (mpe-gesture-member options zone state bytes model envelope)
                        (let [control ((:decode surface) bytes)]
                          (if (and control (not (#{:pad :poly-pressure :mono-pressure} (:type control))))
                            (lift state (mpe-control-input options (:input surface) (:controls state) control model envelope))
                            {:state state})))))
           :ack (fn [state command ack] (lift state ((:ack surface) (:controls state) command ack)))
           :advance (fn [state model envelope] (lift state ((:advance surface) (:controls state) model envelope)))
           :reset-model (fn [state] {:controls ((:reset-model surface) (:controls state)) :mpe initial-mpe})
           :stop (fn [state model envelope disconnected?]
                   (lift (assoc state :mpe initial-mpe)
                         ((:stop surface) (:controls state) model envelope disconnected?))))))

(defn- parameter-entry [instance {:keys [param component]}]
  (when-let [schema (get-in instance [:definition :params param])]
    (let [component (or component 0)]
      (when (get (edit/components schema) component)
        {:instance-id (:id instance) :param param :component component}))))

(defn- parameter-slots [slots bindings instance]
  (when (seq slots)
    (reduce-kv (fn [rows id slot] (assoc rows slot (parameter-entry instance (get bindings id))))
               (vec (repeat 8 nil)) slots)))

(defn- parameter-touches [slots bindings controls model instance touched-ids]
  (push-view/touched-parameters
    (keep (fn [id]
            (let [slot (get slots id)
                  ;; A held gesture keeps the target that its next detent edits.
                  owner (or (encoder-gesture/active controls id)
                            (get-in controls [:encoder-component-targets id]))
                  target (if owner (get-in model [:instances (:instance-id owner)]) instance)
                  binding (merge (get bindings id) (select-keys owner [:param :component]))]
              (when (or (some? slot) (empty? slots))
                (when-let [entry (parameter-entry target binding)]
                  (cond-> entry (some? slot) (assoc :encoder slot))))))
          touched-ids)))

(defn- followed-instance
  "The launch the encoders edit: the selected one while it runs, else the
  latest, unless a cue gesture holds the selection."
  [controls model index]
  (or (get-in model [:instances (:selected-instance controls)])
      (when-not (get-in controls [:cue-gesture :selection]) (last (:active index)))))

(defn- with-selected
  "state with controls as the surface state and instance as the selection
  the MPE members follow."
  [state controls instance]
  (if (:controls state)
    (cond-> (assoc state :controls controls)
      (not (:cue-gesture controls)) (assoc-in [:mpe :selected-instance] (:id instance)))
    controls))

(defn- selection-feedback
  "Feedback without a display: the encoders still follow the latest launch,
  so a cue launched elsewhere is the one they edit."
  [state model _envelope]
  (let [controls (surface-state state)
        instance (followed-instance controls model (push-view/cue-index model))
        selected (cond-> (assoc controls :selected-instance (:id instance))
                   instance (assoc :selected-cue (:cue-id instance)))
        stored (or (:controls state) state)
        same? (and (= (select-keys selected [:selected-instance :selected-cue])
                      (select-keys stored [:selected-instance :selected-cue]))
                   (or (nil? (:controls state)) (:cue-gesture controls)
                       (= (:id instance) (get-in state [:mpe :selected-instance]))))]
    ;; An unchanged selection keeps the state identical, so an idle session stays idle.
    {:state (if same? state (with-selected state selected instance))}))

(defn- display-feedback [{:keys [pad-overlay layout encoder-bindings] :as options} state model envelope]
  (let [controls (surface-state state)
        index (push-view/cue-index model)
        instance (followed-instance controls model index)
        slots (:encoder-slots layout)
        touched-ids (sort-by str (:touches controls))
        touches (parameter-touches slots encoder-bindings controls model instance touched-ids)
        touch (first touches)
        selected (cond-> controls instance (assoc :selected-instance (:id instance) :selected-cue (:cue-id instance)))
        projection (when (held-overlay/live? selected model)
                     (when-let [selection (:pad-overlay selected)]
                       (let [result ((:project pad-overlay) selection model (:pad-overlay-projection selected))]
                         (when (and (map? (:view result)) (map? (:display result))) result))))
        selected (if (and (:pad-overlay selected) (nil? projection))
                   (browse-overlay selected nil (:command-id envelope))
                   selected)
        overlay-display (when-let [visible (:display projection)]
                          (let [positions (set (overlay-positions options))]
                            (update visible :cells #(filterv (comp positions :position) %))))
        frame (when-let [generation (:pad-overlay-generation selected)]
                {:generation generation :identity (select-keys model [:show-id :epoch])
                 :projection (:view projection) :display overlay-display})
        view (cond-> (assoc (push-view/view selected model index {:status :ready :touched-parameter touch
                                                                 :touched-parameters touches
                                                                 :parameter-slots (parameter-slots slots encoder-bindings instance)
                                                                 :touched-control (touched-host-control options touched-ids)})
                             :fine? (boolean (shift-held? options controls)))
               overlay-display (assoc :display-mode :parameters :pad-overlay overlay-display)
               frame (vary-meta assoc ::overlay-frame frame))
        frame-changed? (not= frame (:pad-overlay-frame controls))
        keep-presented? (and (:stable-pad-choices? projection)
                             (= (select-keys frame [:generation :identity])
                                (select-keys (:pad-overlay-frame controls) [:generation :identity]))
                             (= (:view projection) (:pad-overlay-presented selected)))
        selected (cond-> (assoc selected :selected-instance (:id instance) :last-display view)
                   pad-overlay (assoc :pad-overlay-frame frame :pad-overlay-projection projection)
                   (and frame-changed? (not keep-presented?)) (dissoc :pad-overlay-presented))
        next-state (with-selected state selected instance)]
    (cond-> {:state next-state}
      (or frame-changed? (not= view (:last-display controls))) (assoc :display view))))

(defn- with-encoder-gestures [{:keys [ack advance reconcile stop] :as profile}
                              {:keys [layout encoder-bindings expression-mode temporary-encoder-modifier]
                               :as options}]
  (let [mpe? (= :mpe expression-mode)
        member-channels (::mpe-members options)
        layout-codec (when mpe? (codec/compile-layout layout))
        fixed-control (fn [event]
                        (let [control (if (and mpe? event) (codec/decode layout-codec event) event)]
                          (when-not (contains? member-channels (:channel control)) control)))
        controls (if mpe? :controls identity)
        lift (fn [state result]
               (if (and mpe? result)
                 (update result :state #(assoc state :controls %))
                 result))
        paired-encoders (paired-parameter-encoders layout encoder-bindings)]
    (assoc profile
           :capabilities (update-in (:capabilities profile) [:controls] into
                                    (cond-> #{:operator-gestures}
                                      temporary-encoder-modifier (conj :temporary-encoder-edits)))
           :operator-gestures? true
           :gesture-end-limit (count paired-encoders)
           :ack (fn [state command receipt]
                  (if (#{:gesture/begin :gesture/sample :gesture/end :gesture/cancel} (:op command))
                    (lift state (encoder-gesture/acknowledge (controls state) command receipt))
                    (ack state command receipt)))
           :resume-gesture-begins (fn [state model ending-controls event]
                                    ;; In MPE mode session input is raw. Only fixed
                                    ;; control channels can lift an encoder touch.
                                    (let [control (fixed-control event)
                                          lifting (when (and (= :encoder-touch (:type control))
                                                             (not (:pressed? control)))
                                                    (:control-id control))]
                                      (lift state (encoder-gesture/resume-begins
                                                    (controls state) model ending-controls lifting))))
           :stale-input (fn [state event envelope]
                          (let [physical (stale-encoder-input options (controls state)
                                                              (fixed-control event) (:time-ms envelope))]
                            (:state (lift state {:state physical}))))
           :reconcile (fn [state model]
                        (let [{resolved :state commands :commands} (encoder-gesture/reconcile (controls state))
                              changed? (not (identical? (controls state) resolved))
                              state-result (lift state {:state resolved})]
                          (cond-> (or (when reconcile (reconcile (:state state-result) model))
                                      (when changed? state-result))
                            (seq commands) (update :commands #(into commands %))
                            changed? (assoc :refresh-model? true))))
           :advance (fn [state model envelope]
                      (let [result (when advance (advance state model envelope))
                            next-state (or (:state result) state)
                            surface (controls next-state)
                            observed (encoder-gesture/observe-temporary-tails surface (:time-ms envelope))
                            retries (encoder-gesture/retry-due {:state observed} (:time-ms envelope))]
                        (if (or (not (identical? surface observed)) (seq (:commands retries)))
                          (-> (merge result (lift next-state {:state (:state retries)}))
                              (update :commands (fnil into []) (:commands retries)))
                          result)))
           :stop (fn [state model envelope disconnected?]
                   (let [{resolved :state} (encoder-gesture/reconcile (controls state))
                         latest (:state (lift state {:state resolved}))]
                     (assoc (stop latest model envelope disconnected?)
                            :gesture-ends (encoder-gesture/detached-terminals resolved)))))))

(defn- keep-selection-button-state [{:keys [stale-input] :as profile} {:keys [layout button-bindings] :as options}]
  (let [mpe-layout (when (= :mpe (:expression-mode options)) (codec/compile-layout layout))]
    (assoc profile
           :unique-command-prefix? true :fence-captured-commands? true
           :capabilities (update-in (:capabilities profile) [:controls] conj :effect-selection)
           :stale-input (fn [state input envelope]
                          (let [state (if stale-input (stale-input state input envelope) state)
                                {:keys [type control-id pressed?]} (if mpe-layout (codec/decode mpe-layout input) input)
                                action (button-bindings control-id)]
                            (if (and (= :button type) (or (= :shift action) (selection-actions action)))
                              (if mpe-layout
                                (update state :controls #(set-held-button options % control-id pressed?))
                                (set-held-button options state control-id pressed?))
                              state))))))

(defn profile
  "Build Push 3 User Mode controls. :expression-mode :mpe additionally requires
  :zone and :mpe-note-cells {note [x y]} captured across rotating member channels.
  MPE exposes normalized Glide/Slide, not calibrated absolute pad coordinates.
  :cue-gestures? true opts into shared tap/hold policy. :hold-ms sets its deadline;
  bind a captured button to :cue-gesture or the configured :gesture-modifier.
  :operator-gestures? true groups touched scalar and fixed-component edits for a trusted host.
  Accent is the default temporary modifier. A captured logical button ID can
  override it. Legacy :shift settings select Accent. Shift defaults to fine
  adjustment when its factory address is available and no Shift is mapped.
  Free captured User Mode buttons named :solo and :mute default to effect
  selection. Bind other captured IDs to :effect-selection/solo and
  :effect-selection/mute to remap them. :effect-selection? false disables
  automatic bindings. Hold Shift to make either action additive. In MPE,
  these buttons must use fixed channels outside the MPE member channels.
  Bind a touch note and turn CC to the same logical encoder ID for temporary edits.
  Captured `:layout :encoder-slots` labels the display columns. A slotted
  parameter binding can set zero-based `:component` for direct compound edits.
  Optional :parameter-editor takes model, instance, parameter, input and edit
  options. Return {:value value} to edit that parameter or nil for the normal step.
  Optional :stepped? takes a parameter schema; true makes a number step like
  a short integer range (stepped-steps encoder steps per whole input, given
  to :parameter-editor), for values that move between places.
  A host :pad-overlay {:project f :input f} can use captured :button-bindings
  for :variation/cycle, :variation/ratio-mode, :variation/previous-page,
  :variation/next-page and held :variation/record. The projection returns
  :view for admission and :display for feedback. Input gets the overlay state,
  a button action or pad position, the live model and presented choice context.
  A projection with :stable-pad-choices? true keeps its previous receipt across
  a draft redraw only when its pad choices, generation and show identity match.
  Use this only when redraws leave the position and meaning of every pad intact.
  Optional :open-encoder takes the live model, selected instance ID, bound
  parameter and captured pad positions. A returned selection owns the grid
  until that encoder lifts, while regular encoder gestures continue to run.
  An input result with :encoder-sample? true routes its single command's
  :value through the owning encoder gesture when one is active. An optional
  :sample-context is carried on that sample for admission by the trusted host.
  Optional :edit-encoder receives the selection and its owning encoder's turn
  or lift. A turn can return {:state selection}; lift can return :commands.
  MPE uses captured :mpe-note-cells and passes :voice-id on a :pad press and
  subsequent :pad-axis and :pad-lift events. With a presented overlay, an
  uncaptured note remains consumed until lift and reports :unmapped-overlay-note
  under [:local :mpe :diagnostics] in the session snapshot. Poly and Mono
  Aftertouch use :layout :pads. All modes require a display which receipts
  presentation via control.display/presented!. MPE requires a captured cycle
  button. In MPE, variation buttons use fixed channels outside the member zone.
  In Poly or Mono Aftertouch, a captured cycle button or :host-button opens it.
  Set :host-button to an otherwise unbound captured logical button to receive
  :host/overlay-toggle button actions. Context adds physical :pad-positions
  and :held-targets keyed by captured encoder ID. Open with :state and a
  :hold-encoder from those targets. The held overlay closes on lift. Its next
  toggle and pad choices wait for presented feedback.
  :launch-grid optionally routes pad launches to a musical grid owned by the host.
  Optional :requires-held-launch? is a pure predicate of model and cue. A
  matching cue uses the held gesture immediately, before the launch-mode
  override or an expressive tap/hold decision."
  [options]
  (doseq [key [:cue-gestures? :operator-gestures? :effect-selection?] :when (contains? options key)]
    (valid! (boolean? (get options key)) "Gesture opt-in must be boolean" {:option key}))
  (when (some? (:parameter-editor options))
    (valid! (ifn? (:parameter-editor options)) "Parameter editor must be callable" {}))
  (when (some? (:stepped? options))
    (valid! (ifn? (:stepped? options)) "Stepped predicate must be callable" {}))
  (let [grid (launch/grid options)
        mpe? (= :mpe (:expression-mode options))
        options (cond-> (assoc options ::grid grid)
                  mpe? (assoc ::mpe-members (set (get-in options [:zone :member-channels])))
                  (:cue-gestures? options)
                  (assoc ::gesture (gesture/configure
                                     (cond-> (assoc options :axes (if mpe? #{:strike :pressure :glide :slide}
                                                                         #{:strike :pressure}))
                                       mpe? (assoc :default-launch-mode :held)
                                       (:pressure-param options) (update :param-mappings
                                                                        #(merge {(:pressure-param options) :pressure} %))))))
        {:keys [pad-overlay layout button-bindings display temporary-encoder-modifier] :as options}
        (default-selection-bindings (encoder-modifier-options (shift-options options)))
        _ (when pad-overlay
            (let [buttons (when (map? button-bindings)
                            (filter (comp variation-actions val) button-bindings))
                  host-button (:host-button pad-overlay)]
              (valid! (and (true? (:presentation-receipts? display)) (seq (overlay-positions options))
                           (or (not mpe?)
                               (and (apply distinct? (overlay-positions options))
                                    (every? (fn [cell] (and (vector? cell) (= 2 (count cell))
                                                          (every? #(and (integer? %) (<= 0 % 7)) cell)))
                                            (overlay-positions options))))
                           (every? ifn? ((juxt :input :project) pad-overlay))
                           (or (nil? (:open-encoder pad-overlay)) (ifn? (:open-encoder pad-overlay)))
                           (or (nil? (:edit-encoder pad-overlay)) (ifn? (:edit-encoder pad-overlay)))
                           (or host-button (some #(= :variation/cycle (val %)) buttons))
                           (not (some #(= (val %) (get-in options [::gesture :gesture-modifier])) buttons))
                           (every? (fn [[id _]]
                                     (and (not (#{:accent :shift} id)) (not= id temporary-encoder-modifier)
                                          (not (#{accent-address shift-address} (get-in layout [:buttons id])))))
                                   buttons))
                      "Pad variations require captured pads, dedicated buttons and a display with a presentation receipt"
                      {:expression-mode (:expression-mode options)})
              (when (some? host-button)
                ;; Held host overlays route through the aftertouch overlay input only.
                (valid! (and (not mpe?) (keyword? host-button) (contains? (:buttons layout) host-button)
                             (not= host-button temporary-encoder-modifier)
                             (not (contains? button-bindings host-button))
                             (not (#{:accent :shift} host-button))
                             (not (#{accent-address shift-address} (get-in layout [:buttons host-button]))))
                        "Push 3 pad overlay requires an unassigned captured logical button in an aftertouch mode"
                        {:host-button host-button :expression-mode (:expression-mode options)}))))
        profile (cond
                  (and mpe? (::gesture options)) (mpe-gesture-profile options)
                  mpe? (mpe-profile options)
                  :else (user-profile options))]
    (cond-> (launch/with-grid profile grid (:launch-receipt options))
      true (assoc :feedback (if (:display options) (partial display-feedback options) selection-feedback))
      (:operator-gestures? options) (with-encoder-gestures options)
      pad-overlay (with-pad-overlay options)
      (some selection-actions (vals button-bindings)) (keep-selection-button-state options))))

(defn connect!
  "Explicitly open an injected MIDI transport. Manual session/suspend! and
  session/resume! provide handoff; User itself cannot be mapped in User Mode.
  A display must be an explicitly tagged Push 3 semantic transport. Cue and
  operator gestures use the supplied refresh schedule, or an owned 10 ms cadence."
  [options]
  (when-let [display (:display options)]
    (valid! (and (= :push-3 (:device display)) (= :view (:input display))
                 (every? #(fn? (get display %)) [:open! :render! :close!]))
            "Choose a tagged Push 3 display transport" {}))
  (session/open! (session/create (cond-> (assoc options :profile (profile options))
                                    (and (or (:cue-gestures? options) (:operator-gestures? options) (:pad-overlay options))
                                         (not (contains? options :schedule!)))
                                    (assoc :schedule! (transports/scheduler (get options :refresh-ms 10)))
                                    (and (:transport options) (not (:midi options))) (assoc :midi (:transport options))))))
