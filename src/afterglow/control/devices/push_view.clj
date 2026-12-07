(ns afterglow.control.devices.push-view
  "Push display projection shared by the two tethered control surfaces."
  (:require [afterglow.control.bindings :as bindings]
            [afterglow.control.categories :as categories]
            [afterglow.control.devices.target-picker :as targets]
            [afterglow.control.display :as display]
            [afterglow.control.effect-selection :as selection]
            [afterglow.control.pages :as pages]
            [afterglow.control.parameter-edit :as parameter-edit]
            [afterglow.control.views :as views]))

(defn parameter-bank [state instance]
  (let [ids (parameter-edit/ordered-parameters (:definition instance))
        banks (max 1 (long (Math/ceil (/ (count ids) 8.0))))
        index (int (bindings/clamp (get-in state [:parameter-banks (:id instance)] 0) [0 (dec banks)]))
        offset (* 8 index)]
    {:index index :count banks :total (count ids) :offset offset
      :ids (subvec ids (min offset (count ids)) (min (+ offset 8) (count ids)))}))

(def category-filters
  "What Shift + each upper display button shows on Push 2 (#471): every
  launch, then the launches whose effect writes one category, in
  afterglow.control.categories/colors order."
  [nil :color :intensity :movement :beam-shape :strobe :atmosphere :modulation])

(defn- category-filtered [state active]
  (if-let [category (:category-filter state)]
    (filterv #(some #{category} (categories/definition-categories (:definition %))) active)
    active))

(defn filtered-instances
  "The active launches a performer pages through and edits: all of them, or
  only those whose effect writes the state's :category-filter."
  [state model]
  (category-filtered state (views/active-instances model)))

(defn cue-index
  "Active launches for navigation (filtered by the state's :category-filter
  when given state) and every active launch by cue, for the cue views."
  ([model] (cue-index {} model))
  ([state model]
   (let [active (views/active-instances model)]
     {:active (category-filtered state active) :by-cue (group-by :cue-id active)})))

(defn effect-selection-command
  "Toggle the current edit target through the shared selection owner."
  [state model control shift?]
  (when-let [id (or (:selected-instance state)
                    (when-not (get-in state [:cue-gesture :selection])
                      (:id (peek (views/active-instances model)))))]
    (when (contains? (:instances model) id)
      (cond-> (assoc (select-keys model [:show-id :epoch])
                     :op :effect-selection/toggle :control control :selector {:instance-ids [id]})
        shift? (assoc :additive? true)))))

(defn- cue-at-x [state model x]
  (let [[left bottom] (:origin state)
        cue (pages/cue-id-at model (:page-id state) [(+ left x) bottom])]
    (get-in model [:registry :cues cue])))

(defn- parameter-row [instance effect param component]
  (let [schema (get-in effect [:params param])]
    {:id param :param param :name (or (:name schema) (name param))
      :value (get-in instance [:params param]) :schema schema :component component
      :component-label (nth (parameter-edit/components schema) component)
      :preview-samples (:preview-samples schema)}))

(def touched-parameter-limit
  "Most simultaneous encoder touches a Push view reports."
  8)

(defn touched-parameters
  "Cap simultaneously touched parameter entries in the caller's stable order.
  Each entry keeps `:instance-id`, `:param`, `:component` and, where the profile
  maps the touch to a bank slot, `:encoder`. Repeated entries are reported once."
  [entries]
  (into [] (comp (remove nil?) (distinct) (take touched-parameter-limit)) entries))

(defn view
  "Build the common Push screen from selected control state and the shared cue index.
  `:touched-parameter` keeps the single legacy touch; `:touched-parameters` reports
  every simultaneous parameter touch, capped and in the profile's stable order.
  `:parameter-slots` optionally supplies the actual encoder order with nil gaps."
  [state model {:keys [active by-cue]} {:keys [status touched-parameter touched-control parameter-slots] :as options}]
  (let [instance (get-in model [:instances (:selected-instance state)])
        bank (if parameter-slots
               {:index 0 :count 1 :offset 0 :total (count (keep identity parameter-slots))}
               (parameter-bank state instance))
        active-index (or (first (keep-indexed #(when (= (:id instance) (:id %2)) %1) active)) 0)
        active-offset (* 8 (quot active-index 8))
        cue (get-in model [:registry :cues (:selected-cue state)])
        effect (or (:definition instance) (get-in model [:registry :effects (:effect-id cue)]))
        defaults (merge (into {} (map (fn [[k schema]] [k (:default schema)]) (:params effect)))
                        (:params cue) (:saved-params cue))
        visible (mapv #(cue-at-x state model %) (range 8))
        cue-view (when cue (views/cue-view model (:id cue) by-cue))]
    (merge
     (display/view-options state model)
     {:title "Tolglow" :page (:page-id state) :origin (:origin state)
      :status status
      :master (:master model) :blackout? (:blackout? model)
      :bpm (get-in model [:transport :bpm])
      :category-filter (:category-filter state)
      :selected (:selected-cue state)
      :target-picker (targets/view state)
      :epoch (:epoch model) :frame-number (:frame-number model)
      :instance-id (:id instance) :definition-version (:effect-version instance)
      :effect-selection (selection/status-for-instance model (:id instance))
      :parameter-bank (dissoc bank :ids)
      :touched-parameter touched-parameter
      :touched-parameters (touched-parameters (if (contains? options :touched-parameters)
                                                (:touched-parameters options)
                                                [touched-parameter]))
      :touched-control touched-control
      :fine? (boolean (:shift? state))
      :preset {:saved? (contains? cue :saved-params)
               :changed? (boolean (and instance (not= defaults (:params instance))))
               :record? (boolean (:record? state))
               :action (if (:shift? state) :clear :save)}
      :active-effect-navigation {:index active-index :count (count active) :offset active-offset}
      :active-effects (mapv #(select-keys % [:id :cue-id :effect-id :order :phase])
                           (take 8 (drop active-offset active)))
      :cue (when cue (select-keys cue-view [:id :name :color :active? :releasing?]))
      :effect (when effect (select-keys effect [:id :name :categories :modifiers :envelope]))
      :swatch (:color cue-view)
      :parameters (if parameter-slots
                    (mapv (fn [slot]
                            (when-let [{:keys [param component]} slot]
                              (parameter-row instance effect param component)))
                          parameter-slots)
                    (mapv (fn [param]
                            (parameter-row instance effect param (get-in state [:components [(:id instance) param]] 0)))
                          (:ids bank)))
      :cells (mapv #(when % (views/cue-view model (:id %) by-cue)) visible)
      :labels (mapv #(some-> % :id str) visible)})))
