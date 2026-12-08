(ns afterglow.control.views
  "Pure device-independent projections. Local focus, menus and raw protocol
  buffers belong to adapters; these views describe committed show state."
  (:require [afterglow.control.categories :as categories]
            [afterglow.control.effect-selection :as effect-selection]
            [afterglow.control.instance-order :as instance-order]
            [afterglow.control.pages :as pages]))

(defn active-instances
  "Priority and launch order for cue grids and latest-launch lookup."
  [model]
  (->> (:instances model) vals (sort instance-order/authored-instance-comparator) vec))

(defn cue-view
  "A grid can supply active instances grouped by cue in presentation order."
  ([model cue-id] (cue-view model cue-id nil))
  ([model cue-id instances-by-cue]
   (when-let [cue (get-in model [:registry :cues cue-id])]
     (let [instances (if instances-by-cue
                       (get instances-by-cue cue-id)
                       (filterv #(= cue-id (:cue-id %)) (active-instances model)))
           active (last instances)
           values (or (:params active) (merge (:params cue) (:saved-params cue)) {})]
       {:id cue-id :name (or (:name cue) (str cue-id)) :version (:version cue)
        :effect-id (:effect-id cue)
        :categories (categories/definition-categories (or (:definition active) (get-in model [:registry :effects (:effect-id cue)])))
        :priority (get cue :priority 0)
        :color (or (:color values) (:color cue) [0.35 0.35 0.35])
        :saved? (contains? cue :saved-params)
        :active? (boolean (seq instances))
        :releasing? (boolean (and (seq instances) (every? #(= :releasing (:phase %)) instances)))
        :instances (mapv :id instances)
        :params values}))))

(defn swatch-rgb
  "Convert a six-digit authored swatch to normalized RGB for hardware."
  [swatch]
  (when (and (string? swatch) (re-matches #"#[0-9a-fA-F]{6}" swatch))
    (mapv #(/ (Integer/parseInt (subs swatch % (+ % 2)) 16) 255.0) [1 3 5])))

(defn pad-view
  ([model cue-id] (pad-view model cue-id nil))
  ([model cue-id instances-by-cue]
   (when-let [view (cue-view model cue-id instances-by-cue)]
     (let [cue (get-in model [:registry :cues cue-id])
           rgb (or (get-in model [::pad-colors cue-id]) (get-in view [:params :color])
                   (:color cue) (swatch-rgb (:swatch cue)) (:color view))]
       (assoc view :color rgb)))))

(defn page-view [model page-id]
  (when-let [page (pages/page model page-id)]
    (let [cells (:cells page)
          instances-by-cue (when (seq cells) (group-by :cue-id (active-instances model)))]
      (cond-> {:id page-id :name (or (:name page) (str page-id))
               :cells (mapv (fn [[[x y] cue-id]]
                              {:x x :y y :cue (cue-view model cue-id instances-by-cue)})
                            (sort-by (fn [[[x y] _]] [(- y) x]) cells))}
        (= page-id pages/recent-page-id) (merge (select-keys page [:columns :rows]))))))

(defn snapshot
  "Public committed control projection. Does not expose resource handles,
  deduplication history, raw definition code or arbitrary private model fields."
  [model]
  (let [instances (instance-order/ordered model)]
    (merge (select-keys model [:show-id :epoch :revision :time-ms :master :blackout? :transport])
           {:cues (mapv #(cue-view model %) (sort-by str (keys (get-in model [:registry :cues]))))
            :pages (mapv #(page-view model %) (pages/page-ids model))
            :groups (categories/group-view model)
            :effect-selection (effect-selection/projection model instances)
            :instances (mapv #(assoc (select-keys % [:id :cue-id :effect-id :effect-version :params
                                                     :started-at-ms :release-at-ms :duration :duration-ms
                                                     :priority :order :render-priority :render-order :phase :launch-mode])
                                    :categories (categories/definition-categories (:definition %))
                                    :system (merge {:opacity 1.0 :paused? false}
                                                   (select-keys (:system %) [:opacity :paused? :attack :release :steps])))
                             instances)})))

(defn diff-view
  "Return changed and removed top-level values. A transport adds epoch and
  revision checks before applying this bounded projection delta."
  [before after]
  {:set (into {} (filter (fn [[k v]] (or (not (contains? before k)) (not= v (get before k))))) after)
   :remove (into [] (remove #(contains? after %)) (keys before))})
