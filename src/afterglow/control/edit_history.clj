(ns afterglow.control.edit-history
  "Pure parameter gestures and branching parameter edit history."
  (:require [afterglow.control.parameter-edit :as edit]
            [afterglow.control.params :as params]))

(def ^:private open-limit 32)

(defn new-history
  "The limit includes the root. Parent links and node IDs survive navigation."
  [limit]
  (when-not (and (integer? limit) (<= 2 limit))
    (throw (ex-info "Edit history needs room for a root and one edit" {:limit limit})))
  {:limit limit :next-id 1 :cursor 0 :position 0 :nodes {0 {:parent nil}} :open {}})

(defn position
  "An epoch-scoped token for the edit tree and its cursor. Saved histories
  created before the token was introduced start at zero in their new epoch."
  [history]
  (:position history 0))

(def compound-types
  "Parameter types supported by a one-shot :history/set-vector edit."
  #{:vector :color :gradient})

(defn gesture-target
  "An instance gesture owns its whole parameter or one exact component."
  [{:keys [instance-id param component edit-target] :as command}]
  (or edit-target (cond-> [:instance-param instance-id param]
                    (contains? command :component) (conj component))))

(defn parameter-target [target]
  (if (and (= :instance-param (first target)) (= 4 (count target)))
    (pop target)
    target))

(defn- component? [target]
  (not= target (parameter-target target)))

(defn overlapping? [a b]
  (and (= (parameter-target a) (parameter-target b))
       (or (= a b) (not (component? a)) (not (component? b)))))

(defn- active? [history target]
  (some #(overlapping? target %) (keys (:open history))))

(defn- accepted [history writes]
  {:status :accepted :history history :writes writes})

(defn- rejected [history code & [target]]
  (cond-> {:status :rejected :history history :writes {} :code code}
    target (assoc :target target)))

(defn- valid-gesture-value? [{:keys [schema]} temporary? value]
  (cond
    (nil? schema) (params/finite-number? value)
    temporary? (params/valid-value? schema value)
    :else (and (#{:number :integer} (:type schema)) (params/finite-number? value))))

(defn- color-state [history target schema value]
  (let [saved (get-in history [:colors (parameter-target target)])]
    (if (= value (:value saved)) saved
        (let [coordinates (edit/component-values schema value)]
          {:value value :coordinates coordinates :anchor {:value value :coordinates coordinates}}))))

(defn component-values
  "Read component values in the canonical coordinate space. Color history
  retains exact HSV coordinates, including hue or saturation hidden by RGB."
  [history target schema value]
  (if (= :color (:type schema))
    (:coordinates (color-state history target schema value))
    value))

(defn- canonical
  ([history targets target temporary?] (canonical history targets target temporary? {}))
  ([history targets target temporary? writes]
   (let [{:keys [schema generation] :as cell} (get targets target)
         value (get writes (parameter-target target) (:value cell))]
     (when (and (integer? generation) (<= 0 generation))
       (if (component? target)
         (when (and (edit/component-schema? schema (peek target)) (params/valid-value? schema value))
           (assoc cell :native-value value
                  :value (nth (component-values history target schema value) (peek target))))
         (when (valid-gesture-value? cell temporary? value)
           (assoc cell :value value)))))))

(defn- current? [cell generation value]
  (and cell (= generation (:generation cell)) (= value (:value cell))))

(defn remember-color
  "Replace or discard cached color coordinates for a whole parameter target."
  [history target state]
  (if state (assoc-in history [:colors target] state)
      (if-let [colors (:colors history)]
        (if-let [remaining (not-empty (dissoc colors target))]
          (assoc history :colors remaining)
          (dissoc history :colors))
        history)))

(defn- range-sample
  "Reserve a sibling's original endpoint while its gesture is open so its
  end can be undone, or its cancel restored, in either release order."
  [history target {:keys [schema native-value]} value]
  (if (and (component? target) (= :range (:type schema)))
    (let [lower? (zero? (peek target))
          sibling (if lower? 1 0)
          sibling-target (conj (parameter-target target) sibling)
          other (get-in history [:open sibling-target])
          live (nth native-value sibling)
          limit (if (= (get-in history [:generations sibling-target] 0) (:generation other))
                  ((if lower? min max) (:before other) live)
                  live)]
      ((if lower? min max) value limit))
    value))

(defn- write-value [history target {:keys [schema native-value]} value color]
  (let [base (parameter-target target)]
    (if (component? target)
      (when (and (params/finite-number? value)
                 (or (not= :color (:type schema)) (<= 0 value 1)))
        (let [color (when (= :color (:type schema)) (color-state history target schema native-value))
              coordinates (assoc (or (:coordinates color) native-value) (peek target) value)
              anchor (:anchor color)
              result (if (= coordinates (:coordinates anchor)) (:value anchor)
                         (edit/from-components schema coordinates))]
          (when (params/valid-value? schema result)
            {:history (if color
                        (remember-color history base (assoc color :coordinates coordinates :value result))
                        history)
             :value result})))
      (when (or (nil? schema) (params/valid-value? schema value))
        {:history (remember-color history base color) :value value}))))

(defn- prune [{:keys [limit nodes cursor] :as history}]
  (if (<= (count nodes) limit)
    history
    (let [oldest-first (sort (keys nodes))
          parents (into #{} (keep :parent) (vals nodes))
          alternate (first (remove #(or (= cursor %) (contains? parents %)) oldest-first))]
      (if (some? alternate)
        (update history :nodes dissoc alternate)
        (let [[root next-root] oldest-first]
          (assoc history :nodes (-> nodes
                                    (dissoc root)
                                    (assoc next-root {:parent nil}))))))))

(defn- record-edit [{:keys [cursor next-id] :as history}
                    target {:keys [actor control-id before after generation before-color]} target-display]
  (let [node (cond-> {:parent cursor :target target :actor actor :control-id control-id
                      :before before :after after :generation generation}
               target-display (assoc :target-display target-display)
               before-color (assoc :before-color before-color))]
    (prune (-> history
               (assoc-in [:nodes next-id] node)
               (assoc :cursor next-id :next-id (inc next-id) :position (inc (position history)))))))

(defn- set-vector [history targets {:keys [target expected-value value target-display] :as action}]
  (let [{:keys [schema generation] current :value} (canonical history targets target true)
        type (:type schema)]
    (cond
      (not (compound-types type)) (rejected history :target-unavailable target)
      (active? history target) (rejected history :gesture-active target)
      (not= expected-value current) (rejected history :history-conflict target)
      (not (and (params/valid-value? schema value)
                (or (= :gradient type) (= (count current) (count value)))))
      (rejected history :invalid-value target)
      (= current value) (accepted history {})
      :else (accepted (record-edit (remember-color history target nil) target
                                   (assoc action :before current :after value :generation generation
                                          :before-color (get-in history [:colors target]))
                                   target-display)
                      {target value}))))

(defn- gesture-owner [action]
  (mapv action [:actor :control-id :gesture-id]))

(defn- start-gesture [history targets {:keys [target temporary?] :as action}]
  (let [temporary? (true? temporary?)
        cell (canonical history targets target temporary?)
        [actor control-id gesture-id :as owner] (gesture-owner action)]
    (cond
      (some nil? owner) (rejected history :invalid-gesture target)
      (nil? cell) (rejected history :target-unavailable target)
      (active? history target) (rejected history :gesture-active target)
      (>= (count (:open history)) open-limit) (rejected history :too-many-gestures target)
      :else (accepted (assoc-in history [:open target]
                                (cond-> {:actor actor :control-id control-id :gesture-id gesture-id
                                         :before (:value cell) :after (:value cell)
                                         :generation (:generation cell) :last-sequence 0}
                                  temporary? (assoc :temporary? true)
                                  (get-in history [:colors target])
                                  (assoc :before-color (get-in history [:colors target])))) {}))))

(defn- gesture-action
  [history targets {:keys [op target value sequence last-sequence target-display] :as action}]
  (let [{:keys [before after generation temporary? before-color] :as gesture} (get-in history [:open target])
        cell (canonical history targets target temporary?)
        owned-value? (current? cell generation after)]
    (cond
      (or (nil? gesture) (not= (gesture-owner action) (gesture-owner gesture)))
      (rejected history :unknown-gesture target)

      (= :gesture/sample op)
      (cond
        (not owned-value?) (rejected history :history-conflict target)
        (not (and (integer? sequence) (> sequence (:last-sequence gesture))))
        (rejected history :stale-sample target)
        (not (and (contains? action :value)
                  (if (component? target) (params/finite-number? value)
                      (valid-gesture-value? cell temporary? value))))
        (rejected history :invalid-value target)
        :else
        (let [value (range-sample history target cell value)
              value (cond
                      (and (component? target) (== before value)) before
                      (and (component? target) (== after value)) after
                      :else value)
              write (if (= after value) {:history history} (write-value history target cell value nil))]
          (if write
            (accepted (update-in (:history write) [:open target] assoc :after value :last-sequence sequence)
                      (if (= after value) {} {(parameter-target target) (:value write)}))
            (rejected history :invalid-value target))))

      (and (= :gesture/end op) temporary?)
      (rejected history :temporary-gesture target)

      (and (= :gesture/end op) (not= last-sequence (:last-sequence gesture)))
      (rejected history :stale-gesture-end target)

      :else
      (let [closed (update history :open dissoc target)]
        (cond
          (not owned-value?) (assoc (accepted closed {}) :discarded :history-conflict)
          (= before after) (accepted closed {})
          (= :gesture/cancel op)
          (if-let [write (write-value closed target cell before before-color)]
            (accepted (:history write) {(parameter-target target) (:value write)})
            (assoc (accepted closed {}) :discarded :history-conflict))
          :else (accepted (record-edit closed target gesture target-display) {}))))))

(defn- lineage [nodes start]
  (loop [id start, path []]
    (if (nil? id) path
        (recur (get-in nodes [id :parent]) (conj path id)))))

(defn- travel [{:keys [cursor nodes] :as history} targets destination]
  (let [from (lineage nodes cursor)
        to (lineage nodes destination)
        ancestor (first (filter (set to) from))
        backward (take-while #(not= ancestor %) from)
        forward (reverse (take-while #(not= ancestor %) to))
        steps (concat (map #(vector % :after :before) backward)
                      (map #(vector % :before :after) forward))
        original-values (into {} (map (fn [[target cell]] [(parameter-target target) (:value cell)])) targets)]
    (loop [remaining steps, next-history history, values {}]
      (if-let [[id read-key write-key] (first remaining)]
        (let [{:keys [target generation before-color] :as node} (get nodes id)
              cell (canonical next-history targets target true values)
              value (:value cell)
              next-value (get node write-key)]
          (cond
            (nil? cell) (rejected history :target-unavailable target)
            (active? history target) (rejected history :gesture-active target)
            (or (not= generation (:generation cell)) (not= (get node read-key) value))
            (rejected history :history-conflict target)
            (not= next-value (range-sample next-history target cell next-value))
            (rejected history :gesture-active target)
            :else (if-let [write (write-value next-history target cell next-value
                                             (when (= :before write-key) before-color))]
                    (recur (next remaining) (:history write)
                           (assoc values (parameter-target target) (:value write)))
                    (rejected history :history-conflict target))))
        (accepted (assoc next-history :cursor destination :position (inc (position history)))
                  (into {} (remove (fn [[target value]] (= value (get original-values target)))) values))))))

(defn- navigate [{:keys [cursor nodes] :as history} targets
                 {:keys [op expected-cursor expected-history-position node-id]}]
  (let [parent (get-in nodes [cursor :parent])]
    (cond
      (not= cursor expected-cursor) (rejected history :stale-history-cursor)
      (not= (position history) expected-history-position) (rejected history :stale-history-position)
      (= :history/undo op) (if (nil? parent) (rejected history :at-history-root)
                              (travel history targets parent))
      (not (contains? nodes node-id)) (rejected history :unknown-history-node)
      (and (= :history/redo op) (not= cursor (get-in nodes [node-id :parent])))
      (rejected history :not-a-history-child)
      :else (travel history targets node-id))))

(defn open-gestures
  "Open gestures by target. Each names its owner (:actor, :control-id,
  :gesture-id), its :last-sequence accepted sample and :temporary? when set,
  which is what an end or cancel under that owner must carry."
  [history]
  (into {} (map (fn [[target gesture]]
                  [target (cond-> (select-keys gesture [:actor :control-id :gesture-id :last-sequence :temporary?])
                            (component? target) (assoc :component (peek target)))]))
        (:open history)))

(defn tracked-targets
  "Every target the tree refers to: retained edits, open gestures and
  tracked generations."
  [{:keys [nodes open generations]}]
  (into (into (set (keys open)) (keys generations)) (keep :target) (vals nodes)))

(defn remove-targets
  "Drop every edit to `targets`, as when the cells they wrote are discarded.
  A child of a removed edit attaches to its nearest remaining ancestor, and a
  cursor on a removed edit moves there. Node IDs keep their order, so each
  parent still precedes its children. Open gestures and generations of those
  targets are dropped. A changed tree advances the position token, so travel
  computed against the old tree is refused."
  [{:keys [nodes cursor open generations] :as history} targets]
  (let [targets (set targets)
        removed (into #{} (keep (fn [[id node]] (when (contains? targets (:target node)) id))) nodes)
        live (fn [id] (loop [id id] (if (contains? removed id) (recur (get-in nodes [id :parent])) id)))
        tracked? (some #(contains? targets %) (concat (keys open) (keys generations)))]
    (if (and (empty? removed) (not tracked?))
      history
      (let [next-history (cond-> (assoc history
                                        :open (reduce dissoc (or open {}) targets)
                                        :generations (reduce dissoc (or generations {}) targets))
                           (seq removed)
                           (-> (assoc :nodes (into {} (keep (fn [[id node]]
                                                             (when-not (contains? removed id)
                                                               [id (cond-> node (some? (:parent node)) (update :parent live))])))
                                                   nodes)
                                      :cursor (live cursor))
                               (assoc :position (inc (position history)))))
            colors (select-keys (:colors next-history) (map parameter-target (tracked-targets next-history)))]
        (if (seq colors) (assoc next-history :colors colors) (dissoc next-history :colors))))))

(defn retarget
  "Address every edit, open gesture and generation of `from` to `to`, as when
  a cell passes to a new owner holding the same value and generation. Cursor,
  node IDs and position are unchanged.

  A `to` the tree already tracks is refused with an ExceptionInfo carrying
  :control/error :history-target-conflict and :details {:from :to}, so a
  host operation admitted by afterglow.control.model/apply-domain-command
  that retargets yields a structured rejection and the unchanged model."
  [{:keys [nodes open generations] :as history} from to]
  (when (contains? (tracked-targets history) to)
    (throw (ex-info "Edit history already tracks the destination target"
                    {:control/error :history-target-conflict :details {:from from :to to}})))
  (let [rename (fn [entries] (if (contains? entries from)
                               (-> entries (dissoc from) (assoc to (get entries from)))
                               entries))]
    (cond-> (assoc history :nodes (update-vals nodes #(if (= from (:target %)) (assoc % :target to) %)))
      open (assoc :open (rename open))
      generations (assoc :generations (rename generations)))))

(defn apply-action
  "Return next history and canonical writes for one admitted action. Commit both
  together through the show reducer, after validating all writes against current
  schemas. The caller supplies live cells keyed by target, each with :value
  and :generation. Supply :schema for temporary gestures on typed parameters.
  Advance the generation for canonical changes outside these actions, keeping
  generations with tracked targets. Supply native values for exact equality.

  The caller owns authentication, command receipts and deadline scheduling. The
  :open map belongs to the live show epoch and is excluded from saved history. Use
  a history created here or separately validated on import, with acyclic parents.
  Begin, sample, end and cancel use a stable trusted :actor, :control-id,
  :gesture-id and :target. Samples require increasing :sequence values. End
  requires :last-sequence from the final accepted sample, or zero for no samples.
  A four-element instance target adds a zero-based component index. Its cell
  carries the whole canonical value and schema, and its sample carries one
  scalar component. End commits the owned scalar and can carry authoritative
  :target-display data.
  Begin with :temporary? true requires Cancel and creates no history node.
  :history/set-vector compares :expected-value and records one typed vector,
  color or gradient write.
  Undo, redo and select require :expected-cursor and :expected-history-position.
  Redo and select use :node-id."
  [history targets {:keys [op] :as action}]
  (case op
    :gesture/begin (start-gesture history targets action)
    (:gesture/sample :gesture/end :gesture/cancel) (gesture-action history targets action)
    :history/set-vector (set-vector history targets action)
    (:history/undo :history/redo :history/select) (navigate history targets action)
    (rejected history :unknown-history-operation)))
