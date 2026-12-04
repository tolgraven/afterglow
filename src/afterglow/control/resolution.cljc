(ns afterglow.control.resolution
  "Infer physical channel precision from an immutable fixture patch and authored
  output expressions. A binding with no physical destination stays continuous."
  (:require [afterglow.render.blocks.library :as materials]
            [afterglow.render.photometry :as photometry]
            [clojure.set :as set]))

(defn- id-key [x] (if (string? x) (keyword x) x))

(defn- field [m k] (get m k (get m (name k))))

(defn- width [spec]
  (cond
    (and (integer? spec) (pos? spec)) 8
    (and (vector? spec) (= 2 (count spec)) (every? #(and (integer? %) (pos? %)) spec)) 16
    (map? spec) (cond (or (field spec :fine-offset) (field spec :fine)) 16
                      (or (field spec :offset) (field spec :coarse)) 8)))

(defn- largest [bits] (when (seq bits) (reduce max bits)))

(defn- fixture-widths [fixture]
  (let [channels (or (field fixture :channels) (field fixture :compiled-channels))
        direct (into {} (keep (fn [[attr spec]] (when-let [n (width spec)] [(id-key attr) n]))) channels)
        rgb? (every? direct [:red :green :blue])
        color-channels (cond-> [:red :green :blue] (= :extract-min (id-key (field fixture :rgbw-policy))) (conj :white))
        movement (when (every? direct [:pan :tilt]) (max (:pan direct) (:tilt direct)))
        intensity (or (:dimmer direct) (largest (keep direct (keys photometry/emitter-spectrum))))]
    (cond-> direct
      intensity (assoc :dimmer intensity)
      rgb? (assoc :color (largest (keep direct color-channels)))
      movement (assoc :aim movement :direction movement))))

(defrecord PatchWidths [all by-id])

(defn patch-widths
  "Build once per rig revision. Passing the result to parameter-bits avoids
  revisiting every LED head for each encoder or Studio widget."
  [fixtures]
  (let [by-id (into {} (map (fn [fixture] [(field fixture :id) (fixture-widths fixture)])) fixtures)]
    (->PatchWidths (reduce (partial merge-with max) {} (vals by-id)) by-id)))

(defn- output-entries [outputs bindings]
  (if (map? outputs)
    ;; Match Tolglow's registry/output-entries when assigning block indices.
    (let [indexed? (some (fn [[kind index]] (and (= :outputs kind) (nat-int? index))) (keys bindings))]
      (map (fn [[attr expr]] {:attribute attr :value expr})
           (if indexed? (sort-by (comp str key) outputs) outputs)))
    outputs))

(defn- binding-base [binding fallback]
  (get binding :base (get binding "base" fallback)))

(declare chain-references?)

(defn- references? [bindings catalog param expression current visited]
  (boolean
   (some (fn [node]
           (when (map? node)
             (let [op (id-key (field node :op)) k (id-key (field node :key))
                   ref (case op :param [:params k] :varying [:varyings k]
                             :variable (into [:variables] (map id-key) (or (field node :path) [k])) nil)
                   raw-param? (and (= :param op) (= param k))]
               (if-let [binding (and ref (get bindings ref))]
                 (cond
                   ;; Within its own chain, a parameter or variable reads its raw input.
                   (and (= ref current) (#{:param :variable} op)) raw-param?
                   (contains? visited ref) false
                   :else (let [fallback (when (= :param op) {:op :param :key k})]
                           (chain-references? bindings catalog param binding (binding-base binding fallback)
                                              ref (conj visited ref))))
                 raw-param?))))
         (tree-seq coll? seq expression))))

(defn- literal-amount [amount]
  (let [value (if (= :const (id-key (field amount :op))) (field amount :value) amount)]
    (when (number? value) value)))

(defn- prefab-signal [template stage]
  (when template
    (try
      (materials/signal template (field stage :inputs) (field stage :coordinates))
      (catch #?(:clj clojure.lang.ExceptionInfo :cljs :default) _ nil))))

(defn- chain-references? [bindings catalog param binding base current visited]
  ;; A full replacement discards the signal before it, including earlier stages.
  (loop [stages (rseq (vec (field binding :stages)))]
    (if-let [stage (first stages)]
      (let [template (get catalog (id-key (field stage :block)))
            mode (id-key (or (field stage :mode) (field template :mode)))
            amount (get stage :amount (get stage "amount" ::absent))
            literal (literal-amount amount)]
        (cond
          (and literal (zero? literal)) (recur (next stages))
          (references? bindings catalog param [(prefab-signal template stage) amount] current visited) true
          (and (= :replace mode) (or (= ::absent amount) (and literal (== 1 literal)))) false
          :else (recur (next stages))))
      (references? bindings catalog param base current visited))))

(defn- output-references? [bindings catalog param index attr value]
  (let [[path binding] (when (and (some? index) (seq bindings))
                         (or (find bindings [:outputs index]) (find bindings [:outputs attr])))]
    (if binding
      (chain-references? bindings catalog param binding (binding-base binding value) path #{path})
      (references? bindings catalog param value nil #{}))))

(defn- targets [ids] (when (coll? ids) (set ids)))

(defn- intersection [a b] (cond (nil? a) b (nil? b) a :else (set/intersection a b)))

(defn parameter-bits
  "Return the finest patched channel width reached by this parameter, or nil.
  Output, definition and optional instance target IDs intersect. Accepts a
  fixture collection or patch-widths result. String and keyword fixture IDs
  retain their original identity, including in Transit data."
  ([fixtures definition parameter] (parameter-bits fixtures definition parameter nil))
  ([fixtures definition parameter instance-targets]
   (let [patch (if (instance? PatchWidths fixtures) fixtures (patch-widths fixtures))
         param (id-key parameter)
         bindings (field definition :blocks)
         catalog (when (seq bindings)
                   (merge materials/built-in (field definition :imported-prefabs) (field definition :prefabs)))
         selected (intersection (targets (field definition :targets)) (targets instance-targets))
         bits (fn [index output]
                (let [attr (id-key (field output :attribute))]
                  (when (output-references? bindings catalog param index attr (field output :value))
                    (if-some [ids (intersection selected (targets (field output :targets)))]
                      (largest (keep #(get-in (:by-id patch) [% attr]) ids))
                      (get (:all patch) attr)))))
         outputs (output-entries (field definition :outputs) bindings)
         transforms (field (field definition :layer) :transforms)]
     (largest (concat (keep identity (map-indexed bits outputs)) (keep (partial bits nil) transforms))))))

(defn fine-step
  "Relative increment for a physical continuous control. Bounds within [0,1]
  constrain a normalized output without stretching its encoded channel span.
  Other control units use their declared range, e.g. cycles or degrees."
  [bits [low high]]
  (when (and (#{8 16} bits) (number? low) (number? high) (< low high))
    (/ (if (<= 0 low high 1) 1.0 (double (- high low))) (if (= bits 16) 65535.0 255.0))))
