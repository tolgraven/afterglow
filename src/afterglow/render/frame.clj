(ns afterglow.render.frame
  "Deterministic fixture resolution and owned DMX packing without I/O.

  Inputs use linear RGB and normalized scalar attributes [0,1]. Geometry uses
  metres, +Y up, a local forward direction of +Z, positive yaw toward +X and
  positive elevation toward +Y. This is a new explicit fixture contract, not
  an implementation of all legacy fixture function ranges/optics."
  (:require [afterglow.render.atmosphere :as atmosphere]
            [afterglow.render.coverage :as coverage]
            [afterglow.render.dmx :as dmx]
            [afterglow.render.emission.dense :as emission]
            [afterglow.render.fields :as fields]
            [afterglow.render.layers :as layers]
            [afterglow.render.hdr :as hdr]
            [afterglow.render.hdr.packed :as packed-hdr]
            [afterglow.render.optics :as optics]
            [afterglow.render.photometry :as photometry]
            [afterglow.render.typed-layers :as typed-layers]
            [afterglow.runtime.faults :as faults])
  (:import [java.util.concurrent.atomic AtomicReferenceArray]))

(def ^:private emitter-attributes (set (keys photometry/emitter-spectrum)))

(def ^:private extra-emitters (apply dissoc photometry/emitter-spectrum [:red :green :blue :white]))

(def ^:private geometric-attributes #{:aim :direction})

(def ^:private rgb-attributes [:red :green :blue])

(def ^:private rgbw-attributes (conj rgb-attributes :white))

;; Final fields, no mutable buffers: safe to share between render workers/frames.
(deftype ChannelScatter [^long universe ^long index ^long fineUniverse ^long fineIndex ^double pivot ^boolean coarseRange])

(deftype DenseChannel [^long kind ^long slot ^long compactIndex scatter fallback])

(deftype EmitterTint [attribute ^long slot ^double red ^double green ^double blue])

(deftype ColorCorrection [^double red ^double green ^double blue ^double white])

(deftype DenseFixture [^boolean emitter ^boolean dimmer ^boolean extractMin emission channels tints correction])

;; The patch's bounded memo of typed batch target plans (see target-plan). It
;; prints as one short line, not as its slots.
(deftype PlanTable [^long salt ^java.util.concurrent.atomic.AtomicReferenceArray slots])

(deftype TargetPlans [^java.util.concurrent.atomic.AtomicReference table
                      ^java.util.concurrent.atomic.AtomicInteger sweep
                      ^java.util.concurrent.atomic.AtomicReference saturated]
  Object
  (toString [_] (str "TargetPlans["
                     (.length ^java.util.concurrent.atomic.AtomicReferenceArray (.-slots ^PlanTable (.get table)))
                     " slots]")))

(defn- compile-color-correction [trims]
  (when (seq trims)
    (ColorCorrection. (double (get trims :red 1.0)) (double (get trims :green 1.0))
                      (double (get trims :blue 1.0)) (double (get trims :white 1.0)))))

(def ^:private compact-specs
  [[:pan :number 1] [:tilt :number 1] [:focus :number 1] [:zoom :number 1] [:strobe :number 1]
   [:emitted-color :vec3 3] [:intensity :number 1] [:aim :vec3 3] [:direction :vec3 3]])

(def ^:private compact-channel-indices {:pan 0 :tilt 1 :focus 2 :zoom 3 :strobe 4 :shutter 9})

(defn- packed-number? [value]
  (or (instance? Double value) (instance? Float value) (integer? value)))

(defn- fail! [message data]
  (throw (ex-info message (assoc data :type ::invalid-frame))))

(defmacro ^:private with-effect-source [source & body]
  `(try ~@body
        (catch Exception error# (throw (faults/attributed-error error# ~source)))))

(defn- finite? [x]
  (and (number? x) (Double/isFinite (double x))))

(defn- unit? [x] (and (finite? x) (<= 0 x) (<= x 1)))

(defn- vec3? [x] (and (vector? x) (= 3 (count x)) (every? finite? x)))

(defn- positive-int? [x] (and (integer? x) (pos? x) (<= x Integer/MAX_VALUE)))

(defn- clamp [x lo hi] (min hi (max lo x)))

(defn- channel-spec [spec]
  (cond (integer? spec) {:offset spec}
        (and (vector? spec) (= 2 (count spec))) {:offset (first spec) :fine-offset (second spec)}
        (map? spec) spec
        :else nil))

(defn- channel-address [fixture offset]
  (let [linear (+ (- (:address fixture) 1) (- offset 1))
        universe (+ (:universe fixture) (quot linear 512))]
    (when (> universe Integer/MAX_VALUE)
      (fail! "Fixture span exceeds supported universe range" {:fixture-id (:id fixture) :universe universe}))
    [universe (mod linear 512)]))

(defn- calibration-valid? [spec]
  (or (nil? spec)
      (and (vector? spec) (= 2 (count spec)) (every? finite? spec)
           (<= 0 (first spec) 255) (not (zero? (second spec))))
      (and (map? spec) (finite? (:min-deg spec)) (finite? (:max-deg spec))
           (finite? (- (:max-deg spec) (:min-deg spec)))
           (< (:min-deg spec) (:max-deg spec)))))

(defn- function-range? [attribute channel]
  (or (= attribute :fog) (seq (:functions channel))))

(defn- compile-scatter [universe-indices attribute {:keys [coarse fine inverted-from] :as channel}]
  (assoc channel ::coarse-range? (boolean (function-range? attribute channel))
         ::compact-index (get compact-channel-indices attribute)
         ::scatter (when (or (nil? inverted-from) (packed-number? inverted-from))
                     (ChannelScatter. (long (get universe-indices (first coarse))) (long (second coarse))
                                      (long (if fine (get universe-indices (first fine)) -1))
                                      (long (if fine (second fine) -1)) (double (or inverted-from -1.0))
                                      (boolean (function-range? attribute channel))))))

(defn- emission-off-bytes [fixtures]
  (into {}
        (for [fixture fixtures
              [attribute {:keys [coarse fine inverted-from] :as channel}] (:compiled-channels fixture)
              ;; Match the pivot representation used by the channel packer.
              :when (and (zero? (double (or inverted-from -1)))
                         (or (= :dimmer attribute) (contains? emitter-attributes attribute)))
              :let [word (long (emission/packed-word channel 0.0 false))]
              entry (if fine
                      [[coarse (unsigned-bit-shift-right word 8)] [fine (bit-and word 255)]]
                      [[coarse word]])]
          entry)))

(defn physical-off-bytes
  "Sparse physical slot values to overlay on zero-filled idle DMX universes."
  [{:keys [::idle-off-bytes fixtures fog-off-bytes]}]
  (or idle-off-bytes (into (or fog-off-bytes {}) (emission-off-bytes fixtures))))

(defn- validate-footprints! [fixtures slots]
  (when (some #(contains? % :footprint) fixtures)
    (doseq [fixture fixtures :when (contains? fixture :footprint)]
      (let [footprint (:footprint fixture)
            mapped (mapcat (fn [[_ channel]] (remove nil? [(:offset channel) (:fine-offset channel)]))
                           (:compiled-channels fixture))]
        (when-not (and (positive-int? footprint) (every? #(<= % footprint) mapped))
          (fail! "Explicit fixture footprint must be positive and cover every mapped offset"
                 {:fixture-id (:id fixture) :footprint footprint}))
        ;; Validate the physical end without allocating one entry per reserved
        ;; byte; a sparse mode may reserve a large span with few mapped channels.
        (channel-address fixture footprint)))
    (let [reserved-ids (into #{} (keep #(when (contains? % :footprint) (:id %))) fixtures)
          ranges (concat
                   (for [fixture fixtures :when (contains? fixture :footprint)
                         :let [start (+ (* (long (:universe fixture)) 512) (dec (:address fixture)))]]
                     {:fixture-id (:id fixture) :start start :end (+ start (dec (:footprint fixture)))})
                   (for [{:keys [fixture-id slot]} slots :when (not (contains? reserved-ids fixture-id))
                         :let [start (+ (* (long (first slot)) 512) (second slot))]]
                     {:fixture-id fixture-id :start start :end start}))]
      (doseq [[left right] (partition 2 1 (sort-by :start ranges))]
        (when (<= (:start right) (:end left))
          (fail! "Fixture physical footprints overlap" {:left left :right right}))))))

(def ^:private ^:const target-plan-slots 128)

(def ^:private ^:const target-plan-max-slots 2048)

(defn- compile-patch-uncached
  "Validate and compile fixtures to reusable immutable channel scatter metadata.

  Channel offsets are 1-based relative to fixture :address. Crossing address 512
  advances the universe, including fine channels. Channel values are an offset,
  [coarse fine], or {:offset n :fine-offset n :inverted-from 0|1|...255}.
  :rgbw-policy is :none or :extract-min (requires a white channel).
  :color-correction may trim generated RGBW drives after extraction.
  Optional :rotation-deg is [x y z], applied X then Y then Z.
  Axis calibration is {:min-deg a :max-deg b}, or legacy [center half-circle]
  values in DMX units. Optional :footprint reserves every physical channel in
  that span and must cover all mapped coarse/fine offsets. Without it only mapped
  channels are reserved. Compilation rejects duplicate IDs and all collisions."
  [fixtures]
  (when-not (vector? fixtures) (fail! "Fixtures must be a vector" {:path [:fixtures]}))
  (when-not (= (count fixtures) (count (set (map :id fixtures))))
    (fail! "Fixture IDs must be unique" {:path [:fixtures]}))
  (let [supported-sets (java.util.HashMap.)
        compiled
        (mapv
         (fn [index fixture]
           (let [{:keys [id position surface-uv universe address channels calibration]} fixture]
             (when (and (some? surface-uv)
                        (not (and (vector? surface-uv) (= 2 (count surface-uv)) (every? finite? surface-uv))))
               (fail! "Fixture surface UV must contain two finite coordinates"
                      {:path [:fixtures index :surface-uv] :fixture-id id}))
             (when (contains? fixture :fogger) (atmosphere/validate-fogger! fixture))
             (when-let [{:keys [path message]} (first (photometry/errors fixture))]
               (fail! message {:path (into [:fixtures index] path) :fixture-id id}))
             (when-not (and (map? fixture) (some? id)
                            (vec3? (or position [0 0 0]))
                            (integer? universe) (<= 0 universe Integer/MAX_VALUE)
                            (integer? address) (<= 1 address 512)
                            (map? channels) (seq channels) (every? keyword? (keys channels))
                            (not-any? #{:color :aim :direction} (keys channels))
                            (or (nil? calibration) (map? calibration))
                            (calibration-valid? (:pan calibration))
                            (calibration-valid? (:tilt calibration))
                            (or (nil? (:emission-color fixture))
                                (and (vec3? (:emission-color fixture)) (every? unit? (:emission-color fixture))))
                            (vec3? (:rotation-deg fixture [0 0 0])))
               (fail! "Invalid fixture identity, position, patch, rotation or calibration" {:fixture-id id}))
             (when-not (#{:none :extract-min} (:rgbw-policy fixture :none))
               (fail! "Unsupported RGBW policy" {:fixture-id id :policy (:rgbw-policy fixture)}))
             (when (and (= :extract-min (:rgbw-policy fixture)) (not (contains? channels :white)))
               (fail! "White extraction requires a white channel" {:fixture-id id}))
             (assoc fixture :position (or position [0 0 0])
                    :emission-color (or (:emission-color fixture) [1.0 1.0 1.0])
                    ::index index
                    ::emitter? (boolean (some #(contains? channels %) emitter-attributes))
                    ::dimmer? (contains? channels :dimmer)
                    ::rgb? (every? #(contains? channels %) rgb-attributes)
                    ;; Equal support sets share one instance, so a scan over
                    ;; many like fixtures can compare them by identity.
                    ::supported (let [supported (cond-> (conj (set (keys channels)) :dimmer)
                                                  (every? #(contains? channels %) rgb-attributes) (conj :color)
                                                  (and (contains? channels :pan) (contains? channels :tilt)) (conj :aim :direction))]
                                  (or (.putIfAbsent supported-sets supported supported) supported))
                    :compiled-channels
                    (into {}
                          (for [[attribute spec] channels]
                            (let [{:keys [offset fine-offset inverted-from] :as normalized} (channel-spec spec)]
                              (when-not (and normalized (positive-int? offset)
                                             (or (nil? fine-offset) (positive-int? fine-offset))
                                             (or (nil? inverted-from)
                                                 (and (finite? inverted-from) (<= 0 inverted-from 255))))
                                (fail! "Invalid channel offset or inversion" {:fixture-id id :attribute attribute}))
                              [attribute (assoc normalized :coarse (channel-address fixture offset)
                                                :fine (when fine-offset (channel-address fixture fine-offset)))]))))))
         (range) fixtures)
        slots (vec (for [fixture compiled
                         [attribute spec] (:compiled-channels fixture)
                         slot (remove nil? [(:coarse spec) (:fine spec)])]
                     {:slot slot :fixture-id (:id fixture) :attribute attribute}))
        collisions (filter #(> (count (val %)) 1) (group-by :slot slots))]
    (when (seq collisions)
      (fail! "Fixture channels overlap" {:collisions (into {} collisions)}))
    (validate-footprints! compiled slots)
    (let [universes (vec (sort (set (map (comp first :slot) slots))))
          universe-indices (zipmap universes (range))
          compiled (mapv
                    (fn [fixture]
                      (let [channels (:compiled-channels fixture)
                            channels (into {} (map (fn [[attr channel]]
                                                     [attr (compile-scatter universe-indices attr channel)])) channels)
                            emitters (select-keys channels emitter-attributes)
                            lamp? (and (:dimmer channels)
                                       (not-any? channels [:fog :haze :fan :relay :pump]))
                            light (when (or (seq emitters) lamp?)
                                    (cond-> emitters (:dimmer channels) (assoc :dimmer (:dimmer channels))))]
                        (assoc fixture :compiled-channels channels ::emission-channels light)))
                    compiled)
          base-attributes [:dimmer :red :green :blue :white :amber :uv]
          extra-attributes (sort (remove (set base-attributes) (set (mapcat (comp keys :channels) compiled))))
          attribute-slots (zipmap (concat base-attributes extra-attributes) (range 3 (+ 10 (count extra-attributes))))
          compiled (mapv (fn [{:keys [channels] :as fixture}]
                           (cond-> (assoc fixture ::tints
                                  (vec (for [[attr [response [r g b]]] extra-emitters
                                             :when (and (pos? response) (contains? channels attr))]
                                         (EmitterTint. attr (get attribute-slots attr) r g b))))
                             (:fogger fixture)
                             (update-in [:compiled-channels :fog] assoc
                                        ::fog-off (atmosphere/off-bytes fixture)
                                        ::fog-idle-level (atmosphere/physical-level
                                                           (get-in fixture [:compiled-channels :fog])
                                                           (first (get-in fixture [:fogger :dmx-range] [0 255]))))))
                         compiled)
          fog-off-bytes (into {} (mapcat #(get-in % [:compiled-channels :fog ::fog-off])) compiled)]
      {:type ::patch ::hdr-layout (delay (hdr/layout compiled attribute-slots))
       ::emission-layout (emission/compile-layout compiled universes ::emission-channels)
       ::corrected-targets (into [] (keep #(when (seq (:color-correction %)) (::index %))) compiled)
       :fog-off-bytes fog-off-bytes
       ::idle-off-bytes (into fog-off-bytes (emission-off-bytes compiled))
       :fixtures compiled :by-id (into {} (map (juxt :id identity) compiled))
       ::moving-heads (filterv #(contains? (::supported %) :aim) compiled)
       :target-order (mapv :id compiled) ::attribute-slots attribute-slots
       ::stride (+ 10 (count extra-attributes))
       ;; Object arrays: the packer walks every fixture and channel each frame.
       ::dense-fixtures
       (object-array
        (map (fn [fixture]
               (DenseFixture.
                (::emitter? fixture) (::dimmer? fixture) (= :extract-min (:rgbw-policy fixture))
                (:emission-color fixture [1.0 1.0 1.0])
                (object-array
                 (map (fn [[attribute channel]]
                        (DenseChannel. (long (case attribute :dimmer 0 :red 1 :green 2 :blue 3 :white 4 :fog (if (::fog-off channel) 7 6) (if (contains? extra-emitters attribute) 5 6)))
                                       (long (get attribute-slots attribute))
                                       (long (or (::compact-index channel) -1))
                                       (::scatter channel) channel)) (:compiled-channels fixture)))
                (::tints fixture) (compile-color-correction (:color-correction fixture)))) compiled))
       ;; A bounded memo of batch target plans (see target-plan). It holds only
       ;; derived, immutable answers; a lost race or eviction just recomputes one.
       ::target-plans (TargetPlans. (java.util.concurrent.atomic.AtomicReference.
                                     (PlanTable. 0 (AtomicReferenceArray. (int target-plan-slots))))
                                    (java.util.concurrent.atomic.AtomicInteger.)
                                    (java.util.concurrent.atomic.AtomicReference.))
       ::common-attributes (if (seq compiled)
                             (reduce (fn [common fixture] (into #{} (filter (::supported fixture)) common))
                                     (::supported (first compiled)) (rest compiled)) #{})
       :universes universes})))

;; Many callers compile the same rig vector (save validation, budgets,
;; substitution, the show loop). A compiled patch is immutable apart from its
;; target-plan memo, which only holds derived answers, so the last few patches
;; are shared by fixtures-vector identity. A hit also needs every fixture to be
;; the same object as when compiled, because `vec` of a small Object[] aliases
;; the array. Patches are softly held so a dropped rig can be collected, and
;; failures are never cached. Plain `def`: a namespace reload clears it.
(def ^:private ^:const patch-memo-slots 4)

(def ^:private patch-memo (java.util.concurrent.atomic.AtomicReference. []))

(defn- memo-hit [fixtures [cached ^objects snapshot ^java.lang.ref.SoftReference held]]
  (when (and (identical? cached fixtures) (== (alength snapshot) (count fixtures)))
    (when-let [patch (.get held)]
      (when (loop [i 0]
              (or (== i (alength snapshot))
                  (and (identical? (aget snapshot i) (nth fixtures i)) (recur (inc i)))))
        patch))))

(defn compile-patch
  "Compile fixtures as `compile-patch-uncached` does. An identical fixtures
  vector holding the same fixture objects returns the same patch while it is
  among the last few compiled. Callers that own a rig revision should still
  hold their patch."
  [fixtures]
  (or (when (vector? fixtures)
        (some #(memo-hit fixtures %) (.get ^java.util.concurrent.atomic.AtomicReference patch-memo)))
      (let [patch (compile-patch-uncached fixtures)
            entry [fixtures (object-array fixtures) (java.lang.ref.SoftReference. patch)]]
        (.updateAndGet ^java.util.concurrent.atomic.AtomicReference patch-memo
                       (reify java.util.function.UnaryOperator
                         (apply [_ entries]
                           (into [entry]
                                 (comp (remove (fn [[cached _ ^java.lang.ref.SoftReference held]]
                                                 (or (identical? cached fixtures) (nil? (.get held)))))
                                       (take (dec patch-memo-slots)))
                                 entries))))
        patch)))

(defn validate-patch
  "Return [] when a patch compiles, otherwise structured validation errors."
  [fixtures]
  (try (compile-patch fixtures) []
       (catch clojure.lang.ExceptionInfo error
         [(assoc (ex-data error) :message (.getMessage error))])))

(defn- double3? [v]
  (and (instance? clojure.lang.PersistentVector v) (== 3 (count v))
       (instance? Double (nth v 0)) (instance? Double (nth v 1)) (instance? Double (nth v 2))))

(defn- mix-replace ^double [^double o ^double before ^double v]
  (+ before (* o (- v before))))

(defn- mix-add ^double [^double o ^double before ^double v]
  (+ before (* o (- (+ before v) before))))

(defn- blend-double3
  "`blend-value-general` for three Doubles under :replace or :add, with the
  same operation order in primitive arithmetic: bit-identical, with no
  closure or boxed step per component."
  [previous value add? opacity]
  (let [p0 (if previous (double (nth previous 0)) 0.0)
        p1 (if previous (double (nth previous 1)) 0.0)
        p2 (if previous (double (nth previous 2)) 0.0)
        v0 (double (nth value 0)) v1 (double (nth value 1)) v2 (double (nth value 2))]
    (if (== 1 opacity)
      (if add? [(+ p0 v0) (+ p1 v1) (+ p2 v2)] value)
      (let [o (double opacity)]
        (if add?
          [(mix-add o p0 v0) (mix-add o p1 v1) (mix-add o p2 v2)]
          [(mix-replace o p0 v0) (mix-replace o p1 v1) (mix-replace o p2 v2)])))))

(defn- blend-value-general [previous value blend opacity]
  (let [op (case blend :replace (fn [_ value] value) :max max :add +)
        composite (if (== 1 opacity) op (fn [before value] (+ before (* opacity (- (op before value) before)))))]
    (if (vector? value)
      (mapv composite (or previous (vec (repeat (count value) 0))) value)
      (composite (or previous 0) value))))

(defn- blend-value [previous value blend opacity]
  (if (and (or (identical? :replace blend) (identical? :add blend))
           (double3? value) (or (nil? previous) (double3? previous))
           (or (instance? Double opacity) (and (number? opacity) (== 1 opacity))))
    (blend-double3 previous value (identical? :add blend) opacity)
    (blend-value-general previous value blend opacity)))

(defn- profiled-fog-channel [fixture]
  (let [channel (get-in fixture [:compiled-channels :fog])]
    (when (::fog-off channel) channel)))

(defn- blend-profiled-fog [channel previous value blend opacity]
  (let [start (or previous (::fog-idle-level channel))
        end (blend-value previous value blend 1)]
    (if (unit? end)
      (atmosphere/mix-physical-level channel start end opacity)
      ;; A partial add can fit even when its full logical endpoint overflows.
      ;; Keep that range check and mix along the representable part of the ramp.
      (let [partial-level (blend-value previous value blend opacity)]
        (if (< start partial-level 1)
          (atmosphere/mix-physical-level channel start 1 (/ (- partial-level start) (- 1 start)))
          partial-level)))))

(defn- blend-field [fixture attribute previous value blend opacity]
  (if-let [channel (when (and (= :fog attribute) (not (== 1 opacity)))
                     (profiled-fog-channel fixture))]
    (blend-profiled-fog channel previous value blend opacity)
    (blend-value previous value blend opacity)))

(defn- assignment-value? [attribute value hdr?]
  (let [level? (if (and hdr? (hdr/light-attributes attribute))
                 #(and (finite? %) (not (neg? %))) unit?)]
    (case attribute
      :color (and (vec3? value) (every? level? value))
      (:aim :direction) (vec3? value)
      (level? value))))

(defn- validate-assignment!
  ([fixture target-id attribute value blend assignment hdr?]
   (when-not (map? assignment)
     (fail! "Invalid assignment target, attribute, blend or value" {:assignment assignment}))
   (validate-assignment! fixture target-id attribute value blend (:opacity assignment 1) assignment hdr?))
  ([fixture target-id attribute value blend opacity assignment hdr?]
   (when-not (and fixture (keyword? attribute) (#{:replace :max :add} blend)
                  (assignment-value? attribute value (and hdr? (::emission-channels fixture))) (unit? opacity))
     ;; A typed row needs an assignment map only when reporting an invalid value.
     (fail! "Invalid assignment target, attribute, blend or value"
            {:assignment (or assignment {:target-id target-id :attribute attribute :value value
                                         :blend blend :opacity opacity})}))
   (when (and (= attribute :color) (not (::rgb? fixture)))
     (fail! "Color assignment requires red, green and blue channels" {:target-id target-id}))
   (when-not (contains? (::supported fixture) attribute)
     (fail! "Fixture does not implement assigned attribute" {:target-id target-id :attribute attribute}))
   (when (and (contains? geometric-attributes attribute) (not= :replace blend))
     (fail! "Geometry assignments require :replace blend" {:target-id target-id :attribute attribute}))))

(defn- merge-general-value!
  [^objects targets ^objects geometry-sources source fixture target-id attribute value blend opacity hdr? detached-replacement?]
  (when (pos? opacity)
    (let [index (int (::index fixture))
          attributes (or (aget targets index) (transient {}))
          blended (if detached-replacement?
                    value
                    (let [result (blend-field fixture attribute (get attributes attribute) value blend opacity)]
                      (when-not (assignment-value? attribute result (and hdr? (::emission-channels fixture)))
                        (fail! "Blended assignment exceeds its finite attribute range"
                               {:target-id target-id :attribute attribute :value result}))
                      result))]
      (aset targets index (assoc! attributes attribute blended))
      (when (and geometry-sources (geometric-attributes attribute))
        ;; Nil deliberately clears an earlier attributed write. An unattributed
        ;; replacement must not blame the effect that it superseded.
        (aset geometry-sources index (assoc (aget geometry-sources index) attribute source))))))

(defn- merge-general-assignments!
  [patch ^objects targets assignments ^objects geometry-sources source]
  (let [by-id (:by-id patch), hdr? (::hdr? patch)]
    (doseq [{:keys [target-id attribute value blend opacity] :or {blend :replace opacity 1} :as assignment} assignments]
      (let [fixture (get by-id target-id)]
        (validate-assignment! fixture target-id attribute value blend assignment hdr?)
        (merge-general-value! targets geometry-sources source fixture target-id attribute value blend opacity hdr? false)))))

(defn- persist-assignments! [^objects targets]
  (dotimes [index (alength targets)]
    (when-let [attributes (aget targets index)]
      (aset targets index (persistent! attributes))))
  targets)

(defn- reduce-assignments [patch assignments]
  (when-not (vector? assignments) (fail! "Assignments must be a vector" {}))
  ;; Scratch storage is private to this evaluation. Stable target indices avoid
  ;; rebuilding the outer persistent map for every per-pixel contribution.
  (let [targets (object-array (count (:fixtures patch)))]
    (merge-general-assignments! patch targets assignments nil nil)
    (persist-assignments! targets)))

(defn- rotate [v axis radians]
  (let [[x y z] v, c (Math/cos radians), s (Math/sin radians)]
    (case axis
      :x [x (- (* y c) (* z s)) (+ (* y s) (* z c))]
      :y [(+ (* x c) (* z s)) y (- (* z c) (* x s))]
      :z [(- (* x c) (* y s)) (+ (* x s) (* y c)) z])))

(defn- local-direction [fixture direction]
  (let [[x y z] (:rotation-deg fixture [0 0 0])]
    (-> direction
        (rotate :z (Math/toRadians (- (double z))))
        (rotate :y (Math/toRadians (- (double y))))
        (rotate :x (Math/toRadians (- (double x)))))))

(defn- axis-calibration [fixture axis]
  (or (get-in fixture [:calibration axis])
      (if (= axis :pan) {:min-deg -180 :max-deg 180} {:min-deg -90 :max-deg 90})))

(defn- mechanical-degrees [fixture axis value]
  (let [calibration (axis-calibration fixture axis)]
    (if (vector? calibration)
      (let [[center half-circle] calibration]
        (* 180.0 (/ (- (* 255.0 value) center) half-circle)))
      (let [{:keys [min-deg max-deg]} calibration]
        (+ min-deg (* (double value) (- max-deg min-deg)))))))

(defn fixture-pose
  "Project the committed normalized pan/tilt command through the fixture's
  calibration and mount rotation. Works on rich or projected compact target
  values. Degrees retain mechanical travel through wraps. The unit direction
  is in world space. Returns nil when either channel value is unavailable.
  An aimed point and its requested angles remain separate in the original
  output. Call on selected heads when their pose is needed."
  [fixture output]
  (let [pan (get output :pan (get-in output [:channels :pan]))
        tilt (get output :tilt (get-in output [:channels :tilt]))]
    (when (and (unit? pan) (unit? tilt))
      (let [yaw (mechanical-degrees fixture :pan pan)
            elevation (mechanical-degrees fixture :tilt tilt)
            p (Math/toRadians yaw)
            t (Math/toRadians elevation)
            horizontal (Math/cos t)
            [x y z] (:rotation-deg fixture [0 0 0])]
        {:pan-deg yaw :tilt-deg elevation
         :direction (-> [(* (Math/sin p) horizontal) (Math/sin t) (* (Math/cos p) horizontal)]
                        (rotate :x (Math/toRadians (double x)))
                        (rotate :y (Math/toRadians (double y)))
                        (rotate :z (Math/toRadians (double z))))}))))

(defn- closer-pan
  "Prefer a reachable angle. Preserve the first equally close candidate."
  [previous a b]
  (let [a-legal? (unit? a)
        b-legal? (unit? b)]
    (cond
      (not= a-legal? b-legal?) (if b-legal? b a)
      (< (Math/abs (double (- b previous))) (Math/abs (double (- a previous)))) b
      :else a)))

(defn- normalized-angle [fixture axis degrees previous]
  (let [calibration (axis-calibration fixture axis)
        convert (if (vector? calibration)
                  (fn [angle] (/ (+ (first calibration) (* (/ angle 180.0) (second calibration))) 255.0))
                  (fn [angle] (/ (- angle (:min-deg calibration))
                                 (- (:max-deg calibration) (:min-deg calibration)))))
        direct (convert degrees)
        value (if (= axis :tilt)
                direct
                (let [target (or previous (convert 0))
                      nearest (closer-pan target direct (convert (- degrees 360)))]
                  (closer-pan target nearest (convert (+ degrees 360)))))]
    {:value (clamp value 0 1) :reachable? (unit? value) :degrees degrees}))

(defn- check-movement-history! [fixture previous]
  (doseq [axis [:pan :tilt] :let [value (get previous axis)]]
    (when (and (some? value) (not (unit? value)))
      (fail! "Previous pan/tilt must be normalized finite values" {:fixture-id (:id fixture) :axis axis}))))

(defn- resolve-geometry [fixture assigned previous source]
  (if (or (:aim assigned) (:direction assigned))
    (do
      (check-movement-history! fixture previous)
      (with-effect-source source
        (let [direction (if (:aim assigned) (mapv - (:aim assigned) (:position fixture)) (:direction assigned))
              [x y z] (local-direction fixture direction)
              magnitude (Math/sqrt (+ (* x x) (* y y) (* z z)))]
          (when-not (and (finite? magnitude) (pos? magnitude))
            (fail! "Aim/direction must have finite nonzero distance" {:fixture-id (:id fixture)}))
          (when-not (and (contains? (:channels fixture) :pan) (contains? (:channels fixture) :tilt))
            (fail! "Aim/direction requires pan and tilt channels" {:fixture-id (:id fixture)}))
          (let [pan-deg (Math/toDegrees (Math/atan2 x z))
                tilt-deg (Math/toDegrees (Math/atan2 y (Math/sqrt (+ (* x x) (* z z)))))
                pan (normalized-angle fixture :pan pan-deg (:pan previous))
                tilt (normalized-angle fixture :tilt tilt-deg (:tilt previous))]
            ;; Explicit geometric output takes precedence over direct pan/tilt.
            ;; Attributes inside one kind retain input order.
            (assoc assigned :pan (:value pan) :tilt (:value tilt)
                   :pan-deg pan-deg :tilt-deg tilt-deg
                   :direction (mapv #(/ % magnitude) direction)
                   :aim-reachable? (and (:reachable? pan) (:reachable? tilt)))))))
    assigned))

(defn aim-reachable?
  "Can the calibrated physical renderer point this head's centre ray at a world
  point in metres? Fixed fixtures and a target at the lens have no aim solution."
  [fixture point]
  (let [origin (:position fixture [0 0 0])]
    (boolean (and (contains? (:channels fixture) :pan) (contains? (:channels fixture) :tilt)
                  (vec3? point) (not (every? zero? (map - point origin)))
                  (:aim-reachable? (resolve-geometry (assoc fixture :position origin) {:aim point} nil nil))))))

(defn- apply-solved-geometry [fixture assigned previous solution source]
  (check-movement-history! fixture previous)
  (with-effect-source source
    (let [{:keys [pan tilt pan-deg tilt-deg aim-reachable?]} solution
          direction (if (:aim assigned) (mapv - (:aim assigned) (:position fixture)) (:direction assigned))
          [x y z] (mapv double direction)
          magnitude (Math/sqrt (+ (* x x) (* y y) (* z z)))]
      (when-not (and (unit? pan) (unit? tilt) (finite? pan-deg) (finite? tilt-deg)
                     (boolean? aim-reachable?) (Double/isFinite magnitude) (pos? magnitude))
        (fail! "Invalid calibrated movement result" {:fixture-id (:id fixture)}))
      (assoc assigned :direction (mapv #(/ % magnitude) direction)
             :pan pan :tilt tilt :pan-deg pan-deg :tilt-deg tilt-deg :aim-reachable? aim-reachable?))))

(declare pack-value!)

(defn- create-buffers [patch]
  (let [universe-ids (:universes patch)
        universe-count (count universe-ids)
        ^objects indexed (object-array universe-count)]
    (loop [index 0, universes (sorted-map)]
      (if (< index universe-count)
        (let [buffer (byte-array 512)]
          (aset indexed (int index) buffer)
          (recur (inc index) (assoc universes (nth universe-ids index) buffer)))
        {:indexed indexed :universes universes}))))

(defn- write-off-bytes! [universes off-bytes]
  (reduce-kv (fn [_ [u index] value]
               (aset-byte ^bytes (get universes u) (int index) (unchecked-byte value))
               nil) nil off-bytes))

(defn idle-universes
  "New, exclusively owned shutdown buffers with physical emission and fog off
  bytes. Other slots start at zero."
  [patch]
  (let [buffers (:universes (create-buffers patch))]
    (write-off-bytes! buffers (physical-off-bytes patch))
    buffers))

(defn- pack-scatter! [^objects buffers ^ChannelScatter channel ^double level]
  (let [value (* 255.0 level)
        pivot (.-pivot channel)
        value (if (and (>= pivot 0.0) (>= value pivot)) (- 255.0 (- value pivot)) value)
        ^bytes coarse (aget buffers (int (.-universe channel)))
        index (int (.-index channel))]
    (if (neg? (.-fineUniverse channel))
      (aset coarse index (unchecked-byte (Math/round value)))
      (let [^bytes fine (aget buffers (int (.-fineUniverse channel)))
            code (dmx/fine-word value (.-coarseRange channel))]
        (aset coarse index (unchecked-byte (unsigned-bit-shift-right code 8)))
        (aset fine (int (.-fineIndex channel)) (unchecked-byte code))))))

(defn- create-compact [patch]
  (let [count (count (:fixtures patch))
        fields (cond-> compact-specs (contains? (::attribute-slots patch) :shutter) (conj [:shutter :number 1]))
        arrays (object-array (map (fn [[_ _ components]] (double-array (* count components))) fields))
        masks (object-array (map (fn [_] (boolean-array count)) fields))]
    {:arrays arrays :masks masks
     :view {:count count :target-order (:target-order patch)
            :fields (into {} (map-indexed (fn [index [attribute type components]]
                                           [attribute {:type type :components components
                                                       :values (aget arrays index) :valid (aget masks index)}]) fields))}}))

(defn- compact-scalar! [compact field index value]
  (let [^doubles values (aget ^objects (:arrays compact) (int field))
        ^booleans valid (aget ^objects (:masks compact) (int field))]
    (aset-double values (int index) (double value))
    (aset-boolean valid (int index) true)))

(defn- compact-vector! [compact field index value]
  (let [^doubles values (aget ^objects (:arrays compact) (int field))
        ^booleans valid (aget ^objects (:masks compact) (int field))
        base (* (int index) 3)]
    (dotimes [component 3] (aset-double values (+ base component) (double (nth value component))))
    (aset-boolean valid (int index) true)))

(defn- prepare-previous-compact [patch options]
  (if-let [compact (:previous-compact options)]
    (let [n (:count compact), ids (:target-order compact)]
      (when-not (and (map? compact) (integer? n) (not (neg? n))
                     (vector? ids) (= n (count ids)) (map? (:fields compact)))
        (fail! "Invalid previous compact frame" {}))
      (doseq [attribute [:pan :tilt]
              :let [{:keys [values valid type components]} (get-in compact [:fields attribute])]]
        (when-not (and (= type :number) (= components 1)
                       (= (class values) (class (double-array 0)))
                       (= (class valid) (class (boolean-array 0)))
                       (= n (alength ^doubles values)) (= n (alength ^booleans valid)))
          (fail! "Invalid previous compact movement field" {:attribute attribute})))
      (cond-> options
        (not= ids (:target-order patch)) (assoc ::previous-indices (zipmap ids (range)))))
    options))

(defn- previous-for-target [options fixture]
  (let [id (:id fixture), history (get (:previous-values options) id {})
        ;; Rich output omits unauthored top-level axes, but still packs their
        ;; channel defaults. A new aim must choose its wrap from those physical
        ;; values, just as compact history does after a zero-opacity frame.
        previous (reduce (fn [values axis]
                           (if (or (contains? values axis) (not (contains? (:channels history) axis))) values
                               (assoc values axis (get-in history [:channels axis])))) history [:pan :tilt])]
    (if-let [compact (:previous-compact options)]
      (let [index (if-let [indices (::previous-indices options)] (get indices id) (::index fixture))]
        (if (nil? index) previous
            (reduce (fn [result attribute]
                      (let [{:keys [values valid]} (get-in compact [:fields attribute])]
                        (if (or (contains? result attribute) (not (aget ^booleans valid (int index)))) result
                            (assoc result attribute (aget ^doubles values (int index)))))) previous [:pan :tilt])))
      previous)))

(defn previous-pans
  "Read the last accepted normalized pan by stable fixture ID, in the requested
  order. Accepts the same :previous-values and :previous-compact as resolve-frame.
  A nil entry directs a solver to use the fixture's neutral calibration."
  [patch target-ids options]
  (when-not (map? (:previous-values options {}))
    (fail! "Previous values must be a map keyed by fixture ID" {}))
  (let [history (prepare-previous-compact patch options)]
    (mapv (fn [id]
            (let [fixture (or (get (:by-id patch) id) (fail! "Unknown movement target" {:fixture-id id}))
                  pan (:pan (previous-for-target history fixture))]
              (when (and (some? pan) (not (unit? pan)))
                (fail! "Previous pan must be a normalized finite value" {:fixture-id id :pan pan}))
              pan))
          target-ids)))

(defn- write-emitter-tints!
  "Add named emitters to RGBW before gamut limiting and the common dimmer.
  The same compiled spectral weights serve general and dense frames."
  [tints assigned ^doubles values base ^doubles out offset red green blue intensity]
  (loop [i 0, r (double red), g (double green), b (double blue)]
    (if (= i (count tints))
      (do
        (aset-double out (int offset) (* (double intensity) (min 1.0 r)))
        (aset-double out (inc (int offset)) (* (double intensity) (min 1.0 g)))
        (aset-double out (+ 2 (int offset)) (* (double intensity) (min 1.0 b)))
        out)
      (let [^EmitterTint tint (nth tints i)
            level (if values (aget values (+ (int base) (.-slot tint)))
                      (double (get assigned (.-attribute tint) 0.0)))]
        (recur (inc i) (+ r (* level (.-red tint))) (+ g (* level (.-green tint))) (+ b (* level (.-blue tint))))))))

(defn- color-drive [assigned overrides trims attribute generated]
  (let [level (get assigned attribute generated)]
    (if (and trims (not (contains? overrides attribute)))
      (photometry/corrected-level trims attribute level) level)))

(defn- with-dark-heads
  "Resolve :blackout-ids, heads blacked out individually, into a mask by patch
  index. Packing treats a masked head as the global blackout treats every head:
  after composition and HDR, its dimmer and every emitter drive are zero, so
  no later contribution or spilled light can relight it, and an overdriven
  masked head casts no spill or whitening onto its neighbours. Like the global
  blackout, the mask zeros the dimmer and the emitter channels
  `photometry/emitter-spectrum` names; any other channel, such as an
  unlisted :indigo or a combined shutter-intensity control, passes raw. IDs
  the patch does not contain are ignored, so a rig edit cannot fault a frame."
  [patch options]
  (let [ids (:blackout-ids options)]
    (cond
      (nil? ids) (dissoc options ::dark)
      (not (or (set? ids) (sequential? ids))) (fail! "Blackout IDs must be a set or sequence of target IDs" {:blackout-ids ids})
      (empty? ids) (dissoc options ::dark)
      :else (let [mask (boolean-array (count (:fixtures patch))) by-id (:by-id patch)]
              (doseq [id ids]
                (when-let [fixture (get by-id id)] (aset mask (int (::index fixture)) true)))
              (assoc options ::dark mask)))))

(defn- dark? [options index]
  (if-let [^booleans mask (::dark options)] (aget mask (int index)) false))

(defn- pack-target! [fixture assigned {:keys [master blackout? include-values?] :as options} universes indexed compact]
  (let [id (:id fixture)
        blackout? (or blackout? (dark? options (::index fixture)))
        source (when-let [^objects sources (::geometry-sources options)]
                 (get (aget sources (int (::index fixture))) (if (:aim assigned) :aim :direction)))
        previous (previous-for-target options fixture)
        assigned (if-let [solved (get (::solved-movement options) id)]
                   (apply-solved-geometry fixture assigned previous solved source)
                   (resolve-geometry fixture assigned previous source))
        color (:color assigned [0.0 0.0 0.0])
        has-emitters? (::emitter? fixture)
        dimmer (:dimmer assigned (if has-emitters? 1.0 0.0))
        intensity (if blackout? 0.0 (* master dimmer))
        extracted (if (= :extract-min (:rgbw-policy fixture)) (apply min color) 0.0)
        trims (:color-correction fixture)
        overrides (when trims (or (get (::explicit-emitter-overrides options) (::index fixture)) assigned))
        red (color-drive assigned overrides trims :red (- (nth color 0) extracted))
        green (color-drive assigned overrides trims :green (- (nth color 1) extracted))
        blue (color-drive assigned overrides trims :blue (- (nth color 2) extracted))
        white (color-drive assigned overrides trims :white extracted)
        ;; Devices with a real dimmer apply intensity there; RGB-only devices
        ;; require scaling emitter channels. Blackout zeros both paths.
        scale (if (and (not blackout?) (::dimmer? fixture)) 1.0 intensity)
        channel-values (reduce-kv
                        (fn [values attribute channel]
                          (let [fog-idle? (and (::fog-off channel)
                                               (or blackout? (zero? master) (not (contains? assigned :fog))))
                                value (case attribute
                                        :fog (if fog-idle? (::fog-idle-level channel) (get assigned :fog 0.0))
                                        :dimmer intensity
                                        :red (* scale red) :green (* scale green)
                                        :blue (* scale blue) :white (* scale white)
                                        (let [raw (get assigned attribute 0.0)]
                                          (if (contains? extra-emitters attribute) (* scale raw) raw)))]
                            (if fog-idle?
                              (write-off-bytes! universes (::fog-off channel))
                              (if-let [scatter (::scatter channel)] (pack-scatter! indexed scatter (double value))
                                      (pack-value! universes channel value)))
                            (when (and compact (some? (::compact-index channel)))
                              (compact-scalar! compact (::compact-index channel) (::index fixture) value))
                            (if include-values? (assoc! values attribute value) values)))
                        (when include-values? (transient {})) (:compiled-channels fixture))]
    (when (or include-values? compact)
      (let [emitted-color (cond
                            (and (not has-emitters?) (::dimmer? fixture))
                            (mapv #(* intensity %) (:emission-color fixture [1.0 1.0 1.0]))
                            (seq (::tints fixture))
                            (vec (write-emitter-tints! (::tints fixture) assigned nil 0 (double-array 3) 0
                                                       (+ red white) (+ green white) (+ blue white) intensity))
                            :else [(* intensity (min 1.0 (+ red white)))
                             (* intensity (min 1.0 (+ green white)))
                             (* intensity (min 1.0 (+ blue white)))])
            emitters (when include-values?
                       (reduce-kv (fn [levels attr level]
                                    (if (contains? extra-emitters attr) (assoc levels attr level) levels))
                                  {:red red :green green :blue blue :white white} assigned))]
        (when compact
          (compact-vector! compact 5 (::index fixture) emitted-color)
          (compact-scalar! compact 6 (::index fixture) intensity)
          (when (:aim assigned) (compact-vector! compact 7 (::index fixture) (:aim assigned)))
          (when (:direction assigned) (compact-vector! compact 8 (::index fixture) (:direction assigned))))
        (when include-values?
         (into assigned {:id id :position (:position fixture) :color color :dimmer dimmer
                        :intensity intensity :emitted-color emitted-color
                        :emitter-values emitters :channels (persistent! channel-values)}))))))

(defn- put-byte! [universes [universe index] value]
  (let [^bytes buffer (get universes universe)]
    (aset-byte buffer (int index) (unchecked-byte (int value)))))

(defn- encoded-channel-code ^long [{:keys [fine inverted-from] :as channel} ^double value]
  (let [value (if (and (some? inverted-from) (>= value (double inverted-from)))
                (- 255.0 (- value (double inverted-from))) value)]
    (if fine (dmx/fine-word value (::coarse-range? channel)) (Math/round value))))

(defn stable-channel-code?
  "Whether a compiled channel keeps one physical code within the supplied
  normalized margin. Treat an inversion pivot as a reference-solver boundary."
  [{:keys [inverted-from] :as channel} level margin]
  (let [low (* 255.0 (max 0.0 (- (double level) (double margin))))
        high (* 255.0 (min 1.0 (+ (double level) (double margin))))]
    (and (not (and (some? inverted-from) (<= low (double inverted-from) high)))
         (= (encoded-channel-code channel low) (encoded-channel-code channel high)))))

(defn pack-value!
  "Write normalized [0,1] channel level to exclusively owned byte arrays.
  This low-level function mutates supplied buffers; resolve-frame creates and
  owns them. Continuous coarse/fine pairs span codes 0 through 65535. Profiled
  function ranges retain their physical coarse-byte boundaries."
  [universes {:keys [coarse fine] :as channel} level]
  (when-not (unit? level) (fail! "Channel level must be finite and within [0,1]" {:value level}))
  (let [code (encoded-channel-code channel (* 255.0 (double level)))]
    (if fine
      (do (put-byte! universes coarse (unsigned-bit-shift-right code 8))
          (put-byte! universes fine (bit-and code 255)))
      (put-byte! universes coarse code))))

(defn- write-packed-assignment!
  [^doubles values ^booleans present index value blend opacity target-id attribute extended?]
  (when (pos? opacity)
   (let [index (int index)
        before (aget values index)
        blended (case blend :replace value :add (+ before value) :max (max before value))
        next-value (double (if (== 1 opacity) blended (+ before (* opacity (- blended before)))))]
    (when-not (if extended? (and (Double/isFinite next-value) (not (neg? next-value))) (unit? next-value))
      (fail! "Blended assignment exceeds its finite attribute range" {:target-id target-id :attribute attribute :value next-value}))
    (aset-double values index next-value)
    (aset-boolean present index true))))

(defn- apply-hdr! [patch options ^doubles values ^booleans present ^objects general]
  (when-let [settings (cond-> (:hdr options)
                        (::hdr-falloff options) (assoc ::hdr/falloff-weight (::hdr-falloff options))
                        ;; A blacked-out head is dark, so it casts no spill or whitening.
                        (::dark options) (assoc ::hdr/dark? (let [^booleans mask (::dark options)]
                                                              (fn [i] (aget mask (int i))))))]
    (let [slots (::attribute-slots patch)
          stride (long (::stride patch))
          rich? (fn [i] (or (nil? values) (and general (some? (aget general (int i))))))
          read-at! (fn [i attr fallback]
                     (if (rich? i) (get (aget general (int i)) attr fallback)
                       (let [base (* (long i) stride)]
                         (if (= attr :color)
                           (if (aget present base) [(aget values base) (aget values (inc base)) (aget values (+ base 2))] fallback)
                           (if-let [slot (slots attr)]
                             (let [at (+ base (long slot))] (if (aget present at) (aget values at) fallback))
                             fallback)))))
          high-at? (fn [head]
                     (let [i (int (:index head))]
                       (if (rich? i)
                         (some (fn [[a v]] (and (hdr/light-attributes a)
                                                (if (= :color a) (some #(> (double %) 1.0) v) (> (double v) 1.0))))
                               (aget general i))
                         (let [base (* i stride) ^ints scan (:scan-slots head)]
                           (loop [j 0]
                             (when (< j (alength scan))
                               (if (> (aget values (+ base (aget scan j))) 1.0) true (recur (inc j)))))))))
          write-at! (fn [i updates]
                      (if (rich? i) (aset general (int i) (merge (aget general (int i)) updates))
                        (let [base (* (long i) stride)]
                          (doseq [[attr v] updates]
                            (if (= attr :color)
                              (dotimes [c 3]
                                (aset values (+ base c) (double (nth v c)))
                                (aset present (+ base c) true))
                              (let [at (+ base (long (slots attr)))]
                                (aset values at (double v)) (aset present at true)))))))]
      (hdr/process! @(::hdr-layout patch) settings read-at! write-at! high-at? (count (:fixtures patch))
                    (when values (packed-hdr/->Storage values present stride general))
                    (and (:observe-hdr? options) (not (:blackout? options)) (pos? (:master options)))))))

;; A large rig can pack its fixtures in ranges on the caller's bounded
;; workers: pass :pack-mapper, an executor/mapper style [f jobs] function, and
;; :pack-workers, its worker count. The render kernel starts no threads. Every
;; fixture owns its DMX slots and compact rows, so the bytes match a serial
;; pack. A failure rethrows the first failing range's error, the serial pack's
;; error; the mapper owns deadlines, cancellation and interruption.
(def ^:private ^:const parallel-pack-min 4096)

(def ^:private ^:const parallel-pack-chunk 1024)

(defn- run-ranges! [^long n f {:keys [pack-mapper pack-workers]}]
  (let [chunks (if pack-mapper (min (long (or pack-workers 1)) (quot n parallel-pack-chunk)) 1)]
    (if (or (< n parallel-pack-min) (< chunks 2))
      (f 0 n)
      (let [bound (fn [^long i] (quot (* i n) chunks))
            results (pack-mapper (fn [^long i] [i (try (f (bound i) (bound (inc i))) nil
                                                      (catch Throwable error error))])
                                 (vec (range chunks)))]
        (when-let [error (some second (sort-by first results))] (throw error))))))

(defn- pack-dense-state
  [patch ^doubles values ^booleans present {:keys [master blackout? compact-values?] :as options}]
  (let [stride (int (::stride patch)), master (double master)
        ^objects fixtures (::dense-fixtures patch), fixture-count (alength fixtures)
        ^booleans dark-mask (::dark options)
        ^objects general (::general-assigned options)
        explicit-overrides (::explicit-emitter-overrides options)
        {:keys [universes indexed]} (create-buffers patch)
        compact (when compact-values? (create-compact patch))
        ^objects compact-arrays (:arrays compact), ^objects compact-masks (:masks compact)
        ^doubles colors (when compact (aget compact-arrays 5))
        ^doubles intensities (when compact (aget compact-arrays 6))]
    (when compact
      (java.util.Arrays/fill ^booleans (aget compact-masks 5) true)
      (java.util.Arrays/fill ^booleans (aget compact-masks 6) true))
    (run-ranges! fixture-count
      (fn [^long start ^long end]
        (loop [index start]
          (when (< index end)
            (if-let [assigned (when general (aget general index))]
              (pack-target! (nth (:fixtures patch) index) assigned options universes indexed compact)
              (let [^DenseFixture fixture (aget fixtures index)
                    blackout? (or blackout? (and dark-mask (aget dark-mask index)))
                    base (* stride index)
                    dimmer (if (aget present (+ base 3)) (aget values (+ base 3)) (if (.-emitter fixture) 1.0 0.0))
                    intensity (if blackout? 0.0 (* master dimmer))
                    extracted (if (.-extractMin fixture)
                                (min (aget values base) (min (aget values (inc base)) (aget values (+ base 2)))) 0.0)
                    red? (aget present (+ base 4)), green? (aget present (+ base 5))
                    blue? (aget present (+ base 6)), white? (aget present (+ base 7))
                    red (if red? (aget values (+ base 4)) (- (aget values base) extracted))
                    green (if green? (aget values (+ base 5)) (- (aget values (inc base)) extracted))
                    blue (if blue? (aget values (+ base 6)) (- (aget values (+ base 2)) extracted))
                    white (if white? (aget values (+ base 7)) extracted)
                    ^ColorCorrection correction (.-correction fixture)
                    overrides (when (and correction explicit-overrides) (get explicit-overrides index))
                    red (if (and correction (not (if overrides (contains? overrides :red) red?)))
                          (* red (.-red correction)) red)
                    green (if (and correction (not (if overrides (contains? overrides :green) green?)))
                            (* green (.-green correction)) green)
                    blue (if (and correction (not (if overrides (contains? overrides :blue) blue?)))
                           (* blue (.-blue correction)) blue)
                    white (if (and correction (not (if overrides (contains? overrides :white) white?)))
                            (* white (.-white correction)) white)
                    scale (if (and (not blackout?) (.-dimmer fixture)) 1.0 intensity)
                    ^objects channels (.-channels fixture)]
                (dotimes [channel-index (alength channels)]
                  (let [^DenseChannel channel (aget channels channel-index)
                        kind (.-kind channel)
                        fog-idle? (and (== 7 kind) (or blackout? (zero? master)
                                                        (not (aget present (+ base (.-slot channel))))))
                        level (case kind
                                0 intensity 1 (* scale red) 2 (* scale green)
                                3 (* scale blue) 4 (* scale white)
                                5 (* scale (aget values (+ base (.-slot channel))))
                                (aget values (+ base (.-slot channel))))
                        scatter (.-scatter channel), compact-index (.-compactIndex channel)]
                    (if fog-idle?
                      (write-off-bytes! universes (::fog-off (.-fallback channel)))
                      (if scatter (pack-scatter! indexed scatter level)
                          (pack-value! universes (.-fallback channel) level)))
                    (when (and compact (>= compact-index 0))
                      (aset ^doubles (aget compact-arrays (int compact-index)) index level)
                      (aset ^booleans (aget compact-masks (int compact-index)) index true))))
                (when compact
                  (aset intensities index intensity)
                  (let [color-base (* index 3)]
                    (cond
                      (and (not (.-emitter fixture)) (.-dimmer fixture))
                      (let [emission (.-emission fixture)]
                        (dotimes [component 3]
                          (aset colors (+ color-base component) (* intensity (double (nth emission component))))))
                      (seq (.-tints fixture))
                      (write-emitter-tints! (.-tints fixture) nil values base colors color-base
                                            (+ red white) (+ green white) (+ blue white) intensity)
                      :else
                      (do (aset colors color-base (* intensity (min 1.0 (+ red white))))
                          (aset colors (inc color-base) (* intensity (min 1.0 (+ green white))))
                          (aset colors (+ color-base 2) (* intensity (min 1.0 (+ blue white))))))))))
            (recur (unchecked-inc index)))))
      options)
    (cond-> {:values nil :universes universes :target-order (:target-order patch)}
      compact (assoc :compact (:view compact)))))

(defn- resolve-packed-only
  "Fast transport path for scalar/color frames. Scratch storage is owned by
  this call; geometric/exact-number frames keep the general numeric path."
  [patch assignments options]
  (let [stride (int (::stride patch))
        slots (::attribute-slots patch)
        count (* stride (count (:fixtures patch)))
        values (double-array count)
        present (boolean-array count)
        by-id (:by-id patch)]
    (doseq [{:keys [target-id attribute value blend opacity] :or {blend :replace opacity 1} :as assignment} assignments]
      (let [fixture (get by-id target-id)]
        (validate-assignment! fixture target-id attribute value blend assignment (::hdr? patch))
        (let [base (* stride (int (::index fixture)))]
          (if (= :color attribute)
            (dotimes [component 3]
              (write-packed-assignment! values present (+ base component) (nth value component)
                                        blend opacity target-id attribute (and (::hdr? patch) (::emission-channels fixture) (hdr/light-attributes attribute))))
            (write-packed-assignment! values present (+ base (int (get slots attribute))) value
                                      blend opacity target-id attribute (and (::hdr? patch) (::emission-channels fixture) (hdr/light-attributes attribute)))))))
    (pack-dense-state patch values present options)))

(defn- packed-assignment? [patch {:keys [target-id attribute value opacity] :or {opacity 1}}]
  (and (not (geometric-attributes attribute))
       (packed-number? opacity)
       (or (not= :fog attribute) (== 1 opacity)
           (not (profiled-fog-channel (get (:by-id patch) target-id))))
       (if (vector? value) (every? packed-number? value) (packed-number? value))))

(defn- packed-plan? [patch]
  ;; A highly heterogeneous rig should not allocate target-count × every unique
  ;; channel attribute. Fall back to sparse maps before scratch grows unbounded.
  (and (<= (::stride patch) 64)
       (<= (* (long (::stride patch)) (count (:fixtures patch))) 4000000)))

(defn- pack-general-state [patch ^objects assigned options]
  (let [options (prepare-previous-compact patch options)
        {:keys [universes indexed]} (create-buffers patch)
        compact (when (:compact-values? options) (create-compact patch))
        values (reduce (fn [values fixture]
                         (let [resolved (pack-target! fixture (or (aget assigned (int (::index fixture))) {})
                                                      options universes indexed compact)]
                           (if (:include-values? options) (assoc! values (:id fixture) resolved) values)))
                       (when (:include-values? options) (transient {})) (:fixtures patch))]
    (cond-> {:values (when values (persistent! values)) :universes universes :target-order (:target-order patch)}
      compact (assoc :compact (:view compact)))))

(declare resolve-contributions)

(defn resolve-frame
  "Resolve an ordered assignment vector to per-target values and fresh DMX bytes.

  First argument is a fixture vector or immutable compile-patch result. Options:
  :master [0,1] (default 1), :blackout? (default false), :blackout-ids (heads
  blacked out individually after composition and HDR), :previous-values for aim
  continuity, or :previous-compact to read pan/tilt history directly from typed
  fields. History remaps by stable ID when target order changes, without full UI
  projection. Returned :target-order preserves fixture order. :values includes
  logical attributes, final :channels, and :emitted-color for preview. No buffer
  aliases an earlier call. :include-values? false omits rich preview maps,
  returning :values nil, while producing identical bytes. :compact-values? true
  adds owned typed fields with validity masks for emitted color, intensity,
  pan/tilt, focus/zoom/strobe, aim and direction. Computation runs once; callers
  may request compact projection only on frames they intend to publish.
  :pack-mapper (an executor/mapper) with :pack-workers packs rigs of 4,096+
  fixtures in that many ranges on the caller's workers, to the same bytes.
  Invalid calls return no frame.

  RGBW extraction is explicit. Basic yaw/elevation calibration does not model all
  moving-head kinematics, function channels, dimmer curves or photometry."
  ([fixtures assignments] (resolve-frame fixtures assignments {}))
  ([fixtures assignments options]
   (let [patch (if (and (map? fixtures) (= ::patch (:type fixtures))) fixtures (compile-patch fixtures))
         options (merge {:master 1.0 :blackout? false :previous-values {} :include-values? true :compact-values? false} options)]
     (when-not (and (unit? (:master options)) (instance? Boolean (:blackout? options))
                    (instance? Boolean (:include-values? options)) (instance? Boolean (:compact-values? options))
                    (map? (:previous-values options))
                    (or (nil? (:pack-mapper options))
                        (and (fn? (:pack-mapper options)) (pos-int? (:pack-workers options)))))
       (fail! "Invalid render options" {:options options}))
     (when-not (vector? assignments) (fail! "Assignments must be a vector" {}))
     (let [options (with-dark-heads patch options)]
       (cond
         (or (:hdr options) (:observe-hdr? options) (seq (:edge-tracking options)))
         (resolve-contributions patch [{:kind :assignments :assignments assignments}] options)

         (and (not (:include-values? options)) (packed-plan? patch) (packed-number? (:master options))
              (every? (partial packed-assignment? patch) assignments))
         (resolve-packed-only patch assignments options)

         :else (pack-general-state patch (reduce-assignments patch assignments) options))))))

(defn- compact-view! [compact]
  (when-not (and (map? compact) (integer? (:count compact)) (not (neg? (:count compact)))
                 (vector? (:target-order compact)) (map? (:fields compact)))
    (fail! "Expected a compact frame projection" {}))
  compact)

(defn- compact-value [^doubles values n index]
  (if (= n 1)
    (aget values (int index))
    (let [offset (int (* index n))]
      (if (= n 3)
        [(aget values offset) (aget values (inc offset)) (aget values (+ offset 2))]
        (mapv #(aget values (+ offset %)) (range n))))))

(defn- compact-row [order fields index]
  (reduce-kv (fn [row attribute {:keys [components values valid]}]
               (if (aget ^booleans valid (int index))
                 (assoc row attribute (compact-value values components index))
                 row))
             {:id (nth order index)} fields))

(defn project-compact
  "Project selected stable target indices from a completed compact frame.
  Returns ordinary maps for UI consumers without evaluating effects or packing
  output again. Omitted fields have a false validity mask. Pass a small visible
  selection or call at a lower UI rate; omit indices to project every target."
  ([compact] (project-compact compact (range (:count compact))))
  ([compact indices]
   (compact-view! compact)
   (mapv (fn [index]
           (when-not (and (integer? index) (<= 0 index) (< index (:count compact)))
             (fail! "Compact projection target index is out of range" {:index index}))
           (compact-row (:target-order compact) (:fields compact) index))
         indices)))

(defn compact-index
  "Prepare a target-ID index once for frames with this target order."
  [order]
  {:order order :indices (zipmap order (range))})

(defn compact-reader
  "Create an ID -> row reader for attributes in one completed frame. A published
  row is shared by subsequent lookups, including concurrent requests. Missing
  targets return nil. Discard the reader when the frame is no longer needed."
  [{:keys [order indices]} compact attributes]
  (compact-view! compact)
  (when-not (or (identical? order (:target-order compact)) (= order (:target-order compact)))
    (fail! "Rebuild the compact index when the fixture order changes" {}))
  (let [rows (java.util.concurrent.atomic.AtomicReferenceArray. (int (:count compact)))
        fields (select-keys (:fields compact) attributes)]
    (fn [id]
      (when-some [index (get indices id)]
        (or (.get rows (int index))
            (let [row (compact-row order fields index)]
              (if (.compareAndSet rows (int index) nil row) row (.get rows (int index)))))))))

(def ^:private doubles-class (class (double-array 0)))

(defn- ordered-prefix-length [ids target-order]
  (let [limit (min (count ids) (count target-order))]
    (loop [row 0]
      (if (and (< row limit) (= (nth ids row) (nth target-order row)))
        (recur (inc row))
        row))))

(defn- fixture-index [by-id id]
  (if-let [fixture (get by-id id)]
    (::index fixture)
    (fail! "Unknown batch target" {:target-id id})))

(defn- batch-target-indices
  "A nil index means each batch row already addresses its patch row. This
  includes ordered prefixes (e.g. all strip pixels before the moving heads)."
  [{:keys [target-order by-id]} ids]
  (when-not (identical? ids target-order)
    (let [n (count ids)
          prefix (long (ordered-prefix-length ids target-order))]
      (when (< prefix n)
        (let [indices (int-array n)]
          (dotimes [row n]
            (aset indices row (int (if (< row prefix) row (fixture-index by-id (nth ids row))))))
          indices)))))

;; Immutable once published. `indices` is shared by every frame and worker that
;; hits this plan, so readers must never write to it. `supported` holds the
;; attributes every target implements; nil means no targets (nothing to check).
;; The key vector is held weakly so a retired effect's targets can be collected.
(deftype ^:private TargetPlan [^java.lang.ref.WeakReference key by-id target-order indices supported])

(def ^:private ^:const target-plan-probes 8)

(def ^:private ^:const target-plan-sweep
  "Slots a miss clears of stale plans, continuing where the last miss stopped."
  32)

(defn- common-support
  "Attributes every target supports. Runs of fixtures share one interned
  support set, so only a set instance not seen on the previous row is
  intersected; the scan itself allocates nothing."
  [by-id ids]
  (let [n (count ids)]
    (when (pos? n)
      (loop [row 0, common nil, previous nil]
        (if (= row n)
          common
          (let [supported (::supported (get by-id (.nth ^clojure.lang.Indexed ids (unchecked-int row))))]
            (cond
              (identical? supported previous) (recur (inc row) common previous)
              (nil? common) (recur (inc row) supported supported)
              (every? supported common) (recur (inc row) common supported)
              :else (recur (inc row) (into #{} (filter supported) common) supported))))))))

(defn- compute-target-plan [patch ids]
  ;; batch-target-indices faults on the first unknown ID before support is read.
  (let [indices (batch-target-indices patch ids)]
    (TargetPlan. (java.lang.ref.WeakReference. ids) (:by-id patch) (:target-order patch)
                 indices (common-support (:by-id patch) ids))))

(def ^:private ^:const aliasable-rows
  "The most rows `vec`/`createOwning` keep in the caller's array (one 32-slot
  tail). A longer PersistentVector copies its source, so it cannot change."
  32)

(defn- rows-match?
  "Whether every row still names the patch row the plan maps it to. `vec` of a
  small Object[] aliases that array, so a vector's identity does not prove its
  contents; equality with the mapped target-order ID does, because :by-id is
  an ordinary hash map over the same IDs. A vector longer than one tail owns
  its arrays (`vec` copies them), so the plan built from it still holds.
  Target vectors must not be built by adopting a caller's array directly."
  [^TargetPlan plan ^clojure.lang.PersistentVector ids]
  (or (> (.count ids) (long aliasable-rows))
      (let [^ints indices (.-indices plan)
            ^clojure.lang.PersistentVector order (.-target-order plan)
            n (.count ids)
            rows (.iterator ids)
            ;; A prefix plan walks the patch order alongside the rows.
            prefix (when-not indices (.iterator order))]
        (loop [row 0]
          (or (= row n)
              (let [id (.next rows)
                    expected (if prefix (.next ^java.util.Iterator prefix) (.nth order (aget indices row)))]
                (and (or (identical? id expected) (= id expected))
                     (recur (inc row)))))))))

(defn- plan-key [^TargetPlan plan] (.get ^java.lang.ref.WeakReference (.-key plan)))

(defn- probe-slot
  "The first slot in the probe window that is free, stale or already holds
  this key, or nil when every slot holds another live plan."
  [^AtomicReferenceArray table hash ids current?]
  (let [mask (dec (.length table))]
    (loop [probe 0]
      (when (< probe target-plan-probes)
        (let [slot (bit-and (+ hash probe) mask)
              entry (.get table slot)]
          (if (or (nil? entry) (not (current? entry)) (identical? ids (plan-key entry)))
            slot
            (recur (inc probe))))))))

(defn- plan-hash
  "The probe origin of a key vector. Salt 0 is the identity hash; another salt
  scrambles it, so a rebuilt table separates keys whose hashes cluster."
  [salt ids]
  (let [h (System/identityHashCode ids)]
    (if (zero? (long salt))
      h
      (let [h (unchecked-multiply (bit-xor (long h) (long salt)) -7046029254386353131)]
        (bit-and (bit-xor h (unsigned-bit-shift-right h 32)) 0x7fffffff)))))

(def ^:private ^:const target-plan-reseeds
  "Salts tried at the size limit before a plan is left uncached."
  8)

(defn- rebuilt-table
  "A table of `size` slots under `salt` holding every live plan of `table`
  and `plan` for `ids`, or nil when one of them finds no slot in its window."
  [^PlanTable table size salt current? plan ids]
  (let [^AtomicReferenceArray old (.-slots table)
        bigger (AtomicReferenceArray. (int size))
        place! (fn [entry key]
                 (when-let [free (probe-slot bigger (plan-hash salt key) key current?)]
                   (.set bigger (int free) entry)
                   true))]
    (loop [slot 0]
      (if (= slot (.length old))
        (when (place! plan ids) (PlanTable. salt bigger))
        (let [entry (.get old slot)]
          (cond
            (not (current? entry)) (recur (inc slot))
            (place! entry (plan-key entry)) (recur (inc slot))
            :else nil))))))

(defn- next-table
  "A table holding the live plans and the new one: twice the size under its
  salt below the limit, else the same or limit size under each next salt."
  [^PlanTable table current? plan ids]
  (let [length (.length ^AtomicReferenceArray (.-slots table))
        salt (.-salt table)
        size (min target-plan-max-slots (* 2 length))]
    (or (when (< length target-plan-max-slots)
          (rebuilt-table table size salt current? plan ids))
        (some #(rebuilt-table table size (unchecked-add salt (unchecked-multiply (long %) -7046029254386353131))
                              current? plan ids)
              (range 1 (inc target-plan-reseeds))))))

(defn- remember-plan!
  "Publish a plan without evicting another live one. A full probe window
  doubles the table up to its limit, and at the limit rebuilds it under a new
  hash salt, so clustered identity hashes cannot keep a live plan out. When
  no salt fits, the plan is left uncached and no rebuild is tried again until
  a full sweep has passed. A plan published into a table that another worker
  is replacing at that moment can be lost; it is recomputed on its next miss."
  [^TargetPlans plans plan ids current?]
  (let [^java.util.concurrent.atomic.AtomicReference holder (.-table plans)
        ^java.util.concurrent.atomic.AtomicReference saturated (.-saturated plans)
        sweep (.get ^java.util.concurrent.atomic.AtomicInteger (.-sweep plans))]
    (loop [attempts 0]
      (let [^PlanTable table (.get holder)
            ^AtomicReferenceArray slots (.-slots table)]
        (if-let [slot (probe-slot slots (plan-hash (.-salt table) ids) ids current?)]
          (let [entry (.get slots (int slot))]
            ;; A lost race for a free slot re-probes instead of overwriting.
            (when-not (.compareAndSet slots (int slot) entry plan)
              (when (< attempts 16) (recur (inc attempts)))))
          (let [[failed at] (.get saturated)]
            (when (and (< attempts 16)
                       (not (and (identical? failed table) (< (Math/abs (- sweep (long at))) (.length slots)))))
              (if-let [replacement (next-table table current? plan ids)]
                (when-not (.compareAndSet holder table replacement)
                  (recur (inc attempts)))
                (.set saturated [table sweep])))))))))

(defn- target-plan
  "Target indices and common support for a batch's target IDs. Only a
  persistent vector is memoized. A hit needs the same vector instance, the same
  fixture map and order, and rows that still match the plan, so a recompiled,
  reassembled or aliased input recomputes. A miss also clears the next
  `target-plan-sweep` slots of entries whose vectors were collected or whose
  patch fields changed, so the whole table is swept once per
  length/`target-plan-sweep` misses. A frame that launches many instances
  misses once for each, and sweeping the whole table (up to 2,048 slots) on
  every one of those misses cost more than computing their plans
  (tolgraven/tolglow#810). Stale entries never block a probe; they only wait
  for the sweep to release their memory."
  ^TargetPlan [patch ids]
  (let [^TargetPlans plans (::target-plans patch)]
    (if-not (and plans (instance? clojure.lang.PersistentVector ids))
      (compute-target-plan patch ids)
      (let [^PlanTable salted (.get ^java.util.concurrent.atomic.AtomicReference (.-table plans))
            ^AtomicReferenceArray table (.-slots salted)
            by-id (:by-id patch), order (:target-order patch)
            mask (dec (.length table)), hash (plan-hash (.-salt salted) ids)
            current? (fn [^TargetPlan plan]
                       (and plan (identical? by-id (.-by-id plan)) (identical? order (.-target-order plan))
                            (some? (plan-key plan))))]
        (or (loop [probe 0]
              (when (< probe target-plan-probes)
                (let [^TargetPlan plan (.get table (bit-and (+ hash probe) mask))]
                  (if (and plan (identical? ids (plan-key plan)) (current? plan) (rows-match? plan ids))
                    plan
                    (recur (inc probe))))))
            (let [plan (compute-target-plan patch ids)
                  start (.getAndAdd ^java.util.concurrent.atomic.AtomicInteger (.-sweep plans) target-plan-sweep)]
              (dotimes [i (min target-plan-sweep (.length table))]
                (let [slot (bit-and (+ start i) mask)
                      entry (.get table slot)]
                  (when (and entry (not (current? entry)))
                    (.compareAndSet table slot entry nil))))
              (remember-plan! plans plan ids current?)
              plan))))))

(defn- memoized-target-plans
  "The number of plans a compiled patch currently retains (for tests)."
  [patch]
  (let [^AtomicReferenceArray table (.-slots ^PlanTable (.get ^java.util.concurrent.atomic.AtomicReference
                                                              (.-table ^TargetPlans (::target-plans patch))))]
    (count (filter #(.get table %) (range (.length table))))))

(defn batch-field-type
  "The native field type required for one fixture assignment column."
  [attribute]
  (if (or (= :color attribute) (geometric-attributes attribute)) :vec3 :number))

(defn- validate-batches [patch batches & [layer?]]
  (when-not (vector? batches) (fail! "Batches must be an ordered vector" {}))
  (mapv
   (fn [{:keys [target-ids outputs blend count opacity] :or {blend :replace opacity 1} :as batch}]
     (when-not (and (map? batch) (vector? target-ids) (map? outputs) (seq outputs)
                    (#{:replace :max :add} blend) (unit? opacity) (or (nil? count) (= count (clojure.core/count target-ids))))
       (fail! "Invalid batch shape, count or blend" {}))
     (let [^TargetPlan plan (target-plan patch target-ids)
           target-indices (.-indices plan)
           supported (.-supported plan)
           columns (mapv
                    (fn [[attribute {:keys [type components values] :as field}]]
                      (let [expected-type (batch-field-type attribute)
                            vector? (= :vec3 expected-type)
                            expected-width (if vector? 3 1)
                            uniform? (fields/uniform-field? field)
                            rows (if uniform? 1 (clojure.core/count target-ids))]
                        (when-not (and (keyword? attribute) (= components expected-width) (= type expected-type)
                                       (instance? doubles-class values)
                                       (= (alength ^doubles values) (* expected-width rows)))
                          (fail! "Invalid typed batch output field" {:attribute attribute}))
                        (when (and (geometric-attributes attribute) (not= :replace blend))
                          (fail! "Geometry assignments require :replace blend" {:attribute attribute}))
                        (when-not (or (and layer? (= :beat-ratio attribute))
                                      (contains? (::common-attributes patch) attribute)
                                      (nil? supported) (contains? supported attribute))
                          ;; Report the first row that lacks it, as an uncached check would.
                          (doseq [id target-ids]
                            (when-not (contains? (::supported (get (:by-id patch) id)) attribute)
                              (fail! "Fixture does not implement batch attribute" {:target-id id :attribute attribute}))))
                        {:attribute attribute :components components :values values
                         :source-stride (if uniform? 0 components) :slot (if (= attribute :color) 0 (get (::attribute-slots patch) attribute))}))
                    (sort-by (comp str key) outputs))]
       {:target-ids target-ids :target-indices target-indices :columns columns :blend blend :opacity opacity})) batches))

(defn- validate-covered-prefix!
  [patch attribute high? ^doubles source width source-stride length ^booleans excluded]
  ;; These opaque inputs cannot contribute to the final column. A hidden
  ;; invalid value must still fault its source in the original row order.
  (let [width (long width) source-stride (long source-stride)]
    (dotimes [row (long length)]
      (when-not (and excluded (aget excluded row))
        (let [allow-hdr? (and high? (or (not= :dimmer attribute)
                                        (::emission-channels (nth (:fixtures patch) row))))]
          (dotimes [component width]
            (let [v (aget source (+ (* row source-stride) component))]
              (when-not (and (Double/isFinite v) (<= 0.0 v) (or allow-hdr? (<= v 1.0)))
                (fail! "Typed batch value must be finite and within [0,1]"
                       {:attribute attribute :row row :value v})))))))))

(defn- assign-uniform!
  [^doubles target-values ^booleans target-present ^booleans excluded stride
   {:keys [target-ids target-indices]} {:keys [slot values] :as column}]
  (let [stride (long stride) skip (long (::coverage/validate-prefix column 0))
        rows (count target-ids) ^doubles tuple values]
    (dotimes [component (alength tuple)]
      (let [value (aget tuple component) field-slot (+ (int slot) component)]
        (loop [row skip]
          (when (< row rows)
            (let [index (if target-indices (long (aget ^ints target-indices row)) row)]
              (when-not (and excluded (aget excluded index))
                (let [destination (+ (* index stride) field-slot)]
                  (aset target-values destination value)
                  (aset target-present destination true))))
            (recur (inc row))))))))

(defn- merge-packed-column!
  [patch ^doubles target-values ^booleans target-present ^booleans excluded stride
   {:keys [target-ids target-indices blend opacity ::layers/opacities]}
   {:keys [attribute components values slot source-stride] :as column}]
  (let [^doubles source values, row-count (count target-ids), components (int components)
        stride (long stride) opacity (double opacity) source-stride (long source-stride)
        skip (long (::coverage/validate-prefix column 0))
        high? (and (::hdr? patch) (hdr/light-attributes attribute))
        ;; Per-row HDR permission reads a fixture only for a dimmer column.
        dimmer? (= :dimmer attribute)
        fixtures (:fixtures patch)
        ;; Resolved once: a keyword `case` hashes its key on every value.
        blend-code (long (case blend :replace 0 :add 1 :max 2 3))]
    (when (pos? skip)
      (validate-covered-prefix! patch attribute high? source components source-stride skip excluded))
    (dotimes [offset (- row-count skip)]
      (let [row (+ skip offset)
            index (if target-indices (long (aget ^ints target-indices row)) row)
            base (* index stride)
            opacity (if opacities (aget ^doubles opacities row) opacity)
            permitted? (boolean (and high? (or (not dimmer?) (::emission-channels (nth fixtures index)))))]
        (when-not (or (and opacities (zero? opacity)) (and excluded (aget excluded (int index))))
          (dotimes [component components]
            (let [value (aget source (+ (* row source-stride) component))]
              (when-not (and (Double/isFinite value) (<= 0.0 value) (or permitted? (<= value 1.0)))
                (fail! "Typed batch value must be finite and within [0,1]" {:attribute attribute :row row :value value}))
              (let [destination (+ base (int slot) component)
                    before (aget target-values destination)
                    blended (case blend-code
                              0 value 1 (+ before value) 2 (max before value)
                              (throw (IllegalArgumentException. (str "No matching clause: " blend))))
                    level (if (== 1.0 opacity) blended (+ before (* opacity (- blended before))))]
                (when-not (and (Double/isFinite level) (<= 0.0 level) (or permitted? (<= level 1.0)))
                  (fail! "Blended assignment exceeds its finite attribute range"
                         {:target-id (nth target-ids row) :attribute attribute :value level}))
                (when (pos? opacity)
                  (aset target-values destination level)
                  (aset target-present destination true))))))))))

(defn- merge-packed-batches!
  ([patch target-values target-present batches]
   (merge-packed-batches! patch target-values target-present batches nil))
  ([patch target-values target-present batches excluded]
   (let [stride (::stride patch)]
     (doseq [{:keys [columns blend opacity ::layers/opacities] :as batch} batches
             {:keys [slot source-stride values] :as column} columns]
       ;; Normalized replacement is independent of the backdrop and of per-fixture HDR rules.
       ;; An exceptional tuple still takes the ordinary path to preserve the first fault.
       (if (and (some? slot) (zero? source-stride) (= :replace blend) (== 1.0 opacity)
                (nil? opacities) (every? unit? values))
         (assign-uniform! target-values target-present excluded stride batch column)
         (merge-packed-column! patch target-values target-present excluded stride batch column))))))

(defn- merge-packed-assignments!
  [patch ^doubles values ^booleans present assignments]
  (let [stride (int (::stride patch)), slots (::attribute-slots patch), by-id (:by-id patch)]
    (doseq [{:keys [target-id attribute value blend opacity] :or {blend :replace opacity 1} :as assignment} assignments]
      (let [fixture (get by-id target-id)]
        (validate-assignment! fixture target-id attribute value blend assignment (::hdr? patch))
        (let [base (* stride (int (::index fixture)))]
          (if (= :color attribute)
            (dotimes [component 3]
              (write-packed-assignment! values present (+ base component) (nth value component)
                                        blend opacity target-id attribute (and (::hdr? patch) (::emission-channels fixture) (hdr/light-attributes attribute))))
            (write-packed-assignment! values present (+ base (int (get slots attribute))) value
                                      blend opacity target-id attribute (and (::hdr? patch) (::emission-channels fixture) (hdr/light-attributes attribute)))))))))

(defn- column-value [{:keys [values components source-stride]} row]
  (let [start (* (long source-stride) (long row))
        ^doubles values values]
    (if (= 1 components)
      (aget values start)
      [(aget values start) (aget values (inc start)) (aget values (+ start 2))])))

(defn- expand-batch
  ([batch] (expand-batch batch nil))
  ([{:keys [target-ids columns blend opacity ::layers/opacities]} selected]
   (for [row (range (count target-ids))
         :let [id (nth target-ids row)]
         :when (and (or (nil? selected) (contains? selected id))
                    (or (nil? opacities) (pos? (aget ^doubles opacities row))))
         {:keys [attribute] :as column} columns]
     {:target-id id :attribute attribute :blend blend :opacity (if opacities (aget ^doubles opacities row) opacity)
      :value (column-value column row)})))

(defn- layer-rows [block targets]
  (case (:kind block)
    :batch (expand-batch (:compiled block) targets)
    :assignments (if targets (filter #(contains? targets (:target-id %)) (:assignments block))
                     (:assignments block))))

(defn- general-targets
  "Keep the ordered history of targets using geometry, exact numbers or
  profiled fog fades in general arithmetic. Other targets stay dense."
  [patch blocks]
  (reduce (fn [targets block]
            (case (:kind block)
              :assignments (into targets (keep #(when-not (packed-assignment? patch %) (:target-id %)))
                                 (:assignments block))
              :batch (let [{:keys [target-ids columns opacity] :as batch} (:compiled block)]
                       (cond
                         (or (not (packed-number? opacity))
                             (some #(geometric-attributes (:attribute %)) columns))
                         (into targets target-ids)

                         (and (seq (:fog-off-bytes patch))
                              (or (not (== 1 opacity)) (::layers/opacities batch))
                              (some #(= :fog (:attribute %)) columns))
                         (into targets (filter #(profiled-fog-channel (get (:by-id patch) %))) target-ids)

                         :else targets)))) #{} blocks))

(defn- merge-general-batch!
  [patch targets {:keys [target-ids target-indices columns blend opacity ::layers/opacities]}
   ^booleans general geometry-sources source]
  ;; Preserve row and column order, even when a batch visits a fixture twice.
  (let [fixtures (:fixtures patch), hdr? (::hdr? patch), column-count (count columns)]
    (dotimes [row (count target-ids)]
      (let [index (if target-indices (aget ^ints target-indices row) (int row))]
        (when (aget general index)
          (let [row-opacity (if opacities (aget ^doubles opacities row) opacity)]
            (when (or (nil? opacities) (pos? row-opacity))
              (let [fixture (nth fixtures index)
                    target-id (nth target-ids row)
                    ;; column-value already detached each tuple from its source array.
                    ;; A validated opaque replacement uses it as-is.
                    detached-replacement? (and (= :replace blend) (== 1 row-opacity))]
                (dotimes [column-index column-count]
                  (let [{:keys [attribute] :as column} (nth columns column-index)
                        value (column-value column row)]
                    (validate-assignment! fixture target-id attribute value blend row-opacity nil hdr?)
                    (merge-general-value! targets geometry-sources source fixture target-id attribute
                                          value blend row-opacity hdr? detached-replacement?)))))))))))

(defn- geometry-source-storage [patch blocks]
  (when (some #(some? (:source %)) blocks)
    (object-array (count (:fixtures patch)))))

(defn- tracking-ids [links]
  (into #{} (mapcat (juxt :leader :follower)) links))

(defn- tracking-beam [head resolved]
  ;; Missing direct axes pack as zero. Use the calibrated direction, which
  ;; also accounts for a leader's mechanical stops.
  (let [pose (fixture-pose head (merge {:pan 0.0 :tilt 0.0} resolved))]
    (optics/fixture-beam head (assoc resolved :pose pose))))

(defn- tracking-footprint [head ^objects assigned options surface]
  (let [index (int (::index head))
        attrs (aget assigned index)
        sources (::geometry-sources options)
        source (when sources (get (aget ^objects sources index) (if (:aim attrs) :aim :direction)))
        resolved (resolve-geometry head attrs (previous-for-target options head) source)]
    (optics/beam-footprint (tracking-beam head resolved) surface)))

(defn- tracking-anchors [patch ^objects assigned options shared followers]
  (into {}
        (for [[id group] shared]
          [id (into {}
                    (keep (fn [leader]
                            (when-let [head (get (:by-id patch) leader)]
                              (when-let [spot (tracking-footprint head assigned options (:surface (first group)))]
                                [leader spot]))))
                    (remove followers (distinct (map :leader group))))])))

(defn- follower-footprints [head calibrated placement occupied outgoing]
  (let [placement-id (:surface-id placement)
        footprints (if (contains? occupied placement-id) {placement-id placement} {})]
    (if (seq outgoing)
      (let [beam (tracking-beam head calibrated)]
        (reduce-kv (fn [spots id surface]
                     (if (= id placement-id) spots
                       (if-let [spot (optics/beam-footprint beam surface)]
                         (assoc spots id spot) spots)))
                   footprints outgoing))
      footprints)))

(defn- track-edge [patch ^objects assigned options occupied outgoing {:keys [leader follower surface along]}]
  (let [head (get (:by-id patch) leader)
        next-head (get (:by-id patch) follower)]
    (cond
      (nil? head) {:reason :missing-leader}
      (nil? next-head) {:reason :missing-follower}
      (not (contains? (::supported next-head) :aim)) {:reason :fixed-follower}
      :else
      (let [spot (tracking-footprint head assigned options surface)
            next-attrs (aget assigned (int (::index next-head)))
            follower-beam (optics/fixture-beam next-head next-attrs)]
        (if-let [solution (when spot (optics/edge-aim spot follower-beam surface along))]
          (let [target (assoc next-attrs :aim (:aim solution))
                calibrated (resolve-geometry next-head target (previous-for-target options next-head) nil)]
            (if-not (:aim-reachable? calibrated)
              {:reason :unreachable}
              (let [footprints (follower-footprints next-head calibrated (:footprint solution) occupied (get outgoing follower))
                    overlap? (some (fn [[receiver spot]]
                                     (some (fn [[id other]]
                                             (and (or (not= receiver (:id surface)) (not= id leader))
                                                  (optics/footprints-overlap? spot other)))
                                           (get occupied receiver)))
                                   footprints)]
                (if overlap? {:reason :overlap}
                  (assoc solution :footprints footprints)))))
          {:reason (if spot :no-tangent :missed-receiver)})))))

(defn- apply-tracking! [patch ^objects assigned options]
  (let [links (:edge-tracking options)]
    (when-not (vector? links) (fail! "Edge tracking must be an ordered vector" {}))
    (let [shared (into {} (filter (fn [[id group]] (and (some? id) (next group))))
                       (group-by (comp :id :surface) links))
          followers (set (map :follower links))
          outgoing (reduce (fn [out {:keys [leader surface]}]
                             (if (and (contains? followers leader) (contains? shared (:id surface)))
                               (assoc-in out [leader (:id surface)] surface) out))
                           {} links)]
      ;; Seed independently aimed leaders first. Earlier successful followers
      ;; reserve space both where placed and where they lead another link.
      (loop [pending (seq links), seen #{}, suppressed #{}, reports []
             occupied (tracking-anchors patch assigned options shared followers)]
        (if (seq pending)
          (let [{:keys [leader follower] :as link} (first pending)]
            (when (or (nil? leader) (nil? follower) (= leader follower) (contains? seen follower))
              (fail! "Each follower must be new and distinct from its leader" {:link link}))
            (let [result (if (contains? suppressed leader)
                           {:reason :leader-suppressed}
                           (track-edge patch assigned options occupied outgoing link))
                  failed? (contains? result :reason)]
              (when-let [fixture (get (:by-id patch) follower)]
                (let [index (int (::index fixture))
                      attrs (aget assigned index)]
                  (aset assigned index (if failed? (assoc attrs :dimmer 0.0) (assoc attrs :aim (:aim result))))))
              (recur (next pending) (conj seen leader follower)
                     (cond-> suppressed failed? (conj follower))
                     (conj reports (merge {:leader leader :follower follower}
                                          (select-keys result [:aim :contact :reason])))
                     (reduce-kv (fn [spots id footprint] (assoc-in spots [id follower] footprint))
                                occupied (:footprints result)))))
          reports)))))

(defn- explicit-emitter-overrides
  "HDR can create physical emitter values from color when combining it with an
  explicit override. Preserve the original lane ownership for color trims."
  [patch ^objects assigned ^booleans present]
  (let [stride (int (::stride patch))]
    (into {}
          (map (fn [i]
                 (let [target (when assigned (aget assigned (int i)))
                       explicit? (if (or target (nil? present)) #(contains? target %)
                                   (let [base (* (int i) stride), slots (::attribute-slots patch)]
                                     #(aget present (+ base (int (slots %))))))]
                   [i (into #{} (filter explicit?) rgbw-attributes)])))
          (::corrected-targets patch))))

(defn- finish-contributions [patch ^objects assigned options values present pack]
  (let [links (:edge-tracking options)
        reports (when (seq links) (apply-tracking! patch assigned (prepare-previous-compact patch options)))
        options (cond-> options
                  (and (:hdr options) (seq (::corrected-targets patch)))
                  (assoc ::explicit-emitter-overrides (explicit-emitter-overrides patch assigned present)))
        contacts (when (:hdr options) (apply-hdr! patch options values present assigned))
        _ (when (:hdr options)
            ;; A tracked head that cannot reach its receiver stays dark even
            ;; when a neighboring source sends it HDR spill. Its own dimmer
            ;; was already zero while computing outgoing spatial highlights.
            (doseq [{:keys [follower reason]} reports :when reason
                    :let [i (get-in patch [:by-id follower ::index])] :when (some? i)]
              (aset assigned (int i) (assoc (aget assigned (int i)) :dimmer 0.0))))
        pack (if (or reports (:observe-hdr? options))
               (fn [opts] (cond-> (pack opts)
                            reports (assoc :edge-tracking reports)
                            (:observe-hdr? options) (assoc :hdr-contacts (or contacts {}))))
               pack)]
    (if (::prepare-movement? options)
      (let [targets (if assigned
                      (into {} (keep (fn [fixture]
                                       (let [attributes (aget assigned (int (::index fixture)))]
                                         (cond (:aim attributes) [(:id fixture) {:aim (:aim attributes)}]
                                               (:direction attributes) [(:id fixture) {:direction (:direction attributes)}]))))
                            (::moving-heads patch))
                      {})
            ;; Both sides of a tangent use the same CPU geometry. Independent
            ;; heads may still use the native solver within this frame.
            reference-ids (when reports (tracking-ids links))]
        {:targets targets :reference-ids reference-ids
         :pack (fn [solved]
                 (when-not (and (map? solved) (every? #(and (contains? targets %) (not (contains? reference-ids %))) (keys solved)))
                   (fail! "Movement results do not belong to this frame's eligible heads" {}))
                 (pack (assoc options ::solved-movement solved)))})
      (pack options))))

(defn- resolve-general-contributions [patch blocks options]
  (let [assigned (object-array (count (:fixtures patch)))
        sources (geometry-source-storage patch blocks)]
    (doseq [block blocks]
      (with-effect-source (:source block)
        (merge-general-assignments! patch assigned
                                   (case (:kind block)
                                     :assignments (:assignments block)
                                     :batch (expand-batch (:compiled block)))
                                   sources (:source block))))
    (persist-assignments! assigned)
    (finish-contributions patch assigned (assoc options ::geometry-sources sources) nil nil
                          #(pack-general-state patch assigned %))))

(defn- resolve-partitioned
  [patch blocks options]
  (let [blocks (if (> (count blocks) 1) (coverage/plan blocks) blocks)
        size (* (int (::stride patch)) (count (:fixtures patch)))
        values (double-array size), present (boolean-array size)
        targets (cond-> (general-targets patch blocks) (seq (:edge-tracking options)) (into (tracking-ids (:edge-tracking options))))]
    (if (empty? targets)
      (do (doseq [block blocks]
            (with-effect-source (:source block)
              (case (:kind block)
                :assignments (merge-packed-assignments! patch values present (:assignments block))
                :batch (merge-packed-batches! patch values present [(:compiled block)]))))
          (finish-contributions patch nil options values present #(pack-dense-state patch values present %)))
      (let [general (boolean-array (count (:fixtures patch)))
            assigned (object-array (count (:fixtures patch)))
            sources (geometry-source-storage patch blocks)]
        (doseq [id targets :let [fixture (get (:by-id patch) id)] :when fixture]
          (aset-boolean general (int (::index fixture)) true))
        (doseq [block blocks]
          (with-effect-source (:source block)
            (case (:kind block)
              :assignments
              (let [groups (group-by #(contains? targets (:target-id %)) (:assignments block))]
                (merge-packed-assignments! patch values present (get groups false))
                (merge-general-assignments! patch assigned (get groups true) sources (:source block)))
              :batch
              (do (merge-packed-batches! patch values present [(:compiled block)] general)
                  (merge-general-batch! patch assigned (:compiled block) general sources (:source block))))))
        (persist-assignments! assigned)
        ;; Mark zero-opacity targets too: their absent attributes and history use
        ;; the same reference path. Each target is packed once into private output.
        (dotimes [index (alength general)]
          (when (and (aget general index) (nil? (aget ^objects assigned index)))
            (aset ^objects assigned index {})))
        (finish-contributions patch assigned
                              (assoc (prepare-previous-compact patch options)
                                     ::general-assigned assigned ::geometry-sources sources)
                              values present #(pack-dense-state patch values present %))))))

(defn- typed-layer-context
  "Patch lookups for `afterglow.render.typed-layers/compose-group`, as
  primitive functions so its per-head loop does not box indices."
  [patch]
  (let [by-id (:by-id patch) fixtures (:fixtures patch) hdr? (::hdr? patch)]
    {:fixtures (count fixtures)
     :index-of (fn ^long [id] (if-let [fixture (get by-id id)] (long (::index fixture)) -1))
     ;; As validate-assignment!: HDR lets a colour exceed one on a head with emitters.
     :extended? (fn ^long [^long i] (if (and hdr? (::emission-channels (nth fixtures i))) 1 0))
     :color? (fn ^long [^long i] (if (contains? (::supported (nth fixtures i)) :color) 1 0))}))

(defn- prepare-contributions
  "Normalize the options, set the patch's HDR mode and validate every block
  ahead of native layer composition. Returns [patch options blocks]."
  [fixtures contributions options]
  (let [patch (if (and (map? fixtures) (= ::patch (:type fixtures))) fixtures (compile-patch fixtures))
        options (merge {:master 1.0 :blackout? false :previous-values {} :include-values? true :compact-values? false} options)
        options (cond
                  (:hdr options) options
                  (some :emission-gain contributions) (assoc options :hdr {:white-mix 1.0})
                  (:observe-hdr? options) (assoc options :hdr {})
                  :else options)
        patch (if (:hdr options) (assoc patch ::hdr? true) patch)
        options (with-dark-heads patch options)]
    (when-not (and (unit? (:master options)) (instance? Boolean (:blackout? options))
                   (instance? Boolean (:include-values? options)) (instance? Boolean (:compact-values? options))
                   (map? (:previous-values options))
                   (or (nil? (:pack-mapper options))
                       (and (fn? (:pack-mapper options)) (pos-int? (:pack-workers options)))))
      (fail! "Invalid render options" {:options options}))
    (when-not (vector? contributions) (fail! "Contributions must be an ordered vector" {}))
    (let [options (cond-> options (:hdr options) (assoc ::hdr-falloff (hdr/compile! (:hdr options))))
          blocks (mapv (fn [block]
                         (when-not (map? block) (fail! "Invalid contribution block" {}))
                         (with-effect-source (:source block)
                           (case (:kind block)
                             :assignments (do (when-not (vector? (:assignments block))
                                                (fail! "Assignment contribution needs a vector" {})) block)
                             :batch (assoc block :compiled (first (validate-batches patch [(:batch block)] (:native-layer block))))
                             (fail! "Unknown contribution kind" {:kind (:kind block)})))) contributions)]
      [patch options (hdr/apply-contribution-gains blocks (:hdr options) #(get-in patch [:by-id % ::emission-channels]))])))

(defn- compose-layers
  "Compose native layers in validated blocks, with typed colour groups when
  `typed?` and otherwise wholly on the general path."
  [patch blocks typed?]
  (layers/compose-fields blocks layer-rows
                         (fn [id attribute previous value blend opacity]
                           (blend-field (when (= :fog attribute) (get (:by-id patch) id))
                                        attribute previous value blend opacity))
                         (fn [{:keys [target-id attribute value] :as a}]
                           (validate-assignment! (get (:by-id patch) target-id) target-id attribute value
                                                 (:blend a :replace) a (::hdr? patch))) (::hdr? patch)
                         ;; An unknown head still faults in validation.
                         (fn [id attribute]
                           (if-let [fixture (get (:by-id patch) id)]
                             (contains? (::supported fixture) attribute)
                             true))
                         (when typed? (typed-layer-context patch))))

(defn- reduce-contributions [fixtures contributions options]
  (let [[patch options blocks] (prepare-contributions fixtures contributions options)
        partitioned? (and (not (:include-values? options)) (packed-plan? patch) (packed-number? (:master options)))
        resolve (fn [blocks]
                  (if partitioned?
                    (resolve-partitioned patch blocks options)
                    (resolve-general-contributions patch blocks options)))
        composed (compose-layers patch blocks (:typed-layers? options true))
        composition (meta composed)
        ;; Report how native layers were composed, for profiling and tests.
        report (fn [frame data] (if (instance? clojure.lang.IObj frame) (vary-meta frame merge data) frame))]
    (cond
      (::typed-layers/typed composition)
      ;; Typed colour groups skip the general path's validation of the
      ;; layer's lower rows. Should the frame fault, compose it again on the
      ;; general path so the fault keeps its message, data and source.
      (let [frame (try (resolve composed)
                       (catch Exception _ ::fault))]
        (if (= ::fault frame)
          (report (resolve (compose-layers patch blocks false)) {::typed-layers/fallback :fault-replay})
          (report frame {::typed-layers/typed true})))

      (::typed-layers/fallback composition)
      (report (resolve composed) (select-keys composition [::typed-layers/fallback]))

      :else (resolve composed))))

(defn resolve-contributions
  "Resolve the kernel's ordered mixed contribution stream exactly once.

  Blocks are {:kind :assignments :assignments [...]} or {:kind :batch :batch ...}.
  Every block keeps its position; ordinary writes between two batches cannot be
  moved ahead of or behind them. Scalar/color transport frames reduce directly
  into one owned target state, then pack once. Targets using geometry or exact
  numbers keep general arithmetic without expanding unrelated pixel batches.
  Heterogeneous patches, exact master levels and rich values use the general path.
  Assignments and batches accept :opacity in [0,1], default 1. Each write is
  previous + opacity * (blend(previous, value) - previous); zero skips the write,
  preserving earlier contributions and absent-attribute defaults. Profiled fog
  uses its calibrated off level when no earlier write exists and interpolates in
  physical DMX space. Geometry uses the same componentwise interpolation in world
  coordinates. Opacity never scales authored parameters. Scalar channel overrides
  remain distinct from RGB color.
  Blocks may carry :source provenance. Output validation/blending failures add
  that exact value as :effect-source in ex-data, retaining the original cause
  and data. Final geometric failures identify the last effective positive-opacity
  aim source, or direction source when no aim exists. Later valid replacement is
  allowed. Global patch/options/history errors remain unattributed. Provenance
  stays per block and sparse geometric target; no source maps are copied per pixel.
  Optional :edge-tracking links run after blending. Each {:leader id :follower id
  :surface receiver :along xyz} places the next beam tangent to its leader on the
  receiver. Independently aimed leaders and earlier followers take precedence
  on shared receivers, including where a follower leads another link. A missed,
  unreachable, or overlapping spot suppresses that follower's light for the
  frame and the returned :edge-tracking reports its reason.
  Native layer groups whose transforms only grade, guard, multiply or turn the
  hue of colour compose from typed colour columns into one owned batch, with
  the general path's bytes; `:typed-layers? false` composes every group on the
  general path. The returned frame's metadata then holds
  `:afterglow.render.typed-layers/typed` true, or the reason the typed
  attempt fell back under `:afterglow.render.typed-layers/fallback`
  (including :fault-replay when a typed frame faulted and was composed again).
  Options and ownership match resolve-frame. Typed arrays must remain read-only
  throughout this call; failed validation returns no frame or partial output."
  ([fixtures contributions] (resolve-contributions fixtures contributions {}))
  ([fixtures contributions options]
   (reduce-contributions fixtures contributions (dissoc options ::prepare-movement? ::solved-movement))))

(defn prepare-movement-frame
  "Purely merge ordered contributions once and capture effective world-space movement.
  :targets maps active head IDs to :aim or :direction after all priority/opacity
  layers. Call :pack with calibrated results for this exact frame (normalized
  pan/tilt, requested pan-deg/tilt-deg and aim-reachable?). Omitted heads use
  CPU geometry. Passing {} is the full CPU fallback. Capture the patch, options
  and last committed history together; the returned plan belongs to this frame."
  [patch contributions options]
  (reduce-contributions patch contributions (assoc (dissoc options ::solved-movement) ::prepare-movement? true)))

(defn resolve-batches
  "Resolve ordered typed batches; convenience form of resolve-contributions.
  Each batch carries :target-ids, :outputs from ir/evaluate-batch, optional
  :count and :blend (:replace/:max/:add). Options match resolve-frame."
  ([fixtures batches] (resolve-batches fixtures batches {}))
  ([fixtures batches options]
   (when-not (vector? batches) (fail! "Batches must be an ordered vector" {}))
   (resolve-contributions fixtures (mapv #(hash-map :kind :batch :batch %) batches) options)))


(defn portable-frame
  "Materialize a completed frame for a portable save boundary, never per tick.
  Converts all compact targets to ordinary values, preserving movement history,
  merges any richer values already present, and converts DMX bytes to unsigned
  vectors. No arrays, compilation, effect evaluation or output IO remain."
  [frame]
  (let [compact-values (when (:compact frame)
                         (into {} (map (juxt :id identity)) (project-compact (:compact frame))))
        values (merge {} compact-values (:values frame))
        ids (:target-order frame)]
    (when-not (and (vector? ids) (every? #(contains? values %) ids) (map? (:universes frame)))
      (fail! "Portable frame needs complete rich or compact values" {}))
    {:target-order ids :values values
     :universes (into (sorted-map)
                      (map (fn [[universe buffer]] [universe (mapv #(bit-and 255 %) buffer)]))
                      (:universes frame))}))
