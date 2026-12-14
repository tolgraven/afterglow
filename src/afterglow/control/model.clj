(ns afterglow.control.model
  "Immutable show commands. Logical time enters through the command envelope;
  accepted commands return event data, never start hardware or invoke user code.

  Where host hooks are passed: apply-command takes one trusted per-call
  argument, the authority, beside the command. It carries :operator-id and,
  under ::edit-targets, the host's edit target hooks. Both are resolved by the
  admitting adapter independently of the command payload, live for one call,
  and are never stored in receipts, history or saves; a command that carries
  ::edit-targets itself gains nothing. Only edit history operations read
  either, so a host target needs an operator, and apply-domain-command, which
  passes no authority, cannot reach the hooks. The decision (tolgraven/afterglow#174)
  is to keep the hooks there rather than add an options argument: they share
  the authority's provenance and lifetime, the namespaced key keeps them apart
  from the actor, and ::edit-targets is already a map of target kinds, so a
  second host kind adds an entry, not a new channel. Add a separate options
  argument when an operation outside edit history, or a caller without an
  operator, needs host context."
  (:require [afterglow.runtime.events :as events]
            [afterglow.control.bounded :as bounded]
            [afterglow.control.edit-history :as edit-history]
            [afterglow.control.effect-selection :as effect-selection]
            [afterglow.control.instance-order :as instance-order]
            [afterglow.control.pages :as pages]
            [afterglow.control.params :as params]
            [afterglow.control.targets :as targets]
            [afterglow.time :as musical-time]
            [afterglow.control.categories :as categories]
            [afterglow.control.system :as system])
  (:import (java.util SplittableRandom)))

(defn- reject! [code message & [details]]
  (throw (ex-info message {:control/error code :details details})))

(defn- require! [condition code message & [details]]
  (when-not condition (reject! code message details)))

(defn- identifier? [x] (or (keyword? x) (and (string? x) (not (empty? x)))))

(def reload-policies
  "Hot-reload policies a launch, cue or running instance may declare. :migrate
  adopts a newer definition and transforms private state through the state
  migration its compiled step carries (afterglow.runtime.engine/with-state-migration)."
  #{:pinned :restart :preserve-state :migrate})

(defn- duration? [x] (and (params/finite-number? x) (pos? x)))

(defn- nonnegative? [x] (and (params/finite-number? x) (<= 0 x)))

(defn- timing-option [sources field legacy-field]
  (some (fn [source]
          (cond (contains? source field) {:duration (get source field)}
                (contains? source legacy-field) {:legacy (get source legacy-field)})) sources))

(defn- check-duration! [duration positive?]
  (require! (and (empty? (musical-time/validate-duration duration))
                 (or (not positive?) (pos? (val (first duration)))))
            :invalid-duration "Duration must contain one valid beat, bar, phrase or ms value"))

(defn- clock [model time-ms]
  (musical-time/frame-clock {:time-ms time-ms :transport (:transport model)}))

(defn- start-clock
  "The clock at a time after the model's, its beat projected at the current
  tempo while the transport plays. The engine re-anchors it to the frame's
  own beat when a frame reaches that time (`anchor-waiting`)."
  [model time-ms]
  (let [{:keys [beat bpm playing?]} (:transport model)
        ahead (- (double time-ms) (double (:time-ms model)))]
    (cond-> (clock model time-ms)
      (and playing? (params/finite-number? beat) (params/finite-number? bpm) (pos? ahead))
      (assoc :beat (+ (double beat) (* ahead (/ (double bpm) 60000.0)))))))

(defn- waiting?
  "A launch admitted ahead that has not started at `time-ms`: before its
  start time or beat, or held at its start by a paused transport. Only an
  engine frame starts it."
  [instance time-ms]
  (and (::waiting instance)
       (or (::held instance) (contains? instance ::start-beat)
           (> (double (:started-at-ms instance)) (double time-ms)))))

(defn- shift-beat-timer [timer delta]
  (cond-> timer
    (and timer (= :beats (get-in timer [:duration :unit]))) (update :started-at + delta)))

(defn- restamp-timer [timer time-ms beat]
  (cond-> timer
    timer (assoc :started-at (case (get-in timer [:duration :unit]) :ms time-ms :beats beat))))

(defn starts-at?
  "Whether a frame with `clock` starts a launch admitted ahead: one at or past
  its start beat or time on a playing transport. A paused frame at or past
  its start time holds it instead (`hold-waiting`)."
  [instance {:keys [time-ms beat playing?]}]
  (if-let [start-beat (::start-beat instance)]
    (and playing? (params/finite-number? beat) (>= (double beat) (double start-beat)))
    (<= (double (:started-at-ms instance)) (double time-ms))))

(defn hold-waiting
  "A launch admitted ahead whose start a frame reached while the transport was
  paused waits for the transport, as a queued grid launch does. It starts on
  the first playing frame (`anchor-waiting`)."
  [instance]
  (assoc instance ::held true))

(defn anchor-waiting
  "Start a launch admitted ahead at `clock`, a playing frame at or after its
  start. One with a start time keeps it and re-anchors its beat clocks to the
  beat the frame reports for that time. One with a start beat, or held by a
  pause, starts at this frame's time and beat, as a launch admitted at this
  frame would."
  [instance clock]
  (let [{:keys [beat bpm playing? time-ms]} clock]
    (if (or (::held instance) (contains? instance ::start-beat))
      ;; Without a finite frame beat the beat clocks keep their projection.
      (let [beat (if (params/finite-number? beat) beat (:started-at-beat instance))]
        (cond-> (-> instance (dissoc ::waiting ::held ::start-beat)
                    (assoc :started-at-ms time-ms :started-at-beat beat))
          (:duration-timer instance) (update :duration-timer restamp-timer time-ms beat)
          (get-in instance [:system :gate :timer]) (update-in [:system :gate :timer] restamp-timer time-ms beat)
          ;; Paused before its start, its frozen clock is its start.
          (get-in instance [:system :paused-clock]) (update-in [:system :paused-clock] assoc :time-ms time-ms :beat beat)))
      (let [start (:started-at-ms instance)
            beat-at-start (when (params/finite-number? beat)
                            (if (and playing? (params/finite-number? bpm))
                              (- (double beat) (* (- (double time-ms) (double start)) (/ (double bpm) 60000.0)))
                              (double beat)))
            delta (when (and beat-at-start (params/finite-number? (:started-at-beat instance)))
                    (- beat-at-start (double (:started-at-beat instance))))]
        (cond-> (dissoc instance ::waiting)
          (and delta (not (zero? delta)))
          (-> (update :started-at-beat + delta)
              (cond-> (:duration-timer instance) (update :duration-timer shift-beat-timer delta)
                      (get-in instance [:system :gate :timer]) (update-in [:system :gate :timer] shift-beat-timer delta)
                      (params/finite-number? (get-in instance [:system :paused-clock :beat]))
                      (update-in [:system :paused-clock :beat] + delta))))))))

(defn- typed-index [entries]
  ;; A sorted map can reject a lookup of a string against a keyword, or
  ;; equate the two through its comparator. Commands require exact ID equality.
  (if (and (map? entries) (sorted? entries)) (into {} entries) entries))

(defn new-show
  "Create an inert model. Optional :history-limit bounds accepted-command retry
  receipts (default 1024). Initial registry/maps may be supplied by trusted code."
  ([] (new-show {}))
  ([initial]
   (require! (map? initial) :invalid-model "Initial show must be a map")
   (let [limit (get initial :history-limit 1024)
         model (merge {:show-id :main :epoch 0 :revision 0 :time-ms 0
                       :registry {:effects {} :cues {} :fixtures {} :versions {}}
                       :instances {} :pages {} :variables {}
                       :master 1.0 :blackout? false
                       :transport {:bpm 120 :playing? true :beat 0.0
                                   :meter {:beats-per-bar 4 :bars-per-phrase 4}}}
                      (dissoc initial :history-limit :control))]
     (require! (and (integer? limit) (pos? limit)) :invalid-model "History limit must be positive")
     (require! (identifier? (:show-id model)) :invalid-model "Show ID must be a keyword or nonempty string")
     (doseq [k [:epoch :revision]]
       (require! (and (integer? (get model k)) (<= 0 (get model k)))
                 :invalid-model "Epoch and revision must be nonnegative integers" {:field k}))
     (require! (nonnegative? (:time-ms model)) :invalid-model "Time must be finite and nonnegative")
     (require! (and (params/finite-number? (:master model)) (<= 0 (:master model) 1))
               :invalid-model "Master must be in [0,1]")
     (require! (instance? Boolean (:blackout? model)) :invalid-model "Blackout must be boolean")
     (doseq [k [:registry :instances :pages :variables :transport]]
       (require! (map? (get model k)) :invalid-model "Expected map" {:field k}))
     (require! (not-any? (fn [[id page]]
                          (or (= id pages/recent-page-id) (= (:id page) pages/recent-page-id)))
                        (:pages model))
               :invalid-model "The generated recent page ID cannot be authored")
     (assoc model
            :pages (typed-index (:pages model))
            :registry (-> (merge {:effects {} :cues {} :fixtures {} :versions {}} (:registry model))
                          (update :cues typed-index))
            :transport (merge {:bpm 120 :playing? true :beat 0.0
                               :meter {:beats-per-bar 4 :bars-per-phrase 4}} (:transport model))
            :control {:next-instance 0
                      :next-order (if (seq (:instances model))
                                    (inc (apply max (map #(get % :order 0) (vals (:instances model))))) 0)
                      :history-limit limit
                      :history {} :history-order []}))))

(defn- effect-definition [model cue]
  (if-let [version (:effect-version cue)]
    (or (get-in model [:registry :versions [:effects (:effect-id cue) version]])
        (let [current (get-in model [:registry :effects (:effect-id cue)])]
          (when (= version (:version current)) current)))
    (get-in model [:registry :effects (:effect-id cue)])))

(defn- archived-versions
  "The latest archived version of each [kind id] in `registry`'s :versions.
  A publication records this index in the registry's metadata together with
  the archive map it describes, and it is reused only while :versions is that
  identical immutable map; any other archive is scanned once. Publishing then
  costs the same however many revisions the show has kept
  (tolgraven/tolglow#784)."
  [registry]
  (let [versions (:versions registry)
        {indexed :versions latest :latest} (::version-index (meta registry))]
    (if (and (some? latest) (identical? versions indexed))
      latest
      (persistent!
       (reduce-kv (fn [index [kind id version] _]
                    (if (number? version)
                      (let [k [kind id]] (assoc! index k (max version (get index k version))))
                      index))
                  (transient {}) versions)))))

(defn- latest-version
  ([model kind id] (latest-version model kind id (archived-versions (:registry model))))
  ([model kind id archived]
   (let [current (get-in model [:registry kind id :version] 0)]
     (if-let [latest (get archived [kind id])] (max current latest) current))))

(defn- index-versions
  "Record `archived`, plus `version` of [kind id] just archived, as the index
  of `model`'s current :versions map."
  [model archived kind id version]
  (update model :registry vary-meta assoc ::version-index
          {:versions (get-in model [:registry :versions])
           :latest (update archived [kind id] (fnil max version) version)}))

(defn- check-params! [schemas values]
  (let [errors (params/validate-values schemas values)]
    (require! (empty? errors) :invalid-params "Invalid parameters" {:errors errors})))

(defn- end-keys? [ks]
  (or (nil? ks) (and (coll? ks) (not (map? ks)) (every? keyword? ks))))

(defn- affiliation-list?
  "A vector of distinct definition IDs, as a cue or an affiliation names its
  affiliations, highest priority first."
  [ids]
  (and (vector? ids) (every? identifier? ids) (= (count ids) (count (distinct ids)))))

(defn- validate-definition! [model kind definition]
  (require! (#{:effects :cues :fixtures :affiliations} kind) :invalid-kind "Unknown registry kind")
  (require! (map? definition) :invalid-definition "Definition must be a map")
  (require! (identifier? (:id definition)) :invalid-definition "Definition needs an ID")
  (require! (and (integer? (:version definition)) (pos? (:version definition)))
            :invalid-definition "Definition version must be a positive integer")
  (when (contains? definition :duration-ms)
    (require! (duration? (:duration-ms definition)) :invalid-duration "Duration must be positive"))
  (when (contains? definition :release-duration-ms)
    (require! (nonnegative? (:release-duration-ms definition)) :invalid-duration "Release duration must be nonnegative"))
  (when (contains? definition :duration) (check-duration! (:duration definition) true))
  (when (contains? definition :release-duration) (check-duration! (:release-duration definition) false))
  (when (contains? definition :system) (system/validate-options (:system definition)))
  (when (contains? definition :categories)
    (require! (and (vector? (:categories definition)) (every? keyword? (:categories definition)))
              :invalid-definition "Categories must be a vector of keyword tags"))
  (when (some? (:affiliations definition))
    (require! (affiliation-list? (:affiliations definition))
              :invalid-definition "Affiliations must be a vector of distinct IDs" {:path [:affiliations]}))
  (case kind
    :effects
    (let [schemas (get definition :params {})]
      (require! (map? schemas) :invalid-definition "Effect params must be a map")
      (doseq [[k schema] schemas]
        (require! (and (keyword? k) (params/valid-schema? schema))
                  :invalid-definition "Invalid parameter schema/default" {:param k})))
    :cues
    (let [effect (effect-definition model definition)]
      (when (contains? definition :selector)
        (require! (targets/selector? (:selector definition)) :invalid-targets "Invalid cue target selector"))
      (require! effect :unknown-effect "Cue refers to an unknown effect or version")
      (require! (params/finite-number? (get definition :priority 0))
                :invalid-definition "Priority must be finite")
      (require! (or (nil? (:effect-key definition)) (keyword? (:effect-key definition)))
                :invalid-definition "Effect key must be a keyword" {:path [:effect-key]})
      (require! (end-keys? (:end-keys definition))
                :invalid-definition "End keys must be a collection of keywords" {:path [:end-keys]})
      ;; An explicit nil policy predates validation and means the default, :pinned.
      (when (some? (:reload-policy definition))
        (require! (reload-policies (:reload-policy definition)) :invalid-definition
                  "Unknown reload policy" {:path [:reload-policy] :reload-policy (:reload-policy definition)}))
      (check-params! (get effect :params {}) (get definition :params {}))
      (check-params! (get effect :params {}) (get definition :saved-params {})))
    :fixtures nil
    ;; The host gives affiliations their meaning and resolves them before a
    ;; launch (Glow's cue affiliations); the model stores and versions them.
    :affiliations
    (do (require! (not (some #{(:id definition)} (:affiliations definition)))
                  :invalid-definition "An affiliation can't list itself" {:path [:affiliations]})
        (doseq [k [:params :cue]]
          (require! (or (not (contains? definition k)) (map? (get definition k)))
                    :invalid-definition (str "Affiliation " (name k) " must be a map") {:path [k]}))
        (require! (or (not (contains? definition :middleware)) (vector? (:middleware definition)))
                  :invalid-definition "Affiliation middleware must be a vector" {:path [:middleware]})))
  definition)

(defn- publish-definition [model kind definition]
  (validate-definition! model kind definition)
  (let [id (:id definition)
        previous (get-in model [:registry kind id])
        archived (archived-versions (:registry model))]
    (require! (or (= definition previous)
                   (> (:version definition) (latest-version model kind id archived)))
              :stale-definition-version "Publication must advance the definition version")
    (when (and (= :effects kind) (not= (:params previous) (:params definition)))
      (let [errors (params/dependent-cue-errors (get-in model [:registry :cues]) definition)]
        (require! (empty? errors) :incompatible-cue-presets
                  "Effect edit invalidates cue parameters" {:errors errors})))
    {:model (cond-> (-> model
                       (assoc-in [:registry kind id] definition)
                       (assoc-in [:registry :versions [kind id (:version definition)]] definition))
              (not= definition previous) (update-in [:registry :revision] (fnil inc 0))
              (and (= :cues kind) (nil? previous)) (pages/forget-cue id)
              true (index-versions archived kind id (:version definition)))
     :events [{:type :registry/published :kind kind :id id :version (:version definition)}]
     :result {:id id :version (:version definition)}}))

(defn- instance! [model id]
  (or (get-in model [:instances id])
      (reject! :unknown-instance "No active instance has that ID" {:instance-id id})))

(defn- running-instance! [model id]
  (let [instance (instance! model id)]
    (require! (= :running (:phase instance)) :instance-not-running
              "Instance is no longer running" {:instance-id id})
    instance))

(defn- layer-id [instance]
  (get-in instance [:source :native-layer :id]))

(defn- same-unit? [instance other]
  (or (= (:id instance) (:id other))
      (when-let [layer (layer-id instance)] (= layer (layer-id other)))))

(defn- priority-tiers [ordered]
  (reduce (fn [tiers instance]
            (update tiers (instance-order/effective-priority instance) (fnil conj []) instance))
          (sorted-map-by instance-order/compare-priority) ordered))

(defn- commit-order [model before after]
  (let [old-tiers (priority-tiers before)
        changed-tiers (into [] (keep (fn [[priority tier]]
                                     (when (not= (mapv :id (get old-tiers priority)) (mapv :id tier))
                                       tier))) (priority-tiers after))
        ids (mapv :id after)]
    {:model (reduce (fn [model tier]
                      (reduce-kv (fn [model rank instance]
                                   (assoc-in model [:instances (:id instance)] (assoc instance :render-order rank)))
                                 model tier)) model changed-tiers)
     :events (if (seq changed-tiers) [{:type :instances/reordered :instance-ids ids}] [])
     :result {:instance-ids ids}}))

(defn- with-render-priority [instance priority]
  (if (zero? (instance-order/compare-priority (:priority instance) priority))
    (dissoc instance :render-priority)
    (assoc instance :render-priority priority)))

(defn- compare-instance-priority ^long [instance priority]
  (instance-order/compare-priority (instance-order/effective-priority instance) priority))

(defn- set-active-priority [model {:keys [instance-id priority]}]
  (let [source (running-instance! model instance-id)
        _ (require! (params/finite-number? priority) :invalid-priority "Priority must be finite")
        before (instance-order/ordered model)
        unit? (partial same-unit? source)
        members (filterv unit? before)
        in-tier? #(zero? (compare-instance-priority % priority))
        after (if (every? in-tier? members)
                before
                (let [[earlier later] (split-with #(not (pos? (compare-instance-priority % priority)))
                                                  (remove unit? before))
                      moved (mapv #(with-render-priority % priority) members)]
                  (into (into (vec earlier) moved) later)))
        result (commit-order model before after)]
    (update result :result assoc :instance-id instance-id
            :render-priority (instance-order/effective-priority (get-in result [:model :instances instance-id])))))

(defn- set-reload-policy
  "Set a running instance's hot-reload policy, with every member of its native
  layer. A changed policy clears a recorded reload fault, so the new policy
  attempts the current definition again; the same policy changes nothing."
  [model {:keys [instance-id reload-policy]}]
  (let [source (running-instance! model instance-id)
        _ (require! (reload-policies reload-policy) :invalid-reload-policy "Unknown reload policy"
                    {:reload-policy reload-policy :allowed (vec (sort reload-policies))})
        members (filterv (partial same-unit? source) (vals (:instances model)))
        changed (filterv #(not= reload-policy (:reload-policy % :pinned)) members)]
    {:model (reduce (fn [model {:keys [id]}]
                      (update-in model [:instances id]
                                 ;; As :instance/retry: the engine reports recovery once it adopts.
                                 #(cond-> (-> % (assoc :reload-policy reload-policy) (dissoc :reload-fault))
                                    (:reload-fault %) (assoc :retry-fault (:reload-fault %)))))
                    model changed)
     :events (mapv (fn [{:keys [id] :as instance}]
                     {:type :instance/reload-policy-changed :instance-id id
                      :from (:reload-policy instance :pinned) :to reload-policy})
                   (sort-by :id changed))
     :result {:instance-id instance-id :reload-policy reload-policy
              :instance-ids (mapv :id (sort-by :id members))}}))

(defn- move-after [model {:keys [instance-id after-instance-id]}]
  (let [source (running-instance! model instance-id)
        target (running-instance! model after-instance-id)
        target-priority (instance-order/effective-priority target)
        before (instance-order/ordered model)
        moved (filterv (partial same-unit? source) before)
        destination (filterv (partial same-unit? target) before)]
    (require! (not (same-unit? source target)) :same-render-unit
              "Choose a different instance or compound layer")
    (when (or (layer-id source) (layer-id target))
      (require! (every? #(zero? (compare-instance-priority % target-priority))
                        (concat moved destination))
                :priority-mismatch "Compound reordering requires one effective priority tier"))
    (let [kept (remove (partial same-unit? source) before)
          [prefix from-target] (split-with (complement (partial same-unit? target)) kept)
          [target-run suffix] (split-with (partial same-unit? target) from-target)
          after (vec (concat prefix target-run moved suffix))]
      ;; A native layer renders where its last contributing member appears.
      ;; A split destination can have another effect after that position.
      (require! (= (count destination) (count target-run)) :interleaved-native-layer
                "The target compound layer has interleaved members")
      (let [after (if (and (not= before after)
                           (not (zero? (compare-instance-priority source target-priority))))
                    (assoc after (+ (count prefix) (count target-run)) (with-render-priority source target-priority))
                    after)]
        (update (commit-order model before after)
                :result assoc :instance-id instance-id :after-instance-id after-instance-id)))))

(defn- shuffle-tier [^SplittableRandom random tier]
  (let [slots (into [] (keep-indexed (fn [index instance]
                                      (when (and (= :running (:phase instance)) (nil? (layer-id instance)))
                                        index))) tier)]
    (loop [result tier, remaining (count slots)]
      (if (< remaining 2)
        result
        (let [a (nth slots (dec remaining))
              b (nth slots (.nextInt random remaining))]
          (recur (assoc result a (nth result b) b (nth result a)) (dec remaining)))))))

(defn- shuffle-instances [model {:keys [seed]}]
  (require! (and (integer? seed) (<= Long/MIN_VALUE seed Long/MAX_VALUE))
            :invalid-seed "Seed must be a signed 64-bit integer")
  (let [random (SplittableRandom. (long seed))
        before (instance-order/ordered model)
        after (into [] (mapcat (partial shuffle-tier random)) (vals (priority-tiers before)))]
    (commit-order model before after)))

(defn- time! [model command]
  (let [time (:time-ms command)]
    (require! (and (nonnegative? time) (>= time (:time-ms model)))
              :invalid-time "An explicit nondecreasing time-ms is required")
    time))

(def max-start-ahead-ms
  "How far after its command a launch's :start-at-ms, or the projected time of
  its :start-at-beat, may be."
  1000)

(defn- projected-ms
  "When the playing transport reaches `beat` at its current tempo, from its
  beat at its own :time-ms when it has one (a host that advances the
  transport before commands), else at the model's."
  [model beat]
  (let [{current :beat bpm :bpm at :time-ms} (:transport model)]
    (+ (double (if (params/finite-number? at) at (:time-ms model)))
       (* (- (double beat) (double current)) (/ 60000.0 (double bpm))))))

(defn- start-at-beat
  "Check a launch's :start-at-beat: a finite beat that the playing transport
  has not reached at the command's time `admitted`, and reaches within
  `max-start-ahead-ms` after it at its current tempo."
  [model admitted beat]
  (let [{current :beat bpm :bpm playing? :playing?} (:transport model)]
    (require! (and (params/finite-number? beat) (true? playing?)
                   (params/finite-number? current) (params/finite-number? bpm) (pos? bpm)
                   (let [start (projected-ms model beat)]
                     (and (> start (double admitted)) (<= start (+ (double admitted) max-start-ahead-ms)))))
              :invalid-launch "Launch :start-at-beat must be a beat the playing transport reaches within 1 s")
    (double beat)))

(defn- launch-instance [model command cue effect]
  (let [admitted (time! model command)
        launch (get command :launch {})
        _ (require! (map? launch) :invalid-launch "Launch options must be a map")
        ;; :start-at-ms admits a launch ahead of its start: it waits outside the
        ;; engine until a frame reaches that time, and its clocks start there.
        ;; :start-at-beat waits for the first playing frame at or past that
        ;; beat instead, and starts at that frame, as a launch admitted then.
        _ (require! (not (and (contains? launch :start-at-ms) (contains? launch :start-at-beat)))
                    :invalid-launch "Launch takes :start-at-ms or :start-at-beat, not both")
        start-beat (when (contains? launch :start-at-beat) (start-at-beat model admitted (:start-at-beat launch)))
        time (cond
               start-beat (projected-ms model start-beat)
               (contains? launch :start-at-ms)
               (let [start (:start-at-ms launch)]
                 (require! (and (params/finite-number? start) (>= start admitted)
                                (<= start (+ admitted max-start-ahead-ms)))
                           :invalid-launch "Launch :start-at-ms must be a time from the command's to 1 s after it")
                 start)
               :else admitted)
        targets (:targets launch)
        _ (when (contains? launch :targets)
            (require! (and (vector? targets) (every? identifier? targets)
                           (= (count targets) (count (distinct targets))))
                      :invalid-targets "Launch targets must be distinct fixture IDs"))
        _ (when (or (contains? launch :selector) (contains? cue :selector))
            (require! (contains? launch :targets) :invalid-targets "Resolve the selector to fixture IDs before launch"))
        priority (get launch :priority (get cue :priority 0))
        _ (require! (params/finite-number? priority) :invalid-launch "Launch priority must be finite")
        mode (get launch :mode :persistent)
        _ (require! (#{:persistent :held :timed :one-shot} mode) :invalid-launch "Unknown launch mode")
        duration-option (timing-option [launch cue effect] :duration :duration-ms)
        duration (:legacy duration-option)
        musical-duration (:duration duration-option)
        _ (when (#{:timed :one-shot} mode)
            (if (contains? duration-option :duration) (check-duration! musical-duration true)
                (require! (duration? duration) :invalid-duration "Timed/one-shot cues need a positive duration")))
        _ (require! (map? (get launch :params {})) :invalid-params "Launch params must be a map")
        overrides (merge (get cue :params {}) (get cue :saved-params {}) (get launch :params {}))
        _ (check-params! (get effect :params {}) overrides)
        values (try (params/resolve-values (get effect :params {}) overrides)
                    (catch clojure.lang.ExceptionInfo e
                      (reject! :invalid-params "Invalid parameter defaults" (ex-data e))))
        release-option (or (timing-option [launch cue effect] :release-duration :release-duration-ms)
                           (timing-option [(:envelope effect)] :release :release-ms))
        musical-release (:duration release-option)
        release (if (contains? release-option :duration) 0 (get release-option :legacy 0))
        _ (when (contains? release-option :duration) (check-duration! musical-release false))
        _ (require! (nonnegative? release) :invalid-duration "Release duration must be nonnegative")
        clock (if (> (double time) (double admitted)) (start-clock model time) (clock model time))
        reload-policy (or (:reload-policy launch) (:reload-policy cue) :pinned)
        _ (require! (reload-policies reload-policy) :invalid-launch "Unknown reload policy")
        next-id (loop [candidate (inc (get-in model [:control :next-instance]))]
                  (if (contains? (:instances model) (str (:epoch model) ":" candidate))
                    (recur (inc candidate)) candidate))
        order (get-in model [:control :next-order])
        id (str (:epoch model) ":" next-id)
        instance (cond-> {:id id :cue-id (:id cue) :effect-id (:id effect)
                          :effect-version (:version effect) :definition effect
                          :source (:source command)
                          :params values :started-at-ms time :started-at-beat (:beat clock)
                          :timing-meter (musical-time/normalize-meter (:meter clock)) :state {}
                          :priority priority :order order :phase :running
                          :launch-mode mode :release-duration-ms release
                          :reload-policy reload-policy}
                   (and (#{:timed :one-shot} mode) (not musical-duration)) (assoc :duration-ms duration)
                   (and (#{:timed :one-shot} mode) musical-duration)
                   (assoc :duration musical-duration :duration-timer (musical-time/start musical-duration clock))
                   (contains? launch :targets) (assoc :targets targets)
                   musical-release (assoc :release-duration musical-release)
                   (:gesture-id command) (assoc :gesture-id (:gesture-id command))
                   (keyword? (:effect-key cue)) (assoc :effect-key (:effect-key cue))
                   (> (double time) (double admitted)) (assoc ::waiting true)
                   start-beat (assoc ::start-beat start-beat))
        _ (doseq [source [effect cue launch] :when (contains? source :system)]
            (system/validate-options (:system source)))
        instance (system/initialize instance
                                    (merge {} (:system effect) (:system cue) (:system launch)) clock)]
    {:model (-> model (assoc-in [:instances id] instance)
                (assoc-in [:control :next-instance] next-id)
                (update-in [:control :next-order] inc))
     :events [{:type :instance/launched :instance instance}]
     :result {:instance-id id}}))

(def master-edit-target
  "The shared history address for the show master level."
  [:show-master :show :level])

(defn set-master-level
  "Validate and write the master level without an envelope or receipt. Used
  by an admitted command or by a host's history write hook."
  [model value]
  (require! (and (params/finite-number? value) (<= 0 value 1))
            :invalid-value "Master must be in [0,1]")
  {:model (assoc model :master value) :events [{:type :master/changed :value value}]})

(defn- with-launch-keys
  "The cue as launched: a launch's :effect-key and :end-keys, when it names
  them, replace the cue's (a host resolving inherited cue properties passes
  them this way)."
  [cue launch]
  (let [ks (when (map? launch) (into {} (filter (comp some? val)) (select-keys launch [:effect-key :end-keys])))]
    (require! (or (nil? (:effect-key ks)) (keyword? (:effect-key ks)))
              :invalid-launch "Launch effect key must be a keyword" {:path [:launch :effect-key]})
    (require! (end-keys? (:end-keys ks))
              :invalid-launch "Launch end keys must be a collection of keywords" {:path [:launch :end-keys]})
    (cond-> cue (seq ks) (merge ks))))

(defn- keyed-instances
  "IDs of running instances a launch of cue ends (legacy Afterglow effect
  keys): those launched with an :effect-key that is the cue's own :effect-key
  or one of its :end-keys, as `with-launch-keys` set them. The key is the one the instance was launched with,
  so editing or deleting its cue later changes nothing. An instance already
  releasing is left to finish; one still waiting to start is removed. Ends
  happen when the launch is admitted, also for a launch with a future start."
  [model cue]
  (let [ends (cond-> (set (:end-keys cue))
               (:effect-key cue) (conj (:effect-key cue)))]
    (when (seq ends)
      (->> (vals (:instances model))
           (filter #(and (= :running (:phase %)) (contains? ends (:effect-key %))))
           (sort-by :order)
           (mapv :id)))))

(defn- page-coordinate?
  "Check a bottom-origin coordinate in an authored page's sparse grid."
  [coordinate]
  (and (vector? coordinate) (= 2 (count coordinate))
       (every? #(and (integer? %) (<= 0 %)) coordinate)))

(defn- write-page [model page-id page]
  {:model (assoc-in model [:pages page-id] page)
   :events [{:type :page/changed :page-id page-id}]})

(defn- page-indexes [model]
  ;; Hosts can restore an existing model without constructing a new show.
  ;; A custom comparator must never authorize edits to a different typed ID.
  (cond-> model
    (sorted? (:pages model)) (update :pages typed-index)
    (sorted? (get-in model [:registry :cues])) (update-in [:registry :cues] typed-index)))

(defn- page-command [command]
  ;; Equality against a sorted map can use its comparator. Keep the same
  ;; ordinary coordinates in retry receipts that the page itself will use.
  (let [page (typed-index (:page command))]
    (if (map? page)
      (assoc command :page (cond-> page (contains? page :cells) (update :cells typed-index)))
      command)))

(defn- put-page
  "Validate a whole authored page and require a free ID for creation."
  [model {:keys [op page]}]
  (require! (map? page) :invalid-page "Page needs an ID and cells map")
  (let [page-id (:id page)
        cells (get page :cells {})]
    (require! (and (identifier? page-id) (map? cells))
              :invalid-page "Page needs an ID and cells map")
    (when (= op :page/create)
      (require! (not (contains? (:pages model) page-id))
                :page-exists "Page already exists" {:page-id page-id}))
    (doseq [[coordinate cue-id] cells]
      (require! (page-coordinate? coordinate) :invalid-page "Cell coordinates must be two nonnegative integers")
      (require! (get-in model [:registry :cues cue-id]) :unknown-cue "Page references unknown cue"))
    (write-page model page-id (assoc page :cells cells))))

(defn- set-page-cell
  "Compare the typed cue ID and edit only its cell in the current page."
  [model {:keys [page-id x y expected-cue-id cue-id] :as command}]
  (let [page (when (identifier? page-id) (get-in model [:pages page-id]))
        coordinate [x y]]
    (require! (map? page) :unknown-page "Authored page does not exist" {:page-id page-id})
    (require! (page-coordinate? coordinate) :invalid-page "Cell coordinates must be two nonnegative integers")
    (doseq [field [:expected-cue-id :cue-id]]
      (let [id (get command field)]
        (require! (and (contains? command field) (or (nil? id) (identifier? id)))
                  :invalid-command "Cell edit requires a cue ID or nil" {:field field})))
    (let [cells (typed-index (or (:cells page) {}))
          actual-cue-id (get cells coordinate)]
      (require! (= expected-cue-id actual-cue-id) :stale-page-cell "Page cell changed"
                {:page-id page-id :x x :y y :expected-cue-id expected-cue-id :actual-cue-id actual-cue-id})
      (require! (or (nil? cue-id) (get-in model [:registry :cues cue-id]))
                :unknown-cue "Page references unknown cue" {:cue-id cue-id})
      (write-page model page-id (assoc page :cells (if (nil? cue-id)
                                                     (dissoc cells coordinate)
                                                     (assoc cells coordinate cue-id)))))))

(defn- apply-operation [model {:keys [op] :as command}]
  (case op
    (:effect-selection/configure :effect-selection/toggle) (effect-selection/apply-operation model command)
    :registry/publish (publish-definition model (:kind command) (:definition command))
    :cue/put
    (let [cue (:cue command)
          old (get-in model [:registry :cues (:id cue)])]
      (when (contains? command :expected-version)
        (require! (= (:expected-version command) (:version old))
                  :stale-definition-version "Cue version changed"))
      (require! (map? cue) :invalid-definition "Cue must be a map")
      (publish-definition model :cues (assoc cue :version
                                            (or (:version cue)
                                                (inc (latest-version model :cues (:id cue)))))))
    (:cue/save-params :cue/clear-saved-params)
    (let [cue-id (:cue-id command)
          cue (get-in model [:registry :cues cue-id])
          _ (require! cue :unknown-cue "Cue does not exist")
          _ (when (contains? command :expected-version)
              (require! (= (:expected-version command) (:version cue))
                        :stale-definition-version "Cue version changed"))
          save? (= op :cue/save-params)
          instance (when save? (instance! model (:instance-id command)))
          _ (when save?
              (require! (and (= cue-id (:cue-id instance)) (= (:effect-id cue) (:effect-id instance)))
                        :wrong-cue-instance "Only this cue's active instance can supply saved parameters"))
          next-cue (-> (if save? (assoc cue :saved-params (:params instance)) (dissoc cue :saved-params))
                       (assoc :version (inc (latest-version model :cues cue-id))))
          result (publish-definition model :cues next-cue)]
      (update result :events conj {:type (if save? :cue/params-saved :cue/saved-params-cleared)
                                  :cue-id cue-id :version (:version next-cue)}))
    :cue/delete
    (let [id (:cue-id command)]
      (require! (get-in model [:registry :cues id]) :unknown-cue "Cue does not exist")
      {:model (-> model
                  (update-in [:registry :cues] dissoc id)
                  (update-in [:registry :revision] (fnil inc 0))
                  (pages/forget-cue id)
                  (update :pages (fn [pages]
                                   (into {} (map (fn [[k page]]
                                                   [k (update page :cells
                                                              #(into {} (remove (fn [[_ v]] (= id v))) %))])) pages))))
       :events [{:type :cue/deleted :cue-id id}]})
    (:cue/launch :effect/launch)
    (let [cue (when (= op :cue/launch)
                (with-launch-keys
                  (or (get-in model [:registry :cues (:cue-id command)])
                      (reject! :unknown-cue "Cue does not exist" {:cue-id (:cue-id command)}))
                  (:launch command)))
          effect (if cue (effect-definition model cue) (get-in model [:registry :effects (:effect-id command)]))]
      (require! effect :unknown-effect "Effect is not published")
      ;; Keyed instances end before the launch, as legacy Afterglow did, so
      ;; event consumers never see two running instances of one key.
      (let [ended (reduce (fn [acc id]
                            (let [r (apply-operation (:model acc) (assoc command :op :instance/end :instance-id id :force? false))]
                              (-> acc (assoc :model (:model r)) (update :events into (:events r)))))
                          {:model model :events []} (keyed-instances model cue))
            launched (launch-instance (:model ended) command cue effect)]
        (cond-> (update launched :events #(into (:events ended) %))
          cue (update :model pages/record-launch (:cue-id command)))))
    :instance/set-priority (set-active-priority model command)
    :instance/set-reload-policy (set-reload-policy model command)
    :instance/move-after (move-after model command)
    :instances/shuffle (shuffle-instances model command)
    :instance/end
    (let [id (:instance-id command)
          instance (instance! model id)
          time (time! model command)
          force? (get command :force? false)
          global-clock (clock model time)
          ;; A launch ended before its start never starts: nothing to release.
          force? (or force? (waiting? instance time))]
      (require! (instance? Boolean (get command :force? false)) :invalid-value "Force must be boolean")
      {:model (if force? (update model :instances dissoc id)
                  (let [resumed (system/apply-control instance {:op :instance/resume} global-clock)]
                    (assoc-in model [:instances id]
                              (system/release-instance resumed (system/private-clock resumed global-clock)))))
       :events [{:type (if force? :instance/removed :instance/released) :instance-id id :time-ms time}]
       :result {:instance-id id}})
    :instance/retry
    (let [id (:instance-id command) instance (instance! model id)]
      {:model (assoc-in model [:instances id]
                        (cond-> (dissoc instance :fault :reload-fault)
                          (or (:fault instance) (:reload-fault instance))
                          (assoc :retry-fault (or (:fault instance) (:reload-fault instance)))))
       :events [{:type :effect/retry-requested :instance-id id}]
       :result {:instance-id id}})
    :instance/remove
    (do (instance! model (:instance-id command))
        {:model (update model :instances dissoc (:instance-id command))
         :events [{:type :instance/removed :instance-id (:instance-id command)}]
         :result {:instance-id (:instance-id command)}})
    (:instance/pause :instance/resume :instance/opacity-set :instance/gain-set :instance/opacity-toggle :instance/envelope-set
     :instance/steps-set :instance/enter)
    (let [id (:instance-id command), instance (instance! model id)
          time (time! model command)
          ;; Before its start a launch takes controls at its start time.
          changed (system/apply-control instance command
                                        (if (waiting? instance time)
                                          (start-clock model (:started-at-ms instance))
                                          (clock model time)))]
      {:model (assoc-in model [:instances id] changed)
       :events [{:type :instance/system-changed :instance-id id :system (:system changed)}]
       :result {:instance-id id}})
    :group/apply
    (let [action (:action command)
          _ (require! (and (map? action)
                           (#{:instance/pause :instance/resume :instance/remove :instance/end
                              :instance/opacity-set :instance/gain-set :instance/opacity-toggle :instance/envelope-set
                              :instance/steps-set :instance/enter} (:op action))
                           (every? #{:op :value :envelope :force? :steps :attack} (keys action)))
                      :invalid-action "Group actions accept only instance system/lifecycle operations")
          _ (time! model command)
          _ (case (:op action)
              :instance/end (require! (instance? Boolean (:force? action false)) :invalid-value "Force must be boolean")
              :instance/remove nil
              (system/validate-control action))
          members (categories/select-instances model (:selector command))
          results (reduce (fn [{:keys [model events]} instance]
                            (let [result (apply-operation model (merge command action {:instance-id (:id instance)}))]
                              {:model (:model result) :events (into events (:events result))}))
                          {:model model :events []} members)]
      (assoc results :result {:instance-ids (mapv :id members)}))
    :param/set
    (let [id (:instance-id command)
          instance (instance! model id)
          k (:param command)
          value (:value command)]
      (check-params! (get-in instance [:definition :params] {}) {k value})
      {:model (assoc-in model [:instances id :params k] value)
       :events [{:type :param/changed :instance-id id :param k :value value}]})
    :master/set
    (set-master-level model (:value command))
    :blackout/set
    (do (require! (instance? Boolean (:value command)) :invalid-value "Blackout must be boolean")
        {:model (assoc model :blackout? (:value command)) :events [{:type :blackout/changed :value (:value command)}]})
    :transport/set
    (let [changes (:transport command)]
      (require! (and (map? changes) (every? #{:bpm :playing? :meter} (keys changes)))
                :invalid-value "Transport accepts bpm, playing? and meter")
      (when (contains? changes :bpm)
        (require! (and (params/finite-number? (:bpm changes)) (<= 1 (:bpm changes) 1000))
                  :invalid-value "BPM must be in [1,1000]"))
      (when (contains? changes :playing?)
        (require! (instance? Boolean (:playing? changes)) :invalid-value "Playing must be boolean"))
      (when (contains? changes :meter) (musical-time/normalize-meter (:meter changes)))
      {:model (update model :transport merge changes) :events [{:type :transport/changed :transport changes}]})
    (:page/put :page/create) (put-page (page-indexes model) command)
    :page/set-cell (set-page-cell (page-indexes model) command)
    :page/delete
    (let [id (:page-id command)]
      (require! (and (not= id pages/recent-page-id) (get-in model [:pages id]))
                :unknown-page "Page does not exist")
      {:model (update model :pages dissoc id)
       :events [{:type :page/deleted :page-id id}]})
    :show/restart
    (let [time (time! model command)]
      {:model (-> model (update :epoch inc) (assoc :instances {} :time-ms time)
                  (update :control dissoc :edit-history)
                  (assoc-in [:control :next-instance] 0)
                  (assoc-in [:control :next-order] 0)
                  (assoc-in [:control :history] {})
                  (assoc-in [:control :history-order] []))
       :events [{:type :show/restarted :epoch (inc (:epoch model))}]})
    (reject! :unknown-operation "Unknown command operation" {:op op})))

(def ^:private gesture-operations
  #{:gesture/begin :gesture/sample :gesture/end :gesture/cancel})

(def edit-history-limit
  "Maximum number of retained operator edit nodes, including the root."
  128)

(defn- edit-history-operation? [op]
  (or (gesture-operations op) (#{:history/set-vector :history/undo :history/redo :history/select} op)))

(defn- parameter-target [{:keys [instance-id param edit-target]}]
  (or edit-target [:instance-param instance-id param]))

(defn- host-target? [hooks [kind id param :as target]]
  (and (vector? target) (= 3 (count target)) (keyword? kind) (not= :instance-param kind)
       (identifier? id) (keyword? param) (some? (get hooks kind))))

(defn- target-label [id label]
  (if (and (string? label) (seq label))
    label
    (if (keyword? id) (subs (str id) 1) id)))

(defn edit-target-display
  "Return portable cue/effect labels for a live edit target. Completed edits
  retain these labels independently of their target's availability. A host
  target kind supplies its labels through its :display hook."
  ([model target] (edit-target-display model target nil))
  ([model [kind id :as target] hooks]
   (if (= :instance-param kind)
     (let [{:keys [cue-id effect-id definition]} (get-in model [:instances id])]
       (not-empty
         (cond-> {}
           (identifier? cue-id)
           (assoc :cue-id cue-id :cue-label (target-label cue-id (get-in model [:registry :cues cue-id :name])))
           (identifier? effect-id)
           (assoc :effect-id effect-id :effect-label (target-label effect-id (:name definition))))))
     (when-let [display (get-in hooks [kind :display])]
       (not-empty (select-keys (display model target) [:cue-id :cue-label :effect-id :effect-label]))))))

(defn- live-parameter-cell [instance param temporary?]
  (let [schema (get-in instance [:definition :params param])
        value (get-in instance [:params param])
        type (:type schema)]
    (when (and (= :running (:phase instance))
               (or temporary? (#{:number :integer} type) (edit-history/compound-types type))
               (params/valid-value? schema value))
      {:type type :value value})))

(defn- host-cell
  "A host target's live cell: {:value :schema} from its :cell hook, held to
  the same numeric and schema rules as an instance parameter."
  [model hooks [kind :as target] temporary?]
  (when-let [cell-of (get-in hooks [kind :cell])]
    (let [{:keys [value schema]} (cell-of model target)]
      (when (and (map? schema)
                 (or temporary? (#{:number :integer} (:type schema)))
                 (params/valid-value? schema value))
        {:type (:type schema) :value value :schema schema}))))

(defn- history-cell [model history [kind id param component :as target] temporary? & [hooks]]
  (if (= :instance-param kind)
    (let [instance (get-in model [:instances id])
          component? (some? component)]
      (when-let [cell (live-parameter-cell instance param (or temporary? component?))]
        (cond-> (assoc cell :generation (get-in history [:generations target] 0))
          (or temporary? component? (edit-history/compound-types (:type cell)))
          (assoc :schema (get-in instance [:definition :params param])))))
    (when-let [cell (host-cell model hooks target temporary?)]
      (cond-> (assoc cell :generation (get-in history [:generations target] 0))
        (not temporary?) (dissoc :schema)))))

(defn- write-target
  "Commit one history write. Instance parameters use :param/set; a host
  target kind writes through its :write hook, returning :model and :events."
  [model hooks [kind id param :as target] value]
  (if (= :instance-param kind)
    (apply-operation model {:op :param/set :instance-id id :param param :value value})
    (let [{next-model :model events :events} ((get-in hooks [kind :write]) model target value)]
      (require! (map? next-model) :invalid-history-target "A host edit target must return the next model")
      {:model next-model :events (vec events)})))

(defn touch-edit-target
  "Advance a tracked target's generation after a host write outside the
  history commands, as :param/set does for instance parameters, so undo and
  cancel cannot claim a value the host replaced. Untracked targets are left
  alone."
  [model target]
  (let [history (get-in model [:control :edit-history])
        affected (filter #(edit-history/overlapping? target %) (keys (:generations history)))]
    (if (seq affected)
      (assoc-in model [:control :edit-history]
                (reduce #(update-in %1 [:generations %2] inc)
                        (edit-history/remember-color history (edit-history/parameter-target target) nil)
                        affected))
      model)))

(defn retarget-edit-history
  "Move a host target's edits and generation to a new target, as when the
  host hands the cell to a launched instance holding the same value. A
  destination the history already tracks is refused with :control/error
  :history-target-conflict (see edit-history/retarget). Call it from a host
  operation admitted by apply-domain-command: a conflict there becomes a
  rejected ack with the identical model, never an escaping exception.
  apply-command takes no host reducer, and its edit target :write hooks must
  not change the edit history: the history operation replaces that subtree
  with its own result, so a retarget made inside a hook is discarded. (A
  conflict a hook raises is still a rejected ack; that route is unsupported.)"
  [model from to]
  (if (get-in model [:control :edit-history])
    (update-in model [:control :edit-history] edit-history/retarget from to)
    model))

(defn remove-edit-history-targets
  "Discard every edit to the given targets, splicing the tree around them.
  See edit-history/remove-targets."
  [model targets]
  (if (get-in model [:control :edit-history])
    (update-in model [:control :edit-history] edit-history/remove-targets targets)
    model))

(defn track-parameter-generations
  "Advance tracked parameter generations across an instance transition outside
  the command reducer. A parameter can disappear and later return with a new
  default that equals an earlier sample. Observe the loss of the live cell so
  undo, cancel and capture cannot claim the new value."
  [before model]
  (let [old-instances (:instances before)
        instances (:instances model)
        history (get-in model [:control :edit-history])]
    (reduce-kv (fn [model [kind id param component :as target] _]
                 (let [previous (get old-instances id)
                       current (get instances id)
                       temporary? (or (some? component) (get-in history [:open target :temporary?]))]
                   (if (and (= :instance-param kind)
                            (or (not= (:phase previous) (:phase current))
                                (not (identical? (:params previous) (:params current)))
                                (not (identical? (:definition previous) (:definition current))))
                            (or (not= (live-parameter-cell previous param temporary?)
                                      (live-parameter-cell current param temporary?))
                                (and (some? component)
                                     (not= (get-in previous [:definition :params param])
                                           (get-in current [:definition :params param])))))
                     (update-in model [:control :edit-history]
                                #(-> % (update-in [:generations target] inc)
                                     (edit-history/remember-color (edit-history/parameter-target target) nil)))
                     model)))
               model
               (:generations history {}))))

(defn- retain-history-generations [history op target]
  (let [history (if (#{:gesture/begin :history/set-vector} op)
                  (update history :generations #(assoc % target (get % target 0)))
                  history)]
    (if (#{:gesture/end :gesture/cancel :history/set-vector} op)
      (let [targets (into (set (keys (:open history))) (keep :target) (vals (:nodes history)))
            history (update history :generations select-keys targets)
            colors (select-keys (:colors history) (map edit-history/parameter-target targets))]
        (if (seq colors) (assoc history :colors colors) (dissoc history :colors)))
      history)))

(defn edit-history-save-projection
  "Return the saved :history and the :committed-components that recorded an
  ordinary edit during projection, even if retention later removed its node.
  A host can use the outcome to settle runtime holds on that save copy."
  [model]
  (when-let [history (get-in model [:control :edit-history])]
    (let [result
          (reduce (fn [{:keys [history] :as projection} [target gesture]]
                    (let [op (if (:temporary? gesture) :gesture/cancel :gesture/end)
                          result (edit-history/apply-action
                                   history {target (history-cell model history target (:temporary? gesture))}
                                   (assoc gesture :op op :target target
                                          :target-display (edit-target-display model target)))
                          next-history (retain-history-generations (:history result) op target)]
                      (cond-> (assoc projection :history next-history)
                        (and (not= target (edit-history/parameter-target target))
                             (not= (edit-history/position history) (edit-history/position next-history)))
                        (update :committed-components conj target))))
                  {:history history :committed-components #{}}
                  (sort-by (comp pr-str key) (:open history)))]
      (update result :history dissoc :open))))

(defn edit-history-snapshot
  "Return the saved edit tree. Close ordinary gestures as edits and omit
  temporary gestures. Conflict and no-op handling match live operations.

  Host target kinds are not visible here: the snapshot has no hooks, so an
  open gesture on a host target closes without a cell. It records no node
  and writes no rollback, whether it is ordinary or temporary, and the
  host's sampled value stays wherever the host keeps it. A host whose
  targets are saved settles its own gestures on the save projection before
  taking the snapshot: apply-command with its hooks is pure, so ending an
  ordinary gesture or cancelling a temporary one on a copy leaves the live
  model's in-progress drag or preview untouched."
  [model]
  (:history (edit-history-save-projection model)))

(defn- apply-history-operation [model {:keys [op instance-id param control-id gesture-id edit-target component] :as command}
                                operator-id & [hooks]]
  (let [gesture? (gesture-operations op)
        vector-write? (= :history/set-vector op)
        target (cond gesture? (edit-history/gesture-target command)
                     vector-write? (parameter-target command))
        history (or (get-in model [:control :edit-history]) (edit-history/new-history edit-history-limit))
        _ (when gesture?
            (require! (and (if (contains? command :edit-target)
                             (and (nil? instance-id) (not (contains? command :component)) (host-target? hooks edit-target))
                             (and (identifier? instance-id) (keyword? param)))
                           (or (not (contains? command :component))
                               (and (integer? component) (<= 0 component Integer/MAX_VALUE)))
                           (identifier? control-id) (identifier? gesture-id))
                      :invalid-gesture "Gesture needs an instance, parameter, control and gesture ID"))
        _ (when vector-write?
            (require! (and (not-any? #(contains? command %) [:edit-target :component])
                           (identifier? instance-id) (keyword? param)
                           (identifier? control-id))
                      :invalid-history-target "Vector edit needs an instance, parameter and control ID"))
        temporary? (if (= :gesture/begin op) (true? (:temporary? command))
                      (get-in history [:open target :temporary?]))
        targets (if target [target] (keys (:generations history)))
        cells (into {} (keep (fn [target]
                               (when-let [cell (history-cell model history target temporary? hooks)]
                                 [target cell]))) targets)
        action (cond-> (assoc command :actor operator-id :target target)
                 (or (= :gesture/end op) vector-write?) (assoc :target-display (edit-target-display model target hooks)))
        proposal (edit-history/apply-action history cells action)
        _ (require! (= :accepted (:status proposal)) (:code proposal)
                    (if (and (= :history-conflict (:code proposal))
                             (#{:history/undo :history/redo :history/select} op))
                      "A parameter changed after this edit was recorded. History kept the current value."
                      "Edit history command rejected")
                    (select-keys proposal [:target]))
        next-history (if (and vector-write? (empty? (:writes proposal)))
                       history
                       (retain-history-generations (:history proposal) op target))
        result (reduce (fn [{:keys [model events]} [target value]]
                         (let [write (write-target model hooks target value)]
                           {:model (:model write) :events (into events (:events write))}))
                       {:model model :events []}
                       (sort-by (comp pr-str key) (:writes proposal)))]
    (-> (if (= history next-history) result (assoc-in result [:model :control :edit-history] next-history))
        (assoc :result (assoc (select-keys proposal [:discarded])
                             :history-cursor (:cursor next-history)
                             :history-position (edit-history/position next-history))))))

(defn settle-temporary-gestures-for-save
  "Project a save with temporary edits canceled under their captured owners.
  Return the settled gestures so hosts can release corresponding runtime holds.
  The live model, receipts and revision remain untouched.

  Only :instance-param gestures are settled. Temporary gestures on host
  target kinds are skipped, their preview values are not rolled back, and
  they are absent from :settled; edit-history-snapshot then closes them
  without a cell. A host whose targets are saved cancels its own temporary
  gestures on this projection, through apply-command with its hooks, before
  the snapshot; never on the live model, where every autosave would end the
  operator's preview. The owner each cancel must carry is in
  edit-history/open-gestures."
  [model]
  (reduce-kv (fn [{:keys [model] :as projection} [kind id param component :as target] {:keys [actor temporary?] :as gesture}]
               ;; No hooks here: a host settles its own temporary gestures before saving.
               (if (and temporary? (= :instance-param kind))
                 (let [cancel (cond-> (assoc gesture :op :gesture/cancel :instance-id id :param param)
                                (some? component) (assoc :component component))
                       result (apply-history-operation model cancel actor)]
                   (-> projection (assoc :model (:model result)) (assoc-in [:settled target] gesture)))
                 projection))
             {:model model :settled {}}
             (get-in model [:control :edit-history :open] {})))

(defn- track-external-write [model {:keys [op instance-id param] :as command} result]
  (let [tracked (get-in model [:control :edit-history :generations])
        [target path] (when (seq tracked)
                        (case op
                          :param/set [[:instance-param instance-id param] [:instances instance-id :params param]]
                          :master/set [master-edit-target [:master]]
                          nil))]
    (if (and target (not= (get-in model path) (get-in (:model result) path)))
      (update result :model touch-edit-target target)
      result)))

(defn- receipt [model command status]
  {:command-id (:command-id command) :show-id (:show-id model)
   :epoch (:epoch model) :revision (:revision model) :status status})

(defn- remember [model command ack operator-id]
  (let [id (:command-id command)
        [order evicted] (bounded/append (vec (get-in model [:control :history-order])) id
                                        (get-in model [:control :history-limit]))
        entry (cond-> {:command command :ack ack} operator-id (assoc :operator-id operator-id))]
    (-> model
        (assoc-in [:control :history-order] order)
        (update-in [:control :history] #(reduce dissoc (assoc % id entry) evicted)))))

(defn- admit-command [model command authority operation]
  (try
    (require! (map? command) :invalid-command "Command must be a map")
    (require! (identifier? (:command-id command)) :invalid-command "Command needs a stable ID")
    (require! (= (:show-id model) (:show-id command)) :wrong-show "Command targets a different show")
    (require! (= (:epoch model) (:epoch command)) :stale-epoch "Show epoch changed")
    (require! (some? (:source command)) :invalid-command "Command needs a source")
    (let [command (case (:op command)
                    (:page/create :page/put) (page-command command)
                    command)
          operator-id (when (edit-history-operation? (:op command))
                        (let [id (:operator-id authority)]
                          (require! (identifier? id) :operator-required "Edit history requires a trusted operator")
                          id))]
      (if-let [cached (get-in model [:control :history (:command-id command)])]
        (do
          (require! (= command (:command cached)) :command-id-conflict "Command ID reused with different data")
          (require! (= operator-id (:operator-id cached))
                    :command-id-conflict "Command ID reused with different operator")
          {:model model :events [] :ack (:ack cached)})
        (do
          (when (contains? command :expected-revision)
            (require! (= (:revision model) (:expected-revision command))
                      :stale-revision "Show revision changed"))
          (when (contains? command :time-ms) (time! model command))
          (let [{next-model :model events :events result :result}
                (if operator-id (apply-history-operation model command operator-id (::edit-targets authority))
                    (track-external-write model command (operation model command)))
                updated (cond-> (update next-model :revision inc)
                          (contains? command :time-ms) (assoc :time-ms (:time-ms command)))
                ack (merge (receipt updated command :accepted) result)
                remembered (remember updated command ack operator-id)
                remembered (if (contains? model ::events/pending)
                             (events/collect remembered :control
                               {:kind :command :id (or operator-id (get-in command [:source :adapter])
                                                       (get-in command [:source :type]) (:source command))}
                               events)
                             remembered)]
            {:model remembered :events (vec events) :ack ack}))))
    (catch clojure.lang.ExceptionInfo e
      (if-let [code (:control/error (ex-data e))]
        {:model model :events []
         :ack (assoc (receipt model command :rejected) :code code :message (.getMessage e)
                     :details (:details (ex-data e)))}
        (throw e)))))

(defn apply-command
  "Apply one command atomically as data. Accepted writes increment revision.
  Rejected commands return the identical model and a structured ack. Duplicate
  accepted IDs return their original ack and no events; a reused ID with changed
  payload is rejected. Retry history is bounded, so callers must expire sessions
  rather than replay commands after receipts have been evicted. Restart changes
  epoch and drops active instances and their edit history.

  A launch's optional :launch :start-at-ms, from the command's :time-ms to
  `max-start-ahead-ms` after it, admits the launch ahead: the receipt and
  instance exist now, its clocks start at that time and the engine leaves it
  out of every frame before it. :launch :start-at-beat instead waits for the
  first playing frame at or past that beat, which the playing transport must
  reach within `max-start-ahead-ms` at its tempo, and starts there exactly as
  a launch admitted in that frame would, whatever the tempo, a nudge or a
  pause does meanwhile.

  :instance/set-priority takes a running :instance-id and finite :priority. The
  instance or its active native layer appends to the requested tier. The
  receipt includes the selected instance's effective :render-priority.
  :instance/set-reload-policy takes a running :instance-id and a :reload-policy
  from reload-policies. It applies to the instance's whole native layer, and a
  changed policy clears a recorded :reload-fault so the new policy retries.
  :instance/move-after takes :instance-id and :after-instance-id. Standalone
  moves can change effective priority. Compound members move together within
  one tier. :instances/shuffle takes a signed 64-bit :seed and shuffles running
  standalone slots within each effective tier.
  All three return committed :instance-ids in render input order. Capture
  :expected-revision when the operation depends on a previously displayed order.

  :effect-selection/toggle takes :control (:solo or :mute), a :selector,
  and an optional :mode (:exclusive or :additive) that overrides the
  configured mode for that action alone. An exclusive toggle replaces the
  control's whole selection with its targets in one commit, or clears it when
  exactly those targets are selected. A toggle whose selector matches no
  instance is an accepted no-op: the selection stays and no event is emitted.
  :additive? true is the older shorthand for :mode :additive, and
  :additive? true with :mode :exclusive is rejected; :additive? false means no
  modifier and agrees with either mode. :effect-selection/configure takes :modes
  with either control set to :exclusive or :additive.

  :page/set-cell takes a :page-id, :x and :y, and requires both :expected-cue-id
  and :cue-id. IDs are compared as authored keywords or strings. Use nil to
  expect a vacant cell or to clear it. A changed cell rejects as :stale-page-cell.
  :page/create takes a :page map and rejects an existing ID as :page-exists.
  :page/put replaces a whole page. All three emit :page/changed when accepted.

  Gesture and history operations require an :operator-id from a trusted caller
  in the separate authority argument. This is a public actor identifier for
  history and events. Adapters resolve it independently of command payloads.
  History navigation checks both the expected cursor and the edit-tree position
  within the show epoch, including after a retry receipt has been evicted.
  Ordinary :param/set keeps its original validation and numeric representation.
  Generation tracking compares canonical model values using Clojure equality.
  Instance gesture commands can carry a zero-based :component for vector and
  range values or for color hue, saturation and brightness. Their samples
  carry a scalar. The reducer combines it with the current sibling components.

  A host can register edit target kinds besides :instance-param, such as a
  staged cue's parameters, under ::edit-targets in the authority:
  {kind {:cell (fn [model target]) -> {:value :schema} or nil when unavailable,
         :write (fn [model target value]) -> {:model :events},
         :display (fn [model target]) -> cue/effect labels}}.
  A gesture then names its target as :edit-target [kind id param] in place of
  :instance-id and :param. History travel reads and writes those targets
  through the same hooks, so their writes emit the host's events, never
  :param/changed. Hooks are host functions supplied per call; they are not
  saved. Nothing at save time has the hooks: settle-temporary-gestures-for-save
  skips host targets and edit-history-snapshot closes an open host gesture
  without a cell (no node, no rollback write). A host whose targets are saved
  settles its own gestures through this function with its hooks on the save
  projection, not the live model: end ordinary gestures and cancel temporary
  ones (ending a temporary gesture is rejected :temporary-gesture). Write
  hooks must not change the edit history, which the history operation
  replaces with its own result. Use touch-edit-target after
  other host writes, and retarget-edit-history or remove-edit-history-targets
  when the host hands a cell on or discards it. The namespace docstring
  records why hooks travel in the authority."
  ([model command] (apply-command model command nil))
  ([model command authority] (admit-command model command authority apply-operation)))

(defn apply-domain-command
  "Admit a host's pure [model command] operation through the shared receipt,
  epoch and revision checks without supplying trusted operator authority.
  The operation returns :model, :events and optional :result, or throws an
  ExceptionInfo with :control/error. The host dispatches its own operation IDs."
  [model command operation]
  (admit-command model command nil operation))
