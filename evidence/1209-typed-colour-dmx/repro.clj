;; Hardware-free reproduction from tolgraven/tolglow#1209, run in both output modes.
(require '[afterglow.render.frame :as frame]
         '[clojure.data.json :as json])

(def rig [{:id :p :universe 1 :address 1
           :channels {:red 1 :green 2 :blue 3 :dimmer 4}}])

(defn wash [red opacity]
  {:kind :batch
   :batch {:target-ids [:p] :opacity opacity
           :outputs {:color {:type :vec3 :components 3
                             :values (double-array [red 0.0 0.0])}}}})

(defn layer [expr member-opacity]
  {:kind :assignments :source :modifier :assignments []
   :native-layer {:id :m :member 0 :target-ids [:p]
                  :member-opacity member-opacity
                  :transforms [{:attribute :color :value expr}]}})

(defn dimmer [source]
  {:kind :assignments :source source
   :assignments [{:target-id :p :attribute :dimmer
                  :value Long/MAX_VALUE :blend :add}]})

(defn render [blocks options typed?]
  (try
    (let [result (frame/resolve-contributions rig blocks (assoc options :typed-layers? typed?))
          universe ^bytes (get-in result [:universes 1])]
      {:dmx (mapv #(bit-and 255 (aget universe %)) (range 4))
       :color (get-in result [:values :p :color])})
    (catch Exception e
      (let [data (ex-data e)]
        {:error (ex-message e)
         :error-data (pr-str data)
         :effect-source (str (:effect-source data))}))))

(def denominator 1000000000000000000000000N)

(def almost-one (/ (dec denominator) denominator))

(def previous-color {:op :previous :attribute :color :default [0.5 0.0 0.0]})

(def near-one-row
  {:kind :assignments
   :assignments [{:target-id :p :attribute :color :value [0.1 0.0 0.0]
                  :opacity almost-one}]})

(def scenarios
  [[:member-opacity [(wash 1.0 1) (layer [0.1 0.0 0.0] almost-one)] {}]
   [:lower-batch [(wash 1.0 1) (wash 0.1 almost-one) (layer previous-color 1)] {}]
   [:lower-assignment [(wash 1.0 1) near-one-row (layer previous-color 1)] {}]
   [:positive-underflow [(wash 1.0 1E-400M) (layer previous-color 1)] {}]
   [:hdr-scalar-overflow [(dimmer :lower-1) (dimmer :lower-2) (layer [0.1 0.0 0.0] 1)]
    {:hdr {}}]])

(def modes
  [[:rich {:include-values? true}]
   [:compact {:include-values? false :compact-values? true}]])

(defn capture [[scenario blocks options] [mode route-options]]
  (let [opts (merge options route-options)]
    {:case scenario
     :mode mode
     :typed-enabled (render blocks opts true)
     :general (render blocks opts false)}))

(let [[revision output] *command-line-args*]
  (assert (and (re-matches #"[0-9a-f]{40}" (or revision "")) output)
          "Supply the full Afterglow revision and the output path.")
  (spit output
        (str (json/write-str
              {:revision revision
               :java (System/getProperty "java.version")
               :dmx-channels ["red" "green" "blue" "dimmer"]
               :almost-one (str almost-one)
               :positive-underflow "1E-400M"
               :rows (mapv (fn [[scenario mode]] (capture scenario mode))
                           (for [scenario scenarios, mode modes] [scenario mode]))}
              :escape-slash false)
             "\n")))
