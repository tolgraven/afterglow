(ns afterglow.control.resolution-test
  (:require [afterglow.control.resolution :as resolution]
            [afterglow.control.parameter-edit :as edit]
            [afterglow.render.blocks :as blocks]
            [afterglow.render.frame :as frame]
            [afterglow.render.frame-test :refer [assignment bytes-at]]
            [afterglow.render.ir :as ir]
            [clojure.test :refer [deftest is testing]]))

(defn fixture [chans] {:id :light :address 1 :universe 1 :channels chans})

(def knob {:op :param :key :width})

(defn definition [attr] {:outputs {attr {:op :multiply :args [knob {:op :const :value 1.0}]}}})

(deftest direct-and-indirect-output-width-follows-patch-and-targets
  (let [coarse (fixture {:pan 1 :tilt 2 :dimmer 3})
        fine (assoc (fixture {:pan [1 2] :tilt [3 4] :dimmer [5 6]}) :id :fine)
        patch (resolution/patch-widths [coarse fine])]
    (is (= 16 (resolution/parameter-bits patch (definition :pan) :width)))
    (is (= 8 (resolution/parameter-bits patch (definition :pan) :width [:light])))
    (is (= 16 (resolution/parameter-bits patch (definition :dimmer) :width [:fine])))
    (is (= 16 (resolution/parameter-bits patch (definition :direction) :width)))
    (is (nil? (resolution/parameter-bits patch (definition :pan) :speed)))
    (is (= 8 (resolution/parameter-bits [(fixture {:red 1 :green 2 :blue 3})] (definition :dimmer) :width)))))

(deftest identical-spellings-have-distinct-physical-targets
  (let [coarse (assoc (fixture {:pan 1}) :id :spot)
        fine (assoc (fixture {:pan [1 2]}) :id "spot" :address 2)
        only-keyword (assoc (definition :pan) :targets [:spot])
        only-string {:outputs [{:attribute :pan :value knob :targets ["spot"]}]}]
    (doseq [fixtures [[coarse fine] [fine coarse]]]
      (let [patch (resolution/patch-widths fixtures)]
        (is (= 16 (resolution/parameter-bits patch (definition :pan) :width)))
        (is (= 8 (resolution/parameter-bits patch only-keyword :width [:spot])))
        (is (= 16 (resolution/parameter-bits patch only-string :width ["spot"])))
        (is (nil? (resolution/parameter-bits patch only-keyword :width ["spot"])))
        (is (nil? (resolution/parameter-bits patch only-string :width [:spot])))))
    (is (= 16 (resolution/parameter-bits [{"id" "spot" "channels" {"pan" [1 2]}}]
                                          {"outputs" {"pan" {"op" "param" "key" "width"}}}
                                          "width" ["spot"])))))

(deftest output-block-indices-follow-registry-order-and-keep-target-types
  (let [coarse (fixture {:fog 1 :pan [2 3]})
        fine (assoc (fixture {:fog [1 2]}) :id "light" :address 4)
        patch (resolution/patch-widths [coarse fine])
        dry {:op :const :value 0.0}
        indexed {[:outputs 0] {:base knob :stages []}}]
    (testing "map shorthand sorts attribute keys, while a vector uses its authored order"
      (doseq [outputs [(array-map :pan dry :fog dry) (array-map :fog dry :pan dry)]]
        (is (= 8 (resolution/parameter-bits patch {:outputs outputs :blocks indexed} :width [:light]))))
      (is (= 16 (resolution/parameter-bits patch {:outputs [{:attribute :pan :value dry}
                                                           {:attribute :fog :value dry}]
                                                 :blocks indexed} :width [:light]))))
    (testing "an indexed binding addresses one output even when two share an attribute"
      (let [outputs [{:attribute :fog :value dry :targets ["light"]}
                     {:attribute :fog :value dry :targets [:light]}]
            definition {:outputs outputs :blocks indexed :targets ["light" :light]}]
        (is (= 16 (resolution/parameter-bits patch definition :width)))
        (is (= 16 (resolution/parameter-bits patch definition :width ["light"])))
        (is (nil? (resolution/parameter-bits patch definition :width [:light])))
        (is (nil? (resolution/parameter-bits patch (assoc definition :targets [:light]) :width)))))
    (testing "unrestricted output selection uses the finest channel of a mixed patch"
      (let [definition {:outputs {:fog dry} :blocks indexed}]
        (is (= 8 (resolution/parameter-bits patch definition :width [:light])))
        (is (= 16 (resolution/parameter-bits patch definition :width ["light" :light])))))))

(deftest an-output-block-replaces-its-dry-expression-without-addressing-layer-transforms
  (let [patch (resolution/patch-widths [(fixture {:fog 1 :pan [2 3]})])
        dry {:op :param :key :dry}
        stage {:block :lfo/sine :mode :add :inputs {:phase {:op :param :key :phase}}}
        output {:outputs {:fog dry}}]
    (doseq [ref [[:outputs 0] [:outputs :fog]]]
      (let [explicit (assoc output :blocks {ref {:base knob :stages [stage]}})
            implicit (assoc output :blocks {ref {:stages [stage]}})]
        (is (= 8 (resolution/parameter-bits patch explicit :width)))
        (is (nil? (resolution/parameter-bits patch explicit :dry)))
        (is (= 8 (resolution/parameter-bits patch explicit :phase)))
        (is (= 8 (resolution/parameter-bits patch implicit :dry)))))
    (let [layered (assoc output :layer {:transforms [{:attribute :pan :value dry}]})]
      (is (= 16 (resolution/parameter-bits patch layered :dry)))
      (doseq [ref [[:outputs 0] [:outputs :fog]]]
        (is (= 16 (resolution/parameter-bits patch (assoc layered :blocks {ref {:base knob :stages []}}) :dry))))
      (is (nil? (resolution/parameter-bits patch (assoc layered :blocks {[:outputs 1] {:base knob :stages []}}) :width))))))

(deftest output-block-precision-follows-the-last-effective-replacement
  (let [patch (resolution/patch-widths [(fixture {:fog 1})])
        prior {:block :lfo/saw :mode :add :inputs {:phase {:op :param :key :prior}}}
        stage {:block :lfo/saw :inputs {:phase {:op :param :key :phase}}}
        destination {:outputs {:fog {:op :param :key :dry}}}]
    (doseq [ref [[:outputs 0] [:outputs :fog]]
            [replacement expected]
            [[stage [nil nil 8 nil]]
             [(assoc stage :amount 1.0) [nil nil 8 nil]]
             [(assoc stage :amount {:op :const :value 1}) [nil nil 8 nil]]
             [(assoc stage :amount 0.25) [8 8 8 nil]]
             [(assoc stage :amount {:op :param :key :wet}) [8 8 8 8]]
             [(assoc stage :amount 0.0) [8 8 nil nil]]
             [(assoc stage :amount {:op :const :value 0}) [8 8 nil nil]]
             [(assoc stage :mode :add) [8 8 8 nil]]
             [(assoc stage :mode :multiply) [8 8 8 nil]]]]
      (let [definition (assoc destination :blocks {ref {:stages [prior replacement]}})]
        (is (= expected (mapv #(resolution/parameter-bits patch definition %) [:dry :prior :phase :wet]))
            (pr-str [ref replacement]))))))

(deftest output-block-precision-uses-the-captured-and-local-prefab-defaults
  (let [patch (resolution/patch-widths [(fixture {:fog 1})])
        imported {:mode :add :inputs {:phase {:op :param :key :imported}} :expression {:op :input :key :phase}}
        local {:mode :replace :inputs {:phase {:op :param :key :local}} :expression {:op :input :key :phase}}
        binding {:stages [{:block :lfo/saw}]}
        definition {:outputs {:fog {:op :param :key :dry}}
                    :blocks {[:outputs 0] binding}
                    :imported-prefabs {:lfo/saw imported}}
        with-local (assoc definition :prefabs {:lfo/saw local})
        with-override (assoc-in with-local [:blocks [:outputs 0] :stages 0 :inputs :phase] knob)
        widths #(mapv (partial resolution/parameter-bits patch %) [:dry :imported :local :width])]
    (is (= [8 8 nil nil] (widths definition)))
    (is (= [nil nil 8 nil] (widths with-local)))
    (is (= [nil nil nil 8] (widths with-override)))))

(deftest only-consumed-prefab-inputs-and-coordinates-reach-the-patch
  (let [patch (resolution/patch-widths [(fixture {:fog 1 :pan [2 3]})])
        prefab {:mode :replace :inputs {:position knob}}
        definition {:outputs {:fog knob :pan 0.0}
                    :blocks {[:outputs 1] {:stages [{:block :sample :coordinates [knob 0.25]}]}}}
        bits (fn [body]
               (resolution/parameter-bits patch (assoc definition :prefabs {:sample (merge prefab body)}) :width))]
    (is (= 8 (bits {:expression {:op :coordinate :axis :y}})))
    (is (= 8 (bits {:glsl "0.5 + position.y"})))
    (is (= 16 (bits {:expression {:op :input :key :position}})))
    (is (= 16 (bits {:glsl "position + position.y"})))
    (is (= 16 (bits {:glsl "position.x"})))))

(deftest nested-block-precision-follows-dry-and-wet-paths
  (let [patch (resolution/patch-widths [(fixture {:fog 1 :pan [2 3]})])
        stage {:block :lfo/sine :inputs {:phase {:op :param :key :phase}}}]
    (doseq [[kind op] [[:params :param] [:varyings :varying]]
            output-path [nil [:outputs :pan] [:outputs 1]]
            [replacement expected]
            [[stage [8 16 nil]]
             [(assoc stage :amount {:op :const :value 1}) [8 16 nil]]
             [(assoc stage :amount 0) [16 nil nil]]
             [(assoc stage :amount 0.25) [16 16 nil]]
             [(assoc stage :amount {:op :param :key :wet}) [16 16 16]]
             [(assoc stage :mode :add) [16 16 nil]]]]
      (let [bridge {:op op :key :bridge}
            definition (cond-> {:outputs {:fog knob :pan bridge}
                                :blocks {[kind :bridge] {:base knob :stages [replacement]}}}
                         output-path (assoc-in [:outputs :pan] 0.0)
                         output-path (assoc-in [:blocks output-path] {:base bridge :stages []}))]
        (is (= expected (mapv #(resolution/parameter-bits patch definition %) [:width :phase :wet]))
            (pr-str [kind output-path replacement]))))))

(deftest a-parameter-binding-uses-the-raw-input-only-inside-its-own-chain
  (let [patch (resolution/patch-widths [(fixture {:pan [1 2]})])
        stage {:block :lfo/sine :inputs {:phase 0.0}}
        definition {:outputs {:pan knob} :blocks {[:params :width] {:stages [stage]}}}
        bits #(resolution/parameter-bits patch % :width)]
    (is (nil? (bits definition)))
    (is (= 16 (bits (assoc-in definition [:blocks [:params :width] :stages 0 :mode] :add))))
    (is (= 16 (bits (assoc-in definition [:blocks [:params :width] :stages 0 :inputs :phase] knob))))
    (is (nil? (bits {:outputs {:pan {:op :varying :key :width}}
                     :blocks {[:varyings :width] {:base 0.5 :stages []}}})))))

(deftest indexed-precision-drives-one-fog-code-and-preserves-component-bounds
  (let [hazer (fixture {:fog 1})
        chain {:base knob :stages []}
        definition {:outputs [{:attribute :fog :value 0.0}] :blocks {[:outputs 0] chain}}
        bits (resolution/parameter-bits [hazer] definition :width)
        schema {:type :number :bounds [0 0.9]}
        start (/ 127.0 255)
        next (edit/edit schema start 1 {:fine? true :dmx-bits bits})
        evaluate (ir/compile-expression (:expression (blocks/plan chain)))
        capture (fn [value]
                  (let [fog (evaluate {:params {:width value}})]
                    (bytes-at (frame/resolve-frame [hazer] [(assignment :light :fog fog)]) 1 1)))]
    (is (= 8 bits))
    (is (= (+ start (/ 1.0 255)) next))
    (is (= [[127] [128]] (mapv capture [start next]))))
  (let [fixture (fixture {:pan [1 2] :tilt 3})
        definition {:outputs [{:attribute :aim :value [0 0 0]}]
                    :blocks {[:outputs 0] {:base knob :stages []}}}
        bits (resolution/parameter-bits [fixture] definition :width)
        schema {:type :vector :size 3 :bounds [-2 2]}
        tweak #(edit/edit schema % 1 {:fine? true :dmx-bits bits :component 1})]
    (is (= 16 bits))
    (is (= [0.25 (+ -1.0 (/ 4.0 65535)) 1.5] (tweak [0.25 -1.0 1.5])))
    (is (= [0.25 2 1.5] (tweak [0.25 2 1.5])))))

(deftest normalized-fine-tick-reaches-the-next-physical-code
  (doseq [attr [:pan :tilt :dimmer] bits [8 16]]
    (let [fixture (fixture {attr (if (= bits 8) 1 [1 2])})
          actual (resolution/parameter-bits [fixture] (definition attr) :width)
          max-code (if (= bits 8) 255.0 65535.0)
          start (if (= bits 8) 63 255)
          value (/ start max-code)
          schema {:type :number :bounds [0 0.9]}
          next-value (edit/edit schema value 1 {:fine? true :dmx-bits actual})
          encoded #(let [out (frame/resolve-frame [fixture] [(assignment :light attr %)])]
                     (if (= bits 8) (bytes-at out 1 1) (bytes-at out 1 1 2)))]
      (is (= bits actual))
      (is (= (if (= bits 8) [63] [0 255]) (encoded value)))
      (is (= (if (= bits 8) [64] [1 0]) (encoded next-value))))))

(deftest every-physical-fine-code-is-addressable-across-universes
  (let [buffers {1 (byte-array 512) 2 (byte-array 512)}
        channel {:coarse [1 511] :fine [2 0]}]
    (is (nil?
         (some (fn [code]
                 (frame/pack-value! buffers channel (/ code 65535.0))
                 (let [read-code (+ (* 256 (bit-and 255 (aget ^bytes (buffers 1) 511)))
                                    (bit-and 255 (aget ^bytes (buffers 2) 0)))]
                   (when-not (= code read-code) [code read-code])))
               (range 65536))))))
