(ns afterglow.output.sacn-test
  (:require [clojure.test :refer [deftest is testing]]
            [afterglow.output.sacn :as sacn])
  (:import [java.net DatagramPacket DatagramSocket InetAddress SocketTimeoutException]
           [java.util UUID]))

(defn- unsigned [buffer] (mapv #(bit-and 255 %) buffer))

(def ^:private cid (UUID/fromString "0123abcd-4567-89ef-0123-456789abcdef"))

(def ^:private identity-map {:cid (sacn/cid-bytes cid) :source-name (.getBytes "Tolglow" "UTF-8") :priority 100})

(defn- reference-packet
  "Hand-built E1.31-2018 data packet (section 4, table 4-1)."
  [universe sequence options slots]
  (let [n (count slots) total (+ 126 n)
        u16 (fn [v] [(bit-shift-right v 8) (bit-and v 255)])
        fl (fn [start] (u16 (bit-or 0x7000 (- total start))))]
    (vec (concat [0x00 0x10 0x00 0x00]
                 [0x41 0x53 0x43 0x2d 0x45 0x31 0x2e 0x31 0x37 0x00 0x00 0x00]
                 (fl 16) [0 0 0 4]
                 [0x01 0x23 0xab 0xcd 0x45 0x67 0x89 0xef 0x01 0x23 0x45 0x67 0x89 0xab 0xcd 0xef]
                 (fl 38) [0 0 0 2]
                 (take 64 (concat (map int "Tolglow") (repeat 0)))
                 [100] [0 0] [sequence] [options] (u16 universe)
                 (fl 115) [0x02 0xa1] [0 0] [0 1] (u16 (inc n)) [0]
                 slots))))

(deftest data-packet-matches-the-e131-layout-at-boundaries
  (doseq [[universe sequence slots] [[1 0 [255]] [256 1 [0 255 7]] [63999 255 (vec (repeat 512 0))]]]
    (is (= (reference-packet universe sequence 0 slots)
           (unsigned (sacn/data-packet identity-map universe sequence 0 slots)))
        (str "universe " universe)))
  (is (= (reference-packet 7 9 0x40 [1 2])
         (unsigned (sacn/data-packet identity-map 7 9 0x40 (byte-array [1 2])))) "stream-terminated option and byte-array input"))

(deftest invalid-packet-inputs-are-refused
  (doseq [[universe sequence options values] [[0 0 0 [0]] [64000 0 0 [0]] [1.0 0 0 [0]] [1 256 0 [0]] [1 -1 0 [0]]
                                              [1 0 256 [0]] [1 0 0 []] [1 0 0 (byte-array 513)] [1 0 0 [256]] [1 0 0 [0.5]]]]
    (is (thrown? clojure.lang.ExceptionInfo (sacn/data-packet identity-map universe sequence options values))))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/data-packet (assoc identity-map :priority 201) 1 0 0 [0])))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/open-sacn! {:source-name (apply str (repeat 64 "x"))})))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/open-sacn! {:priority 201})))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/open-sacn! {:cid "not-a-uuid"})))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/open-sacn! {:interface :eth0})))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/open-sacn! {:interface "no-such-interface-0"})))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/data-packet {:priority 100} 1 0 0 [0])) "missing cid is an ex-info")
  (is (thrown? clojure.lang.ExceptionInfo (sacn/multicast-address 0)))
  (is (thrown? clojure.lang.ExceptionInfo (sacn/multicast-address 64000))))

(deftest packet-does-not-alias-its-input
  (let [source (byte-array [1 2 3]) packet (sacn/data-packet identity-map 1 0 0 source)]
    (aset-byte source 0 (byte 99))
    (is (= 1 (aget ^bytes packet 126)))))

(deftest multicast-groups-follow-the-universe
  (is (= "239.255.0.1" (.getHostAddress (sacn/multicast-address 1))))
  (is (= "239.255.249.255" (.getHostAddress (sacn/multicast-address 63999)))))

(deftest unicast-loopback-sequences-per-universe-and-terminates-on-close
  (with-open [receiver (doto (DatagramSocket. 0 (InetAddress/getLoopbackAddress)) (.setSoTimeout 2000))]
    (let [sink (sacn/open-sacn! {:host "127.0.0.1" :port (.getLocalPort receiver) :cid cid :source-name "Tolglow" :priority 150})
          receive (fn [] (let [p (DatagramPacket. (byte-array 700) 700)]
                           (.receive receiver p)
                           (unsigned (take (.getLength p) (.getData p)))))
          header (fn [packet] {:universe (+ (* 256 (nth packet 113)) (nth packet 114)) :sequence (nth packet 111)
                               :options (nth packet 112) :priority (nth packet 108) :slots (subvec packet 126)})]
      ((:send! sink) {2 (byte-array [5 6]) 1 (byte-array [1 2 3])} 1)
      ((:send! sink) {1 (byte-array [4 4 4])} 1)
      (is (= [{:universe 1 :sequence 0 :options 0 :priority 150 :slots [1 2 3]}
              {:universe 2 :sequence 0 :options 0 :priority 150 :slots [5 6]}
              {:universe 1 :sequence 1 :options 0 :priority 150 :slots [4 4 4]}]
             (mapv header (repeatedly 3 receive)))
          "universes go out in order and each keeps its own sequence, even when the frame number repeats")
      (testing "an invalid universe refuses the whole frame before anything is sent"
        (is (thrown? clojure.lang.ExceptionInfo ((:send! sink) {1 (byte-array [1]) 64000 (byte-array [1])} 2)))
        (is (thrown? clojure.lang.ExceptionInfo ((:send! sink) [[1 (byte-array [1])] [1 (byte-array [2])]] 2)) "a frame must be a map")
        (is (thrown? SocketTimeoutException (.setSoTimeout receiver 200) (receive))))
      (.setSoTimeout receiver 2000)
      ((:close! sink))
      ((:close! sink))
      (is (= [[1 2 0x40 [0 0 0]] [2 1 0x40 [0 0]]
              [1 3 0x40 [0 0 0]] [2 2 0x40 [0 0]]
              [1 4 0x40 [0 0 0]] [2 3 0x40 [0 0]]]
             (mapv (comp (juxt :universe :sequence :options :slots) header) (repeatedly 6 receive)))
          "close sends stream-terminated three times per universe, once")
      (is (thrown? SocketTimeoutException (.setSoTimeout receiver 200) (receive)))
      (is (thrown? clojure.lang.ExceptionInfo ((:send! sink) {1 (byte-array [1])} 3))))))
