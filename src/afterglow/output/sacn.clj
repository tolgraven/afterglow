(ns afterglow.output.sacn
  "Direct sACN (ANSI E1.31-2018) output. Opening a sink owns its UDP socket and
  the per-universe sequence numbers."
  (:import [java.net DatagramPacket DatagramSocket InetAddress MulticastSocket NetworkInterface]
           [java.nio ByteBuffer]
           [java.nio.charset StandardCharsets]
           [java.util UUID]))

(def default-port 5568)

(def ^:private byte-array-class (class (byte-array 0)))

(def ^:private acn-packet-identifier [0x41 0x53 0x43 0x2d 0x45 0x31 0x2e 0x31 0x37 0 0 0])

(def ^:private stream-terminated 0x40)

(defn- put-u16! [^bytes packet index value]
  (aset-byte packet index (unchecked-byte (bit-shift-right value 8)))
  (aset-byte packet (inc index) (unchecked-byte (bit-and value 255))))

(defn- put-u32! [^bytes packet index value]
  (put-u16! packet index (bit-shift-right value 16))
  (put-u16! packet (+ 2 index) (bit-and value 0xffff)))

(defn- flags-and-length [packet-length layer-start]
  (bit-or 0x7000 (- packet-length layer-start)))

(defn cid-bytes
  "The 16-byte component identifier for a UUID."
  ^bytes [^UUID cid]
  (.array (doto (ByteBuffer/allocate 16)
            (.putLong (.getMostSignificantBits cid))
            (.putLong (.getLeastSignificantBits cid)))))

(defn- source-name-bytes ^bytes [source-name]
  (let [encoded (.getBytes ^String source-name StandardCharsets/UTF_8)]
    (when (> (alength encoded) 63)
      (throw (ex-info "sACN source name must fit 63 UTF-8 bytes" {:source-name source-name})))
    encoded))

(defn data-packet
  "Encode an owned E1.31 data packet. universe is 1..63999, priority 0..200,
  sequence 0..255, options a byte of option flags and values 1..512 DMX slots
  (a byte-array or a collection of -128..255). cid is 16 bytes; source-name
  bytes are at most 63. The packet never aliases its input."
  ^bytes [{:keys [^bytes cid ^bytes source-name priority] :or {priority 100}} universe sequence-number options values]
  (let [bytes? (instance? byte-array-class values)
        n (if bytes? (alength ^bytes values) (count values))]
    (when-not (and (instance? byte-array-class cid) (= 16 (alength cid))
                   (instance? byte-array-class source-name) (<= (alength source-name) 63))
      (throw (ex-info "sACN needs a 16-byte cid and a source name of at most 63 bytes" {})))
    (when-not (and (integer? universe) (<= 1 universe 63999)
                   (integer? sequence-number) (<= 0 sequence-number 255)
                   (integer? priority) (<= 0 priority 200)
                   (integer? options) (<= 0 options 255)
                   (<= 1 n 512))
      (throw (ex-info "sACN needs universe 1..63999, sequence 0..255, priority 0..200, options 0..255 and 1..512 slots"
                      {:universe universe :sequence sequence-number :priority priority :options options :slots n})))
    (let [length (+ 126 n)
          packet (byte-array length)]
      ;; Root layer
      (put-u16! packet 0 0x0010)
      (put-u16! packet 2 0x0000)
      (dotimes [index 12] (aset-byte packet (+ 4 index) (unchecked-byte (nth acn-packet-identifier index))))
      (put-u16! packet 16 (flags-and-length length 16))
      (put-u32! packet 18 0x00000004)
      (System/arraycopy cid 0 packet 22 16)
      ;; Framing layer
      (put-u16! packet 38 (flags-and-length length 38))
      (put-u32! packet 40 0x00000002)
      (System/arraycopy source-name 0 packet 44 (alength source-name))
      (aset-byte packet 108 (unchecked-byte priority))
      (put-u16! packet 109 0)
      (aset-byte packet 111 (unchecked-byte sequence-number))
      (aset-byte packet 112 (unchecked-byte options))
      (put-u16! packet 113 universe)
      ;; DMP layer
      (put-u16! packet 115 (flags-and-length length 115))
      (aset-byte packet 117 (byte 0x02))
      (aset-byte packet 118 (unchecked-byte 0xa1))
      (put-u16! packet 119 0x0000)
      (put-u16! packet 121 0x0001)
      (put-u16! packet 123 (inc n))
      (aset-byte packet 125 (byte 0))
      (if bytes?
        (System/arraycopy values 0 packet 126 n)
        (doseq [[index value] (map-indexed vector values)]
          (when-not (and (integer? value) (<= -128 value 255))
            (throw (ex-info "Invalid DMX byte" {:index index :value value})))
          (aset-byte packet (+ index 126) (unchecked-byte value))))
      packet)))

(defn multicast-address
  "The E1.31 multicast group for a universe: 239.255.hi.lo."
  ^InetAddress [universe]
  (when-not (and (integer? universe) (<= 1 universe 63999))
    (throw (ex-info "sACN universe must be 1..63999" {:universe universe})))
  (InetAddress/getByAddress (byte-array (map unchecked-byte [239 255 (bit-shift-right universe 8) (bit-and universe 255)]))))

(defn- open-socket ^DatagramSocket [interface ttl]
  (if (or interface ttl)
    (let [network-interface (when interface
                              (or (NetworkInterface/getByName ^String interface)
                                  (throw (ex-info "Unknown network interface" {:interface interface}))))
          socket (MulticastSocket.)]
      (try
        (when network-interface (.setNetworkInterface socket network-interface))
        (when ttl (.setTimeToLive socket (int ttl)))
        socket
        (catch Throwable error (.close socket) (throw error))))
    (DatagramSocket.)))

(defn open-sacn!
  "Open a direct sACN sink. Without :host each universe goes to its multicast
  group; with :host every universe is unicast there. Options: :port (5568),
  :priority (0..200, default 100), :source-name (default \"Afterglow\"), :cid (a
  UUID; give a stable one so receivers recognise this source across restarts),
  :interface (network interface name for multicast) and :ttl (multicast hops).
  Close sends the stream-terminated option three times for each universe that
  was sent, then closes the socket."
  [{:keys [host port priority source-name cid interface ttl]
    :or {port default-port priority 100 source-name "Afterglow"}}]
  (when-not (and (or (nil? host) (and (string? host) (seq host)))
                 (integer? port) (<= 1 port 65535)
                 (integer? priority) (<= 0 priority 200)
                 (string? source-name)
                 (or (nil? cid) (instance? UUID cid))
                 (or (nil? interface) (and (string? interface) (seq interface)))
                 (or (nil? ttl) (and (integer? ttl) (<= 0 ttl 255))))
    (throw (ex-info "sACN needs an optional host, port 1..65535, priority 0..200, a source name, a UUID cid, an interface name and ttl 0..255" {})))
  (let [identity {:cid (cid-bytes (or cid (UUID/randomUUID)))
                  :source-name (source-name-bytes source-name)
                  :priority priority}
        unicast (when host (InetAddress/getByName host))
        socket (open-socket interface ttl)
        sequences (volatile! {})
        last-sizes (volatile! {})
        closed (volatile! false)
        destination (fn [universe] (or unicast (multicast-address universe)))
        send-one! (fn [universe ^bytes bytes]
                    (.send socket (DatagramPacket. bytes (alength bytes) ^InetAddress (destination universe) (int port))))
        emit! (fn [packets] (doseq [[universe bytes] packets] (send-one! universe bytes)))
        next-sequence (fn [universe] (bit-and (inc (get @sequences universe -1)) 255))]
    {:send! (fn [universes _frame-number]
              (locking socket
                (when @closed (throw (ex-info "sACN sink is closed" {})))
                (when-not (map? universes)
                  (throw (ex-info "sACN frame must map universe IDs to DMX buffers" {})))
                ;; Validate and detach the entire frame before emitting its first universe.
                (let [ordered (sort-by key universes)
                      packets (mapv (fn [[universe data]]
                                      [universe (data-packet identity universe (next-sequence universe) 0 data)])
                                    ordered)]
                  (doseq [[universe ^bytes bytes] packets]
                    (vswap! sequences assoc universe (bit-and (aget bytes 111) 255))
                    (vswap! last-sizes assoc universe (- (alength bytes) 126)))
                  (emit! packets))))
     :close! (fn []
               (locking socket
                 (when-not @closed
                   (vreset! closed true)
                   ;; Keep terminating the other universes if one send fails.
                   (let [error (reduce (fn [error [universe size]]
                                         (let [s (next-sequence universe)]
                                           (vswap! sequences assoc universe s)
                                           (try (send-one! universe (data-packet identity universe s stream-terminated (byte-array size)))
                                                error
                                                (catch Exception failure
                                                  (if error (doto ^Throwable error (.addSuppressed failure)) failure)))))
                                       nil (apply concat (repeat 3 (sort-by key @last-sizes))))]
                     (.close socket)
                     (when error (throw error))))))
     :description (cond-> {:type :sacn :port port :priority priority :source-name source-name}
                    host (assoc :host host)
                    (not host) (assoc :multicast true))}))
