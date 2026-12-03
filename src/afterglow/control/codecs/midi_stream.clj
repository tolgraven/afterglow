(ns afterglow.control.codecs.midi-stream
  "Frame complete MIDI 1.0 messages across native packet boundaries.")

(def max-message-bytes 4096)

(def empty-stream {:running nil :pending nil :remaining nil})

(defn- data-count [status]
  (cond
    (< status 0xf0) (if (#{0xc0 0xd0} (bit-and status 0xf0)) 1 2)
    (#{0xf1 0xf3} status) 1
    (= status 0xf2) 2
    :else 0))

(defn- frame-data [{:keys [pending remaining] :as state} messages byte]
  (if (= remaining 1)
    [(assoc state :pending nil :remaining nil) (conj messages (conj pending byte))]
    (do
      ;; Keep room for the terminating F7 byte.
      (when (>= (count pending) (dec max-message-bytes))
        (throw (ex-info "MIDI SysEx exceeds the bridge limit" {:reason :midi/message-limit})))
      [(assoc state :pending (conj pending byte) :remaining (some-> remaining dec)) messages])))

(defn- advance [[{:keys [running pending] :as state} messages :as result] byte]
  (cond
    (>= byte 0xf8) [state (conj messages [byte])]
    (and (= byte 0xf7) (= 0xf0 (first pending))) [empty-stream (conj messages (conj pending byte))]
    (= byte 0xf0) [(assoc empty-stream :pending [byte]) messages]
    (>= byte 0x80) (let [n (data-count byte)]
                     (if (pos? n)
                       [{:running (when (< byte 0xf0) byte) :pending [byte] :remaining n} messages]
                       [empty-stream (if (= byte 0xf7) messages (conj messages [byte]))]))
    pending (frame-data state messages byte)
    running (frame-data (assoc state :pending [running] :remaining (data-count running)) messages byte)
    :else result))

(defn feed
  "Return [next-stream messages]. `bytes` is a validated unsigned MIDI packet.
  System realtime messages never interrupt a partial message or running status."
  [stream bytes]
  (reduce advance [stream []] bytes))
