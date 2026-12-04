(ns afterglow.control.devices.core-midi
  "Owned child-process transport for the macOS MIDI 1.0 bridge."
  (:require [afterglow.control.codecs.midi-stream :as stream]
            [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.io IOException Writer]
           [java.lang ProcessBuilder$Redirect]
           [java.nio.charset StandardCharsets]
           [java.util HexFormat]
           [java.util.concurrent ArrayBlockingQueue RejectedExecutionException ThreadFactory ThreadPoolExecutor TimeUnit]))

(def ^:private deadline-ms 2500)

(def ^:private startup-deadline-ms 4000)

(def ^:private ^HexFormat hex (HexFormat/of))

(defn- failure [reason message] (ex-info message {:reason reason}))

(defn- running? [{:keys [ended ^Process process]}]
  (and (nil? @ended) (.isAlive process)))

(defn- input-listener [receive!]
  {:receive! receive!
   :parser (atom stream/empty-stream)
   :ended (atom nil)
   :dispatch (ThreadPoolExecutor. 1 1 0 TimeUnit/MILLISECONDS (ArrayBlockingQueue. 256)
                                  (reify ThreadFactory
                                    (newThread [_ operation]
                                      (doto (Thread. operation "afterglow-coremidi-input")
                                        (.setDaemon true)))))})

(defn- disarm! [{:keys [listeners]} lease {:keys [ended ^ThreadPoolExecutor dispatch]} reason]
  (when (compare-and-set! ended nil reason)
    (swap! listeners dissoc lease)
    (if (= reason :midi/closed-lease)
      ;; An ordinary close can be called from the callback itself.
      (do (.shutdown dispatch) (.clear (.getQueue dispatch)))
      (.shutdownNow dispatch))
    true))

(defn- fail-bridge! [{:keys [ended pending listeners ^Process process] :as bridge} reason]
  (when (compare-and-set! ended nil reason)
    ;; A caller that wakes from the terminal reply can immediately retry.
    (doseq [[lease input] @listeners] (disarm! bridge lease input reason))
    (when-let [{:keys [done]} @pending] (deliver done {:error reason}))
    (when (.isAlive process) (.destroyForcibly process))))

(declare close-native-lease!)

(defn- retire-overloaded! [bridge lease input]
  (when (disarm! bridge lease input :midi/input-overloaded)
    ;; The reader must keep handling replies while the native Close is pending.
    (.start (doto (Thread. (fn []
                             (try (close-native-lease! bridge lease)
                                  (catch Exception _))) ; Close failure already retires the bridge.
                           "afterglow-coremidi-retire")
              (.setDaemon true)))))

(defn- input-event! [{:keys [listeners] :as bridge} lease encoded]
  (when-let [{:keys [receive! parser ended ^ThreadPoolExecutor dispatch] :as input} (get @listeners lease)]
    (when-not (and encoded (<= 2 (count encoded) 512) (even? (count encoded)))
      (throw (failure :midi/helper-protocol "Invalid CoreMIDI event length")))
    (let [packet (mapv #(bit-and 255 %) (.parseHex hex ^String encoded))]
      (try
        (.execute dispatch
                  (fn []
                    (when (nil? @ended)
                      (try
                        (let [[next messages] (stream/feed @parser packet)]
                          (reset! parser next)
                          (doseq [message messages :while (nil? @ended)]
                            (try (receive! message) (catch Exception _))))
                        (catch Exception _ (fail-bridge! bridge :midi/stream-lost))))))
        (catch RejectedExecutionException _ (retire-overloaded! bridge lease input))))))

(defn- read-line! [{:keys [pending] :as bridge} line]
  (when (> (count line) 4096) (throw (failure :midi/helper-protocol "Oversized CoreMIDI response")))
  (let [[first-word second-word & payload] (str/split line #" ")]
    (case first-word
      "event" (input-event! bridge (parse-long second-word) (first payload))
      "retired" (let [lease (parse-long second-word)]
                  (when-not (and (pos-int? lease) (empty? payload))
                    (throw (failure :midi/helper-protocol "Invalid CoreMIDI lease retirement")))
                  (when-let [input (get @(:listeners bridge) lease)]
                    (disarm! bridge lease input :midi/endpoint-removed)))
      "loss" (fail-bridge! bridge :midi/stream-lost)
      (when-let [{:keys [id rows done]} @pending]
        (when (= id (parse-long first-word))
          (case second-word
            "port" (do (when (>= (count @rows) 1024)
                         (throw (failure :midi/helper-protocol "CoreMIDI returned too many ports")))
                       (swap! rows conj payload))
            "ok" (deliver done {:rows @rows :values payload})
            "error" (deliver done {:error (keyword "midi" (or (first payload) "helper-command-failed"))})
            (throw (failure :midi/helper-protocol "Unrecognized CoreMIDI response"))))))))

(defn- stop-child! [{:keys [^Process process ^Writer writer ^Thread reader] :as bridge}]
  (try
    (try (.close writer) (catch IOException _))
    (when-not (.waitFor process 750 TimeUnit/MILLISECONDS)
      (.destroyForcibly process)
      (when-not (.waitFor process 250 TimeUnit/MILLISECONDS)
        (throw (failure :midi/helper-timeout "The CoreMIDI bridge did not exit"))))
    (.join reader 250)
    (catch InterruptedException error
      (.destroyForcibly process)
      (.interrupt (Thread/currentThread))
      (throw error))
    (finally (fail-bridge! bridge :midi/helper-exited))))

(defn- request! [{:keys [^Writer writer gate pending counter ended] :as bridge} fields register!]
  ;; One command is in flight. Replies and MIDI callbacks are consumed on separate threads.
  (locking gate
    (let [id (swap! counter inc)
          done (promise)]
      ;; An EOF after the liveness read must be able to resolve this command.
      (reset! pending {:id id :rows (atom []) :done done})
      (try
        (when-not (running? bridge)
          (throw (failure (or @ended :midi/helper-exited) "The CoreMIDI bridge has stopped")))
        (when register! (register! id))
        (try (.write writer (str (str/join " " (cons id fields)) "\n"))
             (.flush writer)
             (catch IOException _ (fail-bridge! bridge :midi/helper-exited)))
        (let [timeout-ms (if (= "hello" (first fields)) startup-deadline-ms deadline-ms)
              reply (deref done timeout-ms ::timeout)]
          (when (= ::timeout reply)
            (fail-bridge! bridge :midi/helper-timeout)
            (throw (failure :midi/helper-timeout "The CoreMIDI bridge did not answer")))
          (when-let [error (:error reply)]
            (throw (failure error (str "CoreMIDI " (first fields) " failed (" (name error) ")"))))
          (assoc reply :id id))
        (finally (reset! pending nil))))))

(defn- launch! [executable]
  (let [^java.util.List command [executable]
        ^Process process
        (try
          (-> (ProcessBuilder. command)
              (.redirectError ProcessBuilder$Redirect/DISCARD)
              .start)
          (catch IOException _
            (throw (failure :midi/helper-unavailable "Cannot start the configured CoreMIDI bridge"))))
        state {:process process :writer (io/writer (.getOutputStream process) :encoding "UTF-8")
               :gate (Object.) :pending (atom nil) :counter (atom 0) :ended (atom nil)
               :listeners (atom {})}
        reader (doto (Thread. (fn []
                                (try
                                  (with-open [lines (io/reader (.getInputStream process) :encoding "UTF-8")]
                                    (doseq [line (line-seq lines) :while (nil? @(:ended state))]
                                      (read-line! state line)))
                                  (catch IOException _)
                                  (catch Exception _ (fail-bridge! state :midi/helper-protocol))
                                  (finally (fail-bridge! state :midi/helper-exited))))
                              "afterglow-coremidi-bridge")
                 (.setDaemon true))
        bridge (assoc state :reader reader)]
    (try
      (.start reader)
      (when-not (= ["1"] (:values (request! bridge ["hello"] nil)))
        (throw (failure :midi/helper-protocol "Incompatible CoreMIDI bridge version")))
      bridge
      (catch Throwable error
        (try (stop-child! bridge) (catch Exception cleanup (.addSuppressed error cleanup)))
        (throw error)))))

(defn- launch-ready! [executable]
  (try
    (launch! executable)
    (catch clojure.lang.ExceptionInfo error
      (if (= :midi/client-registration-rejected (:reason (ex-data error)))
        (launch! executable)
        (throw error)))))

(defn- list-ports! [bridge]
  (mapv (fn [[index direction uid label]]
          (let [index (parse-long index) uid (parse-long uid)]
            (when-not (and (nat-int? index) uid (<= 1 uid 0xffffffff)
                           (#{"input" "output"} direction) (seq label))
              (throw (failure :midi/helper-protocol "Invalid CoreMIDI port description")))
            {:index index :port-id (str "coremidi:" uid) :name (String. (.parseHex hex ^String label) StandardCharsets/UTF_8)
             :input? (= direction "input") :output? (= direction "output")}))
        (:rows (request! bridge ["list"] nil))))

(defn- endpoint [rows direction id index expected-name]
  (when (or (some? id) (some? index))
    (let [rows (filter direction rows)
          matches (cond
                    id (filter #(= id (:port-id %)) rows)
                    expected-name (filter #(= expected-name (:name %)) rows)
                    :else (throw (failure :midi/reselect-port "Select the saved MIDI endpoint again in CoreMIDI")))]
      (case (count matches)
        0 (throw (failure :midi/endpoint-changed "Selected CoreMIDI endpoint is unavailable"))
        1 (:port-id (first matches))
        (throw (failure :midi/ambiguous-port "Multiple CoreMIDI ports have the saved name. Select one again"))))))

(defn- wire-message [bytes]
  (let [bytes (vec (take (inc stream/max-message-bytes) bytes))]
    (when-not (and (<= 1 (count bytes) stream/max-message-bytes)
                   (every? #(and (integer? %) (<= 0 % 255)) bytes)
                   (= [bytes] (second (stream/feed stream/empty-stream bytes))))
      (throw (failure :midi/invalid-message "CoreMIDI requires one complete MIDI message")))
    (.formatHex hex (byte-array (map unchecked-byte bytes)))))

(defn- close-native-lease! [bridge lease]
  (when (running? bridge)
    (let [interrupted? (Thread/interrupted)]
      (try
        ;; The helper handles requests in order, even if the caller stopped
        ;; waiting for the open reply. Close by that request's lease ID.
        (request! bridge ["close" lease] nil)
        (catch Exception error
          (when-not (= :midi/closed-lease (:reason (ex-data error)))
            (fail-bridge! bridge :midi/lease-close-failed)
            (throw error)))
        (finally
          (when interrupted? (.interrupt (Thread/currentThread))))))))

(defn- retire-lease! [bridge lease input]
  (when (and (disarm! bridge lease input :midi/closed-lease) (some? lease))
    (close-native-lease! bridge lease)))

(defn- observe-connection! [{:keys [listener]} invalidate!]
  (let [ended (:ended listener)
        key (Object.)]
    (add-watch ended key
               (fn [_ _ before after]
                 (when (not= before after)
                   (try (invalidate!) (catch Exception _)))))
    #(remove-watch ended key)))

(defn- transport [acquire! {:keys [input-port-id output-port-id input-index output-index
                                  expected-input-name expected-output-name batch-size batch-pause-ms]
                           :or {batch-size 10 batch-pause-ms 5}}]
  (when-not (and (some some? [input-port-id input-index output-port-id output-index])
                 (every? #(or (nil? %) (nat-int? %)) [input-index output-index])
                 (every? #(or (nil? %) (and (string? %) (re-matches #"coremidi:[1-9][0-9]{0,9}" %)))
                         [input-port-id output-port-id])
                 (pos-int? batch-size) (nat-int? batch-pause-ms) (<= batch-pause-ms 100))
    (throw (failure :midi/invalid-selection "Select a CoreMIDI input or output and valid batch options")))
  {:open! (fn [receive!]
            (let [bridge (acquire!)
                  rows (list-ports! bridge)
                  input (endpoint rows :input? input-port-id input-index expected-input-name)
                  output (endpoint rows :output? output-port-id output-index expected-output-name)
                  wire-uid #(if % (subs % (count "coremidi:")) 0)
                  resolved (cond-> {} input (assoc :input-port-id input) output (assoc :output-port-id output))
                  listener (input-listener receive!)
                  id (volatile! nil)]
              (try
                (request! bridge ["open" (wire-uid input) (wire-uid output)]
                          (fn [lease]
                            (vreset! id lease)
                            (swap! (:listeners bridge) assoc lease listener)
                            (when-let [reason @(:ended bridge)]
                              (disarm! bridge lease listener reason))))
                {:bridge bridge :lease @id :listener listener :output? (some? output) :resolved-ports resolved}
                (catch InterruptedException error
                  (try (retire-lease! bridge @id listener)
                       (catch Exception cleanup (.addSuppressed error cleanup)))
                  (throw error))
                (catch Exception error
                  (disarm! bridge @id listener :midi/closed-lease)
                  (throw error)))))
   :connection-status (fn [{:keys [bridge listener]}]
                        (if-let [reason (or @(:ended listener) @(:ended bridge))]
                          {:state :disconnected :reason reason}
                          {:state :connected}))
   :observe-connection! observe-connection!
   :send! (fn [{:keys [bridge lease output?]} messages]
            (when-not output? (throw (failure :midi/no-output "No CoreMIDI output is configured")))
            (when-not (contains? @(:listeners bridge) lease)
              (throw (failure :midi/closed-lease "The CoreMIDI lease has stopped")))
            (doseq [[index message] (map-indexed vector messages)]
              (request! bridge ["send" lease (wire-message message)] nil)
              (when (and (pos? batch-pause-ms) (zero? (mod (inc index) batch-size)) (< (inc index) (count messages)))
                (Thread/sleep (long batch-pause-ms)))))
   :close! (fn [{:keys [bridge lease listener]}] (retire-lease! bridge lease listener))})

(defn provider
  "Own a lazily launched macOS MIDI bridge. Explicit port listing or opening
  can start it. A stopped child invalidates its leases and is replaced on a
  later explicit acquisition. Close the provider with the host's other IO."
  [executable]
  (when-not (and (string? executable) (not (str/blank? executable)))
    (throw (failure :midi/invalid-helper "Set the CoreMIDI bridge executable path")))
  (let [owner (atom {:closed? false :bridge nil})
        acquire! (fn []
                   (locking owner
                     (let [{:keys [closed? bridge]} @owner]
                       (when closed? (throw (failure :midi/closed-provider "The CoreMIDI provider is closed")))
                       (if (and bridge (running? bridge)) bridge
                           (do (when bridge (stop-child! bridge))
                               (try
                                 (let [next (launch-ready! executable)]
                                   (swap! owner assoc :bridge next :startup-failure nil)
                                   next)
                                 (catch clojure.lang.ExceptionInfo error
                                   (swap! owner assoc :bridge nil :startup-failure (:reason (ex-data error)))
                                   (throw error))))))))]
    {:list-ports! #(list-ports! (acquire!))
     :transport #(transport acquire! %)
     :status (fn [] (let [{:keys [closed? bridge startup-failure]} @owner]
                (cond closed? {:state :closed}
                      startup-failure {:state :failed :reason startup-failure}
                      (nil? bridge) {:state :idle}
                      (running? bridge) {:state :running :leases (count @(:listeners bridge))}
                      :else {:state :failed :reason (or @(:ended bridge) :midi/helper-exited)})))
     :stats! (fn [] (if-let [bridge (:bridge @owner)]
                     (let [[leases drops] (:values (request! bridge ["stats"] nil))]
                       {:native-leases (parse-long leases) :native-drops (parse-long drops)})
                     {:native-leases 0 :native-drops 0}))
     :close! (fn []
               (let [[{:keys [bridge]}] (locking owner (reset-vals! owner {:closed? true :bridge nil}))]
                 (when bridge (stop-child! bridge))))}))

(defn clock-transport
  "Adapt a byte transport to the synchronization manager's MIDI event boundary.
  The show clock times receipt just as it does for the JVM MIDI transport."
  [factory config clock-ms]
  (let [{:keys [open!] :as transport} (factory config)]
    (assoc transport :open! (fn [receive!]
                              (open! (fn [bytes]
                                       (receive! {:type :midi/message :source-id (:source-id config)
                                                  :time-ms (clock-ms) :device-timestamp-us -1 :bytes bytes})))))))
