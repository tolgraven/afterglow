(ns afterglow.control.devices.transports
  "Optional real transports, acquired only through returned open! functions.
  Java MIDI uses explicit ports; OSC and Wayang are loaded lazily on acquisition."
  (:require [afterglow.control.params :as params]
            [afterglow.control.resolution :as resolution]
            [clojure.string :as str])
  (:import [javax.sound.midi MidiSystem MidiDevice MidiMessage Receiver ShortMessage SysexMessage]
           [java.awt Color Font FontMetrics Graphics2D RenderingHints]
           [java.awt.geom Path2D$Double]
           [java.awt.image BufferedImage]
           [java.math BigDecimal RoundingMode]
           [java.util Locale]
           [java.util.concurrent Callable ExecutionException Executors FutureTask ThreadFactory TimeUnit TimeoutException]))

(defn scheduler
  "Return an explicit session scheduler factory. Each acquisition owns one daemon
  worker and returns cancellation; no executor exists until the factory is called."
  [interval-ms]
  (when-not (and (integer? interval-ms) (<= 10 interval-ms 10000))
    (throw (ex-info "UI refresh interval must be between 10 and 10000 milliseconds" {})))
  (fn [refresh!]
    (let [executor (Executors/newSingleThreadScheduledExecutor
                    (reify ThreadFactory
                      (newThread [_ task] (doto (Thread. task "afterglow-device-feedback") (.setDaemon true)))))
          task (.scheduleWithFixedDelay executor
                 ^Runnable (fn [] (try (refresh!) (catch Exception _)))
                 (long interval-ms) (long interval-ms) TimeUnit/MILLISECONDS)]
      (fn [] (.cancel task false) (.shutdown executor)))))

(defn next-deadline-ns
  "The first deadline after now-ns on the grid deadline-ns + k × period-ns.
  A late run skips the deadlines it missed instead of running back to back."
  [deadline-ns period-ns now-ns]
  (let [next (+ deadline-ns period-ns)]
    (if (> next now-ns)
      next
      (+ deadline-ns (* period-ns (inc (quot (- now-ns deadline-ns) period-ns)))))))

(defn deadline-scheduler
  "Like scheduler, but each run starts on a fixed grid of rate-hz deadlines, so
  the time a run takes does not lower the rate. A run that overruns its period
  skips the missed deadlines. Each acquisition owns one daemon worker."
  [rate-hz]
  (when-not (and (number? rate-hz) (<= 1 rate-hz 240))
    (throw (ex-info "Deadline refresh rate must be between 1 and 240 Hz" {:rate-hz rate-hz})))
  (fn [refresh!]
    (let [period (long (Math/round (/ 1e9 (double rate-hz))))
          executor (Executors/newSingleThreadScheduledExecutor
                    (reify ThreadFactory
                      (newThread [_ task] (doto (Thread. task "afterglow-device-deadline") (.setDaemon true)))))
          running (atom true) pending (atom nil)
          arm! (fn arm! [deadline]
                 (when @running
                   (reset! pending
                           (.schedule executor
                                      ;; Cancel can land between schedule and reset!, missing
                                      ;; this run in pending, so each run checks again.
                                      ^Runnable (fn []
                                                  (when @running
                                                    (try (refresh!) (catch Exception _))
                                                    (arm! (next-deadline-ns deadline period (System/nanoTime)))))
                                      (max 0 (- deadline (System/nanoTime))) TimeUnit/NANOSECONDS))))]
      (arm! (+ (System/nanoTime) period))
      ;; A run already in progress finishes; it cannot re-arm after this.
      (fn [] (reset! running false)
        (some-> ^java.util.concurrent.Future @pending (.cancel false))
        (.shutdown executor)))))

(defn- enumerate-midi-ports
  []
  (mapv (fn [index info]
          (let [device (MidiSystem/getMidiDevice info)]
            {:index index :name (.getName info) :description (.getDescription info)
             :vendor (.getVendor info) :version (.getVersion info)
             :input? (not (zero? (.getMaxTransmitters device)))
             :output? (not (zero? (.getMaxReceivers device)))}))
        (range) (MidiSystem/getMidiDeviceInfo)))

(defn- port-scanner [enumerate! wait-ms]
  (let [active (atom nil)
        scan (fn []
               (let [task (FutureTask. ^Callable enumerate!)
                     thread (doto (Thread. task "afterglow-midi-discovery") (.setDaemon true))]
                 (.start thread)
                 (reset! active task)))]
    (fn []
      (let [^FutureTask task (locking active (or @active (scan)))]
        (try
          (let [ports (.get task (long wait-ms) TimeUnit/MILLISECONDS)]
            (compare-and-set! active task nil)
            ports)
          (catch ExecutionException error
            (compare-and-set! active task nil)
            (throw (.getCause error)))
          (catch TimeoutException error
            ;; Native drivers may ignore interruption. A retry joins the same scan.
            (throw (ex-info "MIDI device discovery is still running. Refresh devices to check again."
                            {:reason :midi/discovery-pending} error))))))))

;; The native MIDI system belongs to the process. A namespace reload may update
;; enumeration, but must join a provider call that is already in progress.
(defonce ^:private scan-midi-ports (port-scanner #'enumerate-midi-ports 1500))

(defn midi-ports
  "List current JVM MIDI ports without opening devices. Concurrent callers share one
  daemon scan. A slow driver returns a retryable discovery-pending error in 1.5 s.
  Refreshing can collect its result even if the original caller timed out."
  []
  (scan-midi-ports))

(defn- midi-message [data]
  (let [bytes (mapv #(do (when-not (and (integer? %) (<= 0 % 255))
                          (throw (ex-info "MIDI bytes must be unsigned integers" {:value %}))) %) data)]
    (when-not (seq bytes) (throw (ex-info "Empty MIDI message" {})))
    (if (= 0xf0 (first bytes))
      (doto (SysexMessage.) (.setMessage (byte-array (map unchecked-byte bytes)) (count bytes)))
      (let [[status a b] bytes]
        (when-not (<= 1 (count bytes) 3) (throw (ex-info "Invalid short MIDI message length" {})))
        (doto (ShortMessage.) (.setMessage status (or a 0) (or b 0)))))))

(defn midi-transport
  "Create a transport for explicitly selected indices from midi-ports. Optional
  expected names detect changed OS enumeration. Existing open devices remain
  open; only this transport's transmitter/receiver and owned devices are closed.
  batch-pause-ms limits long palette restoration bursts; ordinary LED updates
  are additionally acknowledged in the Push 2 profile."
  [{:keys [input-index output-index expected-input-name expected-output-name batch-size batch-pause-ms]
    :or {batch-size 10 batch-pause-ms 5}}]
  (when-not (and (every? #(and (integer? %) (<= 0 %)) [input-index output-index])
                 (integer? batch-size) (pos? batch-size)
                 (integer? batch-pause-ms) (<= 0 batch-pause-ms 100))
    (throw (ex-info "Explicit input/output indices and valid batch options are required" {})))
  {:open!
   (fn [receive!]
     (let [infos (vec (MidiSystem/getMidiDeviceInfo))
           input-info (get infos input-index)
           output-info (get infos output-index)
           _ (when-not (and input-info output-info)
               (throw (ex-info "Selected MIDI port no longer exists" {})))
           _ (doseq [[info expected] [[input-info expected-input-name] [output-info expected-output-name]]]
               (when (and expected (not= expected (.getName info)))
                 (throw (ex-info "MIDI port name changed; reselect the intended port" {:expected expected :actual (.getName info)}))))
           input (MidiSystem/getMidiDevice input-info)
           output (if (= input-index output-index) input (MidiSystem/getMidiDevice output-info))
           owned (atom []) resources (atom {})]
       (try
         (doseq [^MidiDevice device (distinct [input output])]
           (when-not (.isOpen device) (.open device) (swap! owned conj device)))
         (let [receiver (.getReceiver ^MidiDevice output)]
           (swap! resources assoc :receiver receiver))
         (let [transmitter (.getTransmitter ^MidiDevice input)]
           (swap! resources assoc :transmitter transmitter)
           (.setReceiver transmitter
             (reify Receiver
               (send [_ message _timestamp]
                 (receive! (mapv #(bit-and 0xff %) (take (.getLength ^MidiMessage message) (.getMessage ^MidiMessage message)))))
               (close [_] nil))))
         (assoc @resources :owned-devices @owned)
         (catch Exception error
           (doseq [resource (vals @resources)] (try (.close ^java.lang.AutoCloseable resource) (catch Exception _)))
           (doseq [^MidiDevice device @owned] (try (.close device) (catch Exception _)))
           (throw error)))))
   :send!
   (fn [{:keys [receiver]} messages]
     (doseq [[index message] (map-indexed vector messages)]
       (.send ^Receiver receiver (midi-message message) -1)
       (when (and (pos? batch-pause-ms) (zero? (mod (inc index) batch-size)) (< (inc index) (count messages)))
         (Thread/sleep batch-pause-ms))))
   :close!
   (fn [{:keys [transmitter receiver owned-devices]}]
     (doseq [resource [transmitter receiver]]
       (when resource (try (.close ^java.lang.AutoCloseable resource) (catch Exception _))))
     (doseq [^MidiDevice device owned-devices] (.close device)))})

(defn osc-transport
  "Open an OSC command listener without advertising it over Zeroconf. :port-in
  (or :port) may be zero. Optional :address and :port-out configure feedback."
  [{:keys [port port-in port-out address bind-host] :or {address "127.0.0.1"}}]
  (let [port (or port-in port)]
    (when-not (and (integer? port) (<= 0 port 65535)
                   (or (nil? port-out) (and (integer? port-out) (<= 1 port-out 65535))))
      (throw (ex-info "Invalid OSC input or output port" {})))
    {:open!
     (fn [receive!]
       (let [new-peer (requiring-resolve 'overtone.osc/osc-peer)
             listen! (requiring-resolve 'overtone.osc/osc-listen)
             close! (requiring-resolve 'overtone.osc/osc-close)
             send! (requiring-resolve 'overtone.osc/osc-send)
             destination (when port-out (java.net.InetSocketAddress. ^String address (int port-out)))
             local (if bind-host (java.net.InetSocketAddress. ^String bind-host (int port))
                       (java.net.InetSocketAddress. (int port)))
             peer (cond-> (new-peer true true) destination (assoc :addr (ref destination)))
             socket (.socket ^java.nio.channels.DatagramChannel (:chan peer))]
         (try
           ;; osc-server requires a service name. A bound generic peer uses the
           ;; same bundle-aware decoder without registering a discovery service.
           (listen! peer #(receive! {:path (:path %) :args (vec (:args %))}) ::controller)
           (.bind socket local)
           {:port (.getLocalPort socket) :peer peer :close! close!
            :feedback! (when destination (fn [path args] (apply send! peer path args)))}
           (catch Throwable failure
             ;; The library listener waits for a successful bind before reading.
             (when-not (.isBound socket) (.interrupt ^Thread (:listen-thread peer)))
             (close! peer)
             (throw failure)))))
     :send! (fn [handle messages]
              (when-let [feedback! (:feedback! handle)]
                (doseq [{:keys [path args]} messages] (feedback! path args))))
     :close! (fn [{:keys [peer close!]}] (close! peer))}))

(defn- parameter-value-label [^FontMetrics metrics value available-width]
  (let [text (str value)
        fits? #(<= (.stringWidth metrics ^String %) available-width)]
    (if-not (params/finite-number? value)
      (subs text 0 (min 12 (count text)))
      (let [^BigDecimal number (bigdec (if (ratio? value) (double value) value))
            significant-digits 6]
        (if (and (fits? text) (or (integer? value) (ratio? value)
                                 (<= (.precision number) significant-digits)))
          text
          (or (some (fn [digits]
                      (let [label (String/format Locale/ROOT (str "%." digits "g") (object-array [number]))
                            [mantissa exponent] (str/split label #"e" 2)
                            mantissa (if (str/includes? mantissa ".")
                                       (str/replace mantissa #"\.?0+$" "")
                                       mantissa)
                            label (if exponent (str mantissa "e" exponent) mantissa)]
                        (if (fits? label)
                          label
                          (when exponent
                            (let [shorter (str mantissa "e" (Long/parseLong exponent))]
                              (when (fits? shorter) shorter))))))
                    (range significant-digits 0 -1))
              (when (fits? "…") "…")
              ""))))))

(defn- channel-value-label [{:keys [dmx-bits bounds]} value]
  (when (and (params/finite-number? value) (not (integer? value)))
    (let [[low high] bounds
          bounds (if (and (params/finite-number? low) (params/finite-number? high) (< low high))
                   ;; The authored interval may be wider than a signed long.
                   (if (and (integer? low) (integer? high)) [(bigint low) (bigint high)] bounds)
                   [0 1])]
      (when-let [step (resolution/fine-step dmx-bits bounds)]
        (when (and (params/finite-number? step) (pos? step))
          (let [places (int (max 0 (Math/ceil (- (Math/log10 step)))))]
            (when (<= places 15)
              (let [^BigDecimal number (bigdec (if (ratio? value) (double value) value))]
                (.toPlainString (.stripTrailingZeros (.setScale number places RoundingMode/HALF_UP)))))))))))

(defn- fitted-value-label [^FontMetrics metrics schema value width]
  (or (when-let [text (channel-value-label schema value)]
        (when (<= (.stringWidth metrics text) width) text))
      (parameter-value-label metrics value width)))

(defn- shown-value [{:keys [value effective-value]}]
  (if (some? effective-value) effective-value value))

(defn- parameter-readout [^FontMetrics metrics {:keys [schema component] :as parameter} available-width]
  (let [shown (shown-value parameter)
        fits? #(<= (.stringWidth metrics ^String %) available-width)
        label #(fitted-value-label metrics schema % available-width)
        choice (when (sequential? (:choices schema))
                 (some #(when (= shown (:value %)) (:label %)) (:choices schema)))]
    (cond
      (and (string? choice) (fits? choice)) choice
      (and (#{:vector :range} (:type schema)) (sequential? shown))
      (let [components (vec (take 9 shown))
            text (str/join (if (= :range (:type schema)) "…" " · ") (map label components))]
        (if (and (<= (count components) 8) (fits? text))
          text
          (label (nth shown (or component 0) nil))))
      :else (label shown))))

(defn- color-readouts [^FontMetrics metrics schema values width]
  (let [schema (assoc schema :bounds [0.0 1.0])]
    (mapv (fn [^String channel value]
            (let [prefix (str channel " ")
                  available (- width (.stringWidth metrics prefix))
                  text (channel-value-label schema value)]
              (cond
                (and text (<= (.stringWidth metrics text) available)) (str prefix text)
                (and text (<= (.stringWidth metrics "…") available)) (str prefix "…")
                (and (nil? text) (pos? available)) (str prefix (parameter-value-label metrics value available))
                (<= (.stringWidth metrics channel) width) channel
                :else "")))
          ["R" "G" "B" "W"] (take 4 values))))

(defn- draw-color-readouts! [^Graphics2D graphics schema values x width]
  (let [font (.getFont graphics)]
    (try
      (.setFont graphics (.deriveFont font (float 11)))
      (doseq [[index text] (map-indexed vector (color-readouts (.getFontMetrics graphics) schema values width))]
        (.drawString graphics ^String text x (+ 100 (* index 10))))
      (finally (.setFont graphics font)))))

(defn- draw-waveform! [^Graphics2D graphics {:keys [source-state preview-status preview-samples]} x width]
  (when (and (contains? #{nil :active} source-state)
             (= :ready preview-status)
             (sequential? preview-samples)
             (pos? width))
    (let [samples (mapv #(if (map? %) (:value %) %) (take 256 preview-samples))]
      (when (and (< 1 (count samples)) (every? params/finite-number? samples))
        (let [low (apply min samples) high (apply max samples)
              span (- (* 0.5 high) (* 0.5 low))
              trace (Path2D$Double.)]
          (doseq [[index sample] (map-indexed vector samples)]
            (let [x (+ x (* width (/ (double index) (dec (count samples)))))
                  y (if (pos? span) (- 130 (* 14 (/ (- (* 0.5 sample) (* 0.5 low)) span))) 123)]
              (if (zero? index) (.moveTo trace x y) (.lineTo trace x y))))
          (.setColor graphics (Color. 105 192 236))
          (.draw graphics trace))))))

(defn draw-effect-selection!
  "Draw the committed selection status on a Push 2 display header."
  [^BufferedImage image {:keys [effect-selection cue effect]}]
  (let [{:keys [soloed? muted? suppressed-by]} effect-selection]
    (when (or soloed? muted? (= :solo suppressed-by))
      (let [graphics (.createGraphics image)
            title (str (or (:name cue) (:name effect) "Effect"))
            status (str (subs title 0 (min 28 (count title)))
                        (when soloed? " · Solo") (when muted? " · Mute")
                        (when (= :solo suppressed-by) " · Excluded by Solo"))]
        (try
          (.setRenderingHint graphics RenderingHints/KEY_TEXT_ANTIALIASING RenderingHints/VALUE_TEXT_ANTIALIAS_ON)
          (.setFont graphics (Font. "SansSerif" Font/BOLD 15))
          (.setColor graphics (if muted? (Color. 255 195 178) (Color. 232 213 148)))
          (.drawString graphics status (- (.getWidth image) 16 (.stringWidth (.getFontMetrics graphics) status)) 52)
          (finally (.dispose graphics))))))
  image)

(defn render-view!
  "Render a shared Push display view into an owned BufferedImage. This AWT
  boundary is independently testable headlessly; it does not send a frame."
  [^BufferedImage image view]
  (let [graphics (.createGraphics image)
        width (.getWidth image) height (.getHeight image)
        cell (quot width 8)]
    (try
      (.setRenderingHint graphics RenderingHints/KEY_TEXT_ANTIALIASING RenderingHints/VALUE_TEXT_ANTIALIAS_ON)
      (.setColor graphics (Color. 9 12 18)) (.fillRect graphics 0 0 width height)
      (.setFont graphics (Font. "SansSerif" Font/BOLD 18)) (.setColor graphics (Color. 235 240 246))
      (.drawString graphics (str (:title view) "  " (:page view) "  " (:status view)) 16 28)
      (.setFont graphics (Font. "SansSerif" Font/PLAIN 14))
      (.drawString graphics (str "BPM " (:bpm view) "  Master " (:master view)
                                 (when (= {:target :tempo :editable? false} (:touched-control view)) "  Tempo locked to sync")
                                 (when (:blackout? view) "  BLACKOUT")
                                 (when (:fine? view) "  Fine")) 16 52)
      (let [metrics (.getFontMetrics graphics)
            available-width (max 0 (- cell 16))]
        (doseq [[index {:keys [name schema] :as parameter}] (map-indexed vector (take 8 (:parameters view)))]
          (let [x (+ 8 (* cell index))
                shown (shown-value parameter)]
            (.setColor graphics (Color. 105 192 236))
            (.drawString graphics (subs (str name) 0 (min 12 (count (str name)))) x 88)
            (.setColor graphics Color/WHITE)
            (if (and (= :color (:type schema)) (sequential? shown))
              (draw-color-readouts! graphics schema shown x available-width)
              (do
                (.drawString graphics ^String (parameter-readout metrics parameter available-width) x 112)
                (when-not (get-in view [:target-picker :open?])
                  (draw-waveform! graphics parameter x available-width)))))))
      (doseq [[index label] (map-indexed vector (take 8 (:labels view)))]
        (.setColor graphics (Color. 160 170 184))
        (.drawString graphics (subs (str label) 0 (min 12 (count (str label)))) (+ 8 (* cell index)) (- height 15)))
      (draw-effect-selection! image view)
      (finally (.dispose graphics)))))

(defonce ^:private wayang-owner (atom nil))

(defn- native-wayang []
  {:open! #(clojure.lang.Reflector/invokeStaticMethod "org.deepsymmetry.Wayang" "open" (object-array 0))
   :send! #(clojure.lang.Reflector/invokeStaticMethod "org.deepsymmetry.Wayang" "sendFrame" (object-array 0))
   :close! #(clojure.lang.Reflector/invokeStaticMethod "org.deepsymmetry.Wayang" "close" (object-array 0))})

(defn wayang-display
  "Lazy native display adapter. Wayang exposes a process-global display, so this
  wrapper grants one exclusive lease and refuses a second open. Inject :backend
  only for tests/alternate native implementations; real hardware is never opened
  until open!. Independent MIDI sessions can use separate non-Wayang displays."
  ([] (wayang-display {}))
  ([{:keys [backend renderer!] :or {renderer! render-view!}}]
   (when-not (ifn? renderer!) (throw (ex-info "Display renderer must be callable" {})))
   (let [backend (or backend (native-wayang)) token (Object.)]
     {:open! (fn []
               (locking wayang-owner
                 (when @wayang-owner (throw (ex-info "Wayang display is already owned by another session" {})))
                 (let [image ((:open! backend))]
                   (when-not (instance? BufferedImage image)
                     (try ((:close! backend)) (catch Exception _))
                     (throw (ex-info "Wayang did not return a BufferedImage" {})))
                   (reset! wayang-owner token)
                   {:image image :token token})))
      :render! (fn [{:keys [image token]} view]
                 (locking wayang-owner
                   (when-not (identical? token @wayang-owner)
                     (throw (ex-info "Display lease is no longer active" {})))
                   (renderer! image view)
                   ((:send! backend))))
      :close! (fn [{:keys [token]}]
                (locking wayang-owner
                  (when (identical? token @wayang-owner)
                    (try ((:close! backend)) (finally (reset! wayang-owner nil))))))})))
