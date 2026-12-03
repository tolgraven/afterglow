(ns afterglow.control.devices.core-midi-test
  (:require [afterglow.control.codecs.midi-stream :as stream]
            [afterglow.control.devices.core-midi :as core-midi]
            [afterglow.sync :as sync]
            [afterglow.sync.session :as session]
            [clojure.java.io :as io]
            [clojure.test :refer [deftest is testing]])
  (:import [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]
           [java.util.concurrent LinkedBlockingQueue TimeUnit]))

(defn- with-helper [run!]
  (let [dir (.toFile (Files/createTempDirectory "afterglow-coremidi-" (make-array FileAttribute 0)))
        binary (io/file dir "midi bridge")
        reordered (io/file dir "reordered")]
    (try
      (spit binary (str "#!/bin/sh\n"
                        "active=0\n"
                        "marker=\n"
                        "while read -r req op a b; do\n"
                        "  case \"$op\" in\n"
                        "    hello)\n"
                        "      if [ -e \"${0%/*}/slow-hello\" ]; then sleep 0.5; fi\n"
                        "      if [ -e \"${0%/*}/reject-next\" ] || [ -e \"${0%/*}/reject-all\" ]; then\n"
                        "        rm -f \"${0%/*}/reject-next\"\n"
                        "        printf 'rejected\\n' >> \"${0%/*}/rejections\"\n"
                        "        printf '%s error client-registration-rejected\\n' \"$req\"\n"
                        "      else printf '%s ok 1\\n' \"$req\"; fi ;;\n"
                        "    list)\n"
                        "      if [ -e \"${0%/*}/slow-list\" ]; then sleep 0.5; fi\n"
                        "      if [ -e \"${0%/*}/reordered\" ]; then first=4; second=5; else first=0; second=1; fi\n"
                        "      printf '%s port %s input 12 55736572\\n' \"$req\" \"$first\"\n"
                        "      printf '%s port %s output 13 55736572\\n' \"$req\" \"$second\"\n"
                        "      printf '%s ok\\n' \"$req\" ;;\n"
                        "    open)\n"
                        "      if [ -e \"${0%/*}/pause-open\" ]; then\n"
                        "        printf '%s\\n' \"$req\" > \"${0%/*}/open-requested\"\n"
                        "        while [ ! -e \"${0%/*}/resume-open\" ]; do sleep 0.01; done\n"
                        "      fi\n"
                        "      if [ \"$a:$b\" = 12:13 ] || [ \"$a:$b\" = 12:0 ] || [ \"$a:$b\" = 0:13 ]; then\n"
                        "        active=$((active+1)); printf '%s ok\\n' \"$req\"\n"
                        "      else printf '%s error endpoint-changed\\n' \"$req\"; fi ;;\n"
                        "    send)\n"
                        "      case \"$b\" in\n"
                        "        800100) exit 4 ;;\n"
                        "        900100) printf 'loss 1\\n'; exit 4 ;;\n"
                        "        900200) printf '%s ok\\nevent %s 903c64\\n' \"$req\" \"$a\" ;;\n"
                        "        900300) marker=$a; printf '%s ok\\nevent %s b07701\\nevent %s b07702\\n' \"$req\" \"$a\" \"$a\" ;;\n"
                        "        900400)\n"
                        "          printf '%s ok\\n' \"$req\"\n"
                        "          i=0; while [ \"$i\" -lt 270 ]; do printf 'event %s e00020\\n' \"$a\"; i=$((i+1)); done ;;\n"
                        "        900500) removed=$a; active=$((active-1)); printf 'retired %s\\n%s ok\\n' \"$removed\" \"$req\" ;;\n"
                        "        900600) printf 'retired %s\\nretired %s\\n%s ok\\n' \"$removed\" \"$removed\" \"$req\" ;;\n"
                        "        *) printf '%s ok\\n' \"$req\"; printf 'event %s f07e01f8\\nevent %s 0602f7903c643d00\\n' \"$a\" \"$a\" ;;\n"
                        "      esac ;;\n"
                        "    close)\n"
                        "      active=$((active-1)); printf '%s ok\\n' \"$req\"\n"
                        "      if [ -n \"$marker\" ] && [ \"$a\" != \"$marker\" ]; then printf 'event %s b07703\\n' \"$marker\"; fi ;;\n"
                        "    stats) printf '%s ok %s 0\\n' \"$req\" \"$active\" ;;\n"
                        "  esac\n"
                        "done\n"))
      (assert (.setExecutable binary true))
      (run! (.getPath binary) reordered)
      (finally (doseq [file (reverse (file-seq dir))] (io/delete-file file true))))))

(defn- reason [f]
  (try (f) nil
       (catch clojure.lang.ExceptionInfo error (:reason (ex-data error)))))

(deftest an-overloaded-midi-listener-does-not-delay-or-retire-another-lease
  (with-helper
    (fn [executable _]
      (let [{:keys [transport status stats! close!]} (core-midi/provider executable)
            {:keys [open! send! connection-status] retire! :close! :as duplex}
            (transport {:input-port-id "coremidi:12" :output-port-id "coremidi:13"})
            waiting (promise)
            release (promise)
            cancelled (promise)
            fast (promise)
            retired (promise)
            slow-input (atom [])
            fast-input (atom [])
            slow-lease (promise)
            status-changes (LinkedBlockingQueue.)
            lost {:state :disconnected :reason :midi/input-overloaded}
            slow-callback (fn [receive! {:keys [bytes] :as event}]
                            (swap! slow-input conj bytes)
                            (if (= [0x90 60 100] bytes)
                              (do
                                (deliver waiting true)
                                (try (deref release 12000 ::timeout)
                                     (catch InterruptedException _ (deliver cancelled true))))
                              (receive! event)))
            clock-factory (fn [config now-ms]
                            (let [{open-clock! :open! :as clock} (core-midi/clock-transport (constantly duplex) config now-ms)]
                              (assoc clock :open! (fn [receive!]
                                                    (let [handle (open-clock! (partial slow-callback receive!))]
                                                      (deliver slow-lease handle)
                                                      handle)))))
            manager (sync/create-manager
                     {:config {:midi {:enabled? true :input-port-id "coremidi:12" :output-port-id "coremidi:13"}}
                      :midi-factory clock-factory})]
        (try
          (sync/start! manager {:events! identity})
          (is (session/flush! manager))
          (is (= {:state :connected} (:midi-connection (sync/status manager))))
          (add-watch (:state manager) ::loss
                     (fn [_ _ _ _]
                       (.offer status-changes (or (:midi-connection (sync/status manager)) :no-lease))))
          (let [slow (deref slow-lease 2000 nil)
                marker (open! (fn [message]
                                (let [messages (swap! fast-input conj message)]
                                  (case (count messages)
                                    2 (deliver fast messages)
                                    3 (deliver retired messages)
                                    nil))))]
            (send! slow [[0x90 2 0]])
            (is (true? (deref waiting 2000 nil)))
            (send! marker [[0x90 3 0]])
            (is (= [[0xb0 119 1] [0xb0 119 2]] (deref fast 2000 ::timeout))
                "The two marker messages arrive in order while the slow callback is blocked")
            (send! slow [[0x90 4 0]])
            (is (= [[0xb0 119 1] [0xb0 119 2] [0xb0 119 3]] (deref retired 2000 ::timeout))
                "The helper closes just the overloaded input and sends a marker on the surviving lease")
            (is (= lost (connection-status slow)))
            (is (= lost (.poll status-changes 2 TimeUnit/SECONDS))
                "The existing sync status observer receives the loss without another state change")
            (is (= :running (:state (sync/status manager))))
            (is (= {:state :connected} (connection-status marker)))
            (is (= {:state :running :leases 1} (status)))
            (when (= :running (:state (status)))
              (is (= {:native-leases 1 :native-drops 0} (stats!)))
              (let [replacement (open! identity)]
                (is (identical? (:bridge marker) (:bridge replacement)))
                (retire! replacement))
              (retire! slow)
              (is (= {:native-leases 1 :native-drops 0} (stats!)))
              (retire! marker)
              (is (= {:native-leases 0 :native-drops 0} (stats!))))
            (is (true? (deref cancelled 2000 nil)))
            (is (= [[0x90 60 100]] @slow-input))
            (is (:stopped? (sync/stop! manager)))
            (is (empty? (.getWatches ^clojure.lang.IRef (get-in slow [:listener :ended])))))
          (finally
            (deliver release :released)
            (sync/close! manager)
            (close!)))))))

(deftest removed-endpoint-retires-only-its-active-lease
  (with-helper
    (fn [executable _]
      (let [{:keys [transport status stats! close!]} (core-midi/provider executable)
            duplex (transport {:input-port-id "coremidi:12" :output-port-id "coremidi:13"})
            observer (transport {:output-port-id "coremidi:13"})
            marker ((:open! observer) identity)
            changes (LinkedBlockingQueue.)
            opened (LinkedBlockingQueue.)
            disconnected {:state :disconnected :reason :midi/endpoint-removed}
            manager (sync/create-manager
                     {:config {:midi {:enabled? true :input-port-id "coremidi:12" :output-port-id "coremidi:13"}}
                      :midi-factory
                      (fn [config now-ms]
                        (let [{open-clock! :open! :as clock} (core-midi/clock-transport (constantly duplex) config now-ms)]
                          (assoc clock :open! (fn [receive!]
                                                (let [handle (open-clock! receive!)]
                                                  (.offer opened handle)
                                                  handle)))))})
            callbacks {:events! identity}]
        (try
          (sync/start! manager callbacks)
          (is (session/flush! manager))
          (let [original (.poll opened 2 TimeUnit/SECONDS)]
            (is (= {:state :connected} (:midi-connection (sync/status manager))))
            (add-watch (:state manager) ::loss
                       (fn [_ _ _ _]
                         (.offer changes (or (:midi-connection (sync/status manager)) :no-lease))))
            ((:send! duplex) original [[0x90 5 0]])
            (is (= disconnected (.poll changes 2 TimeUnit/SECONDS)))
            (is (= disconnected (:midi-connection (sync/status manager))))
            (is (= :midi/closed-lease (reason #((:send! duplex) original [[0xf8]]))))
            (is (= {:state :connected} ((:connection-status observer) marker)))
            (is (= {:state :running :leases 1} (status)))
            (is (= {:native-leases 1 :native-drops 0} (stats!)))
            (is (:stopped? (sync/stop! manager)))
            (is (= {:native-leases 1 :native-drops 0} (stats!)))
            (sync/start! manager callbacks)
            (is (session/flush! manager))
            (let [replacement (.poll opened 2 TimeUnit/SECONDS)]
              (is (identical? (:bridge original) (:bridge replacement)))
              (is (not= (:lease original) (:lease replacement)))
              ((:send! observer) marker [[0x90 6 0]])
              (is (= {:state :connected} (:midi-connection (sync/status manager))))
              (is (= {:native-leases 2 :native-drops 0} (stats!)))))
          (finally
            (sync/close! manager)
            ((:close! observer) marker)
            (close!)))))))

(deftest native-midi-packets-form-ordered-messages
  (let [[state emitted] (stream/feed stream/empty-stream [0x90 60 0xf8])
        [continued notes] (stream/feed state [100 61 0 0xf1 0x12 60 100 0xf0 0x7e])
        [end sysex] (stream/feed continued [1 0xfe 0xf7])]
    (is (= [[0xf8]] emitted))
    (is (= [[0x90 60 100] [0x90 61 0] [0xf1 0x12]] notes))
    (is (= [[0xfe] [0xf0 0x7e 1 0xf7]] sysex))
    (is (= stream/empty-stream end))
    (is (= :midi/message-limit
           (reason #(stream/feed stream/empty-stream (cons 0xf0 (repeat stream/max-message-bytes 1))))))))

(deftest coremidi-startup-waits-longer-than-ordinary-commands
  (with-helper
    (fn [executable reordered]
      (let [{:keys [list-ports! close! status stats!]} (core-midi/provider executable)
            directory (.getParentFile reordered)]
        (try
          (spit (io/file directory "slow-hello") "true")
          (with-redefs-fn {#'core-midi/deadline-ms 300 #'core-midi/startup-deadline-ms 2500}
            (fn []
              (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
              (is (= {:native-leases 0 :native-drops 0} (stats!)))
              (spit (io/file directory "slow-list") "true")
              (is (= :midi/helper-timeout (reason list-ports!)))
              (is (= {:state :failed :reason :midi/helper-timeout} (status)))))
          (finally (close!)))))))

(deftest coremidi-retries-a-rejected-registration-with-one-fresh-child
  (with-helper
    (fn [executable reordered]
      (let [directory (.getParentFile reordered)
            attempts (io/file directory "rejections")
            {:keys [list-ports! close! stats!]} (core-midi/provider executable)]
        (try
          (spit (io/file directory "reject-next") "true")
          (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
          (is (= {:native-leases 0 :native-drops 0} (stats!)))
          (is (= "rejected\n" (slurp attempts)))
          (finally (close!)))
        (let [{:keys [list-ports! close!]} (core-midi/provider executable)]
          (try
            (spit (io/file directory "reject-all") "true")
            (is (= :midi/client-registration-rejected (reason list-ports!)))
            (is (= "rejected\nrejected\nrejected\n" (slurp attempts)))
            (finally (close!))))))))

(deftest provider-reports-the-latest-terminal-startup-failure
  (with-helper
    (fn [executable reordered]
      (let [directory (.getParentFile reordered)
            reject (io/file directory "reject-all")
            slow-list (io/file directory "slow-list")
            {:keys [list-ports! close! status]} (core-midi/provider executable)
            registration-failed {:state :failed :reason :midi/client-registration-rejected}]
        (try
          (is (= {:state :idle} (status)))
          (spit reject "true")
          (is (= :midi/client-registration-rejected (reason list-ports!)))
          (is (= registration-failed (status)))
          (io/delete-file reject)
          (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
          (is (= {:state :running :leases 0} (status)))
          (spit slow-list "true")
          (with-redefs-fn {#'core-midi/deadline-ms 200}
            #(is (= :midi/helper-timeout (reason list-ports!))))
          (is (= {:state :failed :reason :midi/helper-timeout} (status)))
          (io/delete-file slow-list)
          (spit reject "true")
          (is (= :midi/client-registration-rejected (reason list-ports!)))
          (is (= registration-failed (status)))
          (io/delete-file reject)
          (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
          (is (= {:state :running :leases 0} (status)))
          (finally (close!)))))))

(deftest helper-exit-after-the-liveness-read-resolves-the-admitted-command
  (with-helper
    (fn [executable _]
      (let [{:keys [transport status stats! close!]} (core-midi/provider executable)
            output (transport {:output-port-id "coremidi:13"})
            original-running? @#'core-midi/running?]
        (try
          (let [{:keys [bridge] :as handle} ((:open! output) identity)
                ^Process process (:process bridge)
                ^Thread reader (:reader bridge)]
            (with-redefs-fn
              {#'core-midi/deadline-ms 200
               #'core-midi/running? (fn [candidate]
                                     (let [alive? (original-running? candidate)]
                                       (when (and alive? (identical? bridge candidate))
                                         (.destroyForcibly process)
                                         (.join reader 3000)
                                         (is (not (.isAlive reader))))
                                       alive?))}
              #(is (= :midi/helper-exited (reason (fn [] ((:send! output) handle [[0xf8]]))))))
            (is (nil? @(:pending bridge)))
            (is (= {:state :failed :reason :midi/helper-exited} (status)))
            (is (= :midi/closed-lease (reason #((:send! output) handle [[0xf8]]))))
            (let [replacement ((:open! output) identity)]
              (try
                (is (not (identical? bridge (:bridge replacement))))
                (is (= 1 (:native-leases (stats!))))
                (finally ((:close! output) replacement))))
            (is (= 0 (:native-leases (stats!)))))
          (finally (close!)))))))

(deftest helper-provider-owns-stable-endpoint-leases-and-recovers-on-reacquisition
  (with-helper
    (fn [executable reordered]
      (let [{:keys [list-ports! transport close! status stats!]} (core-midi/provider executable)
            both (transport {:input-port-id "coremidi:12" :output-port-id "coremidi:13"})
            input (transport {:input-index 0 :expected-input-name "User"})
            stale (transport {:input-port-id "coremidi:42"})
            ordinal (transport {:input-index 0})
            received (atom [])
            complete (promise)]
        (try
          (is (= {:state :idle} (status)))
          (is (= {:native-leases 0 :native-drops 0} (stats!)))
          (is (= [0 1] (mapv :index (list-ports!))))
          (spit reordered "true")
          (is (= [4 5] (mapv :index (list-ports!))))
          (is (= :midi/endpoint-changed (reason #((:open! stale) identity))))
          (is (= :midi/reselect-port (reason #((:open! ordinal) identity))))
          (let [a ((:open! both) (fn [message]
                                  (let [messages (swap! received conj message)]
                                    (when (= 4 (count messages)) (deliver complete messages)))))
                b ((:open! input) identity)]
            (is (= {:native-leases 2 :native-drops 0} (stats!)))
            (is (= :midi/no-output (reason #((:send! input) b [[0xf8]]))))
            (is (= :midi/invalid-message (reason #((:send! both) a [[0x90 60]]))))
            ((:send! both) a [[0x90 60 100]])
            (is (= [[0xf8] [0xf0 0x7e 1 0x06 0x02 0xf7] [0x90 60 100] [0x90 61 0]]
                   (deref complete 2500 ::timeout)))
            ((:close! input) b)
            ((:close! input) b)
            (is (= 1 (:native-leases (stats!))))
            (let [{:keys [pending listeners]} (:bridge a)
                  watch (Object.)
                  request (promise)
                  retired-before-reply? (promise)]
              (add-watch pending watch
                         (fn [_ _ _ after] (when-let [done (:done after)] (deliver request done))))
              (add-watch listeners watch
                         (fn [_ _ before after]
                           (when (and (contains? before (:lease a)) (not (contains? after (:lease a))))
                             (deliver retired-before-reply? (and (realized? request) (not (realized? @request)))))))
              (try
                (is (= :midi/helper-exited (reason #((:send! both) a [[0x80 1 0]]))))
                (is (true? (deref retired-before-reply? 2500 false)))
                (finally (remove-watch pending watch) (remove-watch listeners watch))))
            (is (= :failed (:state (status))))
            (is (= :midi/closed-lease (reason #((:send! both) a [[0x90 60 100]]))))
            ((:close! both) a)
            (is (= [4 5] (mapv :index (list-ports!))))
            (let [next ((:open! both) identity)]
              (is (= :midi/stream-lost (reason #((:send! both) next [[0x90 1 0]]))))
              (is (= :midi/stream-lost (:reason (status))))))
          (finally (close!)))
        (is (= {:state :closed} (status)))
        (is (= :midi/closed-provider (reason list-ports!)))))))

(deftest sync-status-follows-its-own-midi-lease-across-helper-replacement
  (with-helper
    (fn [executable _]
      (let [{:keys [list-ports! transport close! status]} (core-midi/provider executable)
            independent (transport {:output-port-id "coremidi:13"})
            manager (sync/create-manager
                     {:config {:midi {:enabled? true :input-port-id "coremidi:12"}}
                      :midi-factory (partial core-midi/clock-transport transport)})
            callbacks {:events! identity}
            lease-status #(:midi-connection (sync/status manager))]
        (try
          (is (nil? (lease-status)))
          (sync/start! manager callbacks)
          (is (session/flush! manager))
          (is (= {:state :connected} (lease-status)))
          (let [old ((:open! independent) identity)]
            (is (= :midi/helper-exited (reason #((:send! independent) old [[0x80 1 0]]))))
            (is (= {:state :disconnected :reason :midi/helper-exited} (lease-status))))
          (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
          (let [other ((:open! independent) identity)]
            (try
              (is (= {:state :running :leases 1} (status)))
              (is (= :running (:state (sync/status manager))))
              (is (= {:state :disconnected :reason :midi/helper-exited} (lease-status)))
              (is (:stopped? (sync/stop! manager)))
              (is (= {:state :running :leases 1} (status)))
              (is (nil? (lease-status)))
              (sync/start! manager callbacks)
              (is (session/flush! manager))
              (is (= {:state :connected} (lease-status)))
              (is (= {:state :running :leases 2} (status)))
              (finally ((:close! independent) other))))
          (finally
            (sync/close! manager)
            (close!)))))))

(deftest stopping-during-core-midi-open-retires-the-late-lease
  (with-helper
    (fn [executable reordered]
      (let [directory (.getParentFile reordered)
            entered (io/file directory "open-requested")
            resume (io/file directory "resume-open")
            {:keys [transport stats! close!]} (core-midi/provider executable)
            other-input (transport {:input-port-id "coremidi:12"})
            retained ((:open! other-input) identity)
            manager (sync/create-manager
                     {:config {:midi {:enabled? true :input-port-id "coremidi:12"}}
                      :midi-factory (partial core-midi/clock-transport transport)})]
        (try
          (spit (io/file directory "pause-open") "pause")
          (let [{:keys [result]} (sync/start! manager {:events! identity})]
            (is (loop [attempts 250]
                  (cond (.isFile entered) true
                        (zero? attempts) false
                        :else (do (Thread/sleep 10) (recur (dec attempts))))))
            (is (false? (:stopped? (sync/stop! manager 0))))
            (is (:active? (sync/status manager)))
            (spit resume "resume")
            (is (= {:status :stopped :terminated? true} (deref result 3500 ::timeout))))
          (is (= {:native-leases 1 :native-drops 0} (stats!)))
          (sync/start! manager {:events! identity})
          (is (session/flush! manager))
          (is (= {:native-leases 2 :native-drops 0} (stats!)))
          (is (:stopped? (sync/stop! manager)))
          (is (= {:native-leases 1 :native-drops 0} (stats!)))
          (finally
            (spit resume "resume")
            (sync/close! manager)
            ((:close! other-input) retained)
            (close!)))))))
