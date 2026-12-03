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
                        "      if [ -e \"${0%/*}/reject-list\" ]; then printf '%s error inventory-unavailable\\n' \"$req\"; continue; fi\n"
                        "      if [ -e \"${0%/*}/slow-list\" ]; then sleep 0.5; fi\n"
                        "      if [ -e \"${0%/*}/reordered\" ]; then first=4; second=5; else first=0; second=1; fi\n"
                        "      printf '%s port %s input 12 55736572\\n' \"$req\" \"$first\"\n"
                        "      printf '%s port %s output 13 55736572\\n' \"$req\" \"$second\"\n"
                        "      printf '%s ok\\n' \"$req\" ;;\n"
                        "    open)\n"
                        "      if [ \"$a:$b\" = 12:13 ] || [ \"$a:$b\" = 12:0 ] || [ \"$a:$b\" = 0:13 ]; then\n"
                        "        active=$((active+1)); printf '%s ok\\n' \"$req\"\n"
                        "      else printf '%s error endpoint-changed\\n' \"$req\"; fi ;;\n"
                        "    send)\n"
                        "      case \"$b\" in\n"
                        "        800100) exit 4 ;;\n"
                        "        900100) printf 'loss 1\\n'; exit 4 ;;\n"
                        "        *) printf '%s ok\\n' \"$req\"; printf 'event %s f07e01f8\\nevent %s 0602f7903c643d00\\n' \"$a\" \"$a\" ;;\n"
                        "      esac ;;\n"
                        "    close) active=$((active-1)); printf '%s ok\\n' \"$req\" ;;\n"
                        "    stats) printf '%s ok %s 0\\n' \"$req\" \"$active\" ;;\n"
                        "  esac\n"
                        "done\n"))
      (assert (.setExecutable binary true))
      (run! (.getPath binary) reordered)
      (finally (doseq [file (reverse (file-seq dir))] (io/delete-file file true))))))

(defn- reason [f]
  (try (f) nil
       (catch clojure.lang.ExceptionInfo error (:reason (ex-data error)))))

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
    (fn [executable reordered]
      (let [{:keys [list-ports! transport close! status]} (core-midi/provider executable)
            reject-list (io/file (.getParentFile reordered) "reject-list")
            independent (transport {:output-port-id "coremidi:13"})
            manager (sync/create-manager
                     {:config {:midi {:enabled? true :input-port-id "coremidi:12"}}
                      :midi-factory (partial core-midi/clock-transport transport)})
            callbacks {:events! identity}
            lease-status #(:midi-connection (sync/status manager))
            changes (LinkedBlockingQueue.)
            watch (Object.)]
        (try
          (is (nil? (lease-status)))
          (sync/start! manager callbacks)
          (is (session/flush! manager))
          (is (= {:state :connected} (lease-status)))
          (add-watch (:state manager) watch
                     (fn [_ _ _ _] (.offer changes (or (lease-status) :no-lease))))
          (let [old ((:open! independent) identity)]
            (is (nil? (.poll changes)))
            (is (= :midi/helper-exited (reason #((:send! independent) old [[0x80 1 0]]))))
            (is (= {:state :disconnected :reason :midi/helper-exited} (lease-status)))
            (is (= {:state :disconnected :reason :midi/helper-exited}
                   (.poll changes 2 TimeUnit/SECONDS))))
          (spit reject-list "true")
          (is (= :midi/inventory-unavailable (reason list-ports!)))
          (is (= {:state :disconnected :reason :midi/helper-exited} (lease-status)))
          (is (nil? (.poll changes)))
          (io/delete-file reject-list)
          (is (= ["coremidi:12" "coremidi:13"] (mapv :port-id (list-ports!))))
          (let [other ((:open! independent) identity)]
            (try
              (is (= {:state :running :leases 1} (status)))
              (is (= :running (:state (sync/status manager))))
              (is (= {:state :disconnected :reason :midi/helper-exited} (lease-status)))
              (is (nil? (.poll changes)))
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
