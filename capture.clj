(require '[afterglow.control.devices.held-pad-overlay-test :as held]
         '[afterglow.control.devices.push-3-test :as push-3]
         '[afterglow.control.devices.session :as session]
         '[afterglow.control.devices.session-test :as fixture]
         '[clojure.string :as str])

(defn capture! [device mode]
  (let [calls (atom [])
        overlay (held/overlay (held/buttons device) calls)
        ;; Keep a legacy cycle configured in both revisions so the old profile
        ;; can boot the same aftertouch pad overlay as the candidate.
        extra (when (= device :push-3)
                {:layout (assoc-in push-3/layout [:buttons :legacy-cycle] {:channel 4 :controller 28})
                 :button-bindings {:legacy-cycle :variation/cycle :blackout :blackout}})
        h (fixture/harness {:profile (held/capture-profile device mode overlay extra)}
                           {:operator-id :capture})
        send! (fn [control value]
                ((last @(:callbacks h)) (conj (get-in held/captures [device control]) value)))
        last-op (fn []
                  (some (fn [[kind entry]] (when (= kind :command) (some-> (:op entry) str))) (rseq @(:log h))))
        record! (fn [step]
                  (let [local (held/local h)
                        row [(name device) (when mode (name mode)) step
                             (get-in (held/last-frame h) [:pad-overlay :title])
                             (boolean (:pad-overlay-presented local))
                             (count @calls)
                             (get-in @(:show h) [:instances (:selected-instance local) :params :level])
                             (last-op)
                             (count (filter (fn [[kind entry]] (and (= kind :command) (= :param/set (:op entry)))) @(:log h)))]]
                    (println (str/join "\t" row))))]
    (try
      (if (= :push-2 device) (fixture/ready! h) (session/open! (:session h)))
      (send! :launch 127) (send! :launch 0)
      (held/settle! h device)
      (send! :touch 127)
      (record! "Hold encoder")
      (send! :button 127) (send! :button 0)
      (record! "Tap configured button")
      (held/settle! h device)
      (record! "Acknowledge feedback")
      (when (:pad-overlay (held/local h))
        (send! :pad 127) (send! :pad 0)
        (held/settle! h device))
      (record! "Stage shown pad")
      (send! :button 127) (send! :button 0)
      (record! "Tap Apply")
      (send! :touch 0)
      (held/settle! h device)
      (record! "Lift encoder")
      (assert (empty? (:errors (session/snapshot (:session h)))))
      (finally (session/close! (:session h))))))

(println "device\tmode\tstep\trendered_title\tpresented\thost_calls\tlevel\tlast_command\tparameter_writes")
(doseq [[device mode] [[:push-2 nil] [:push-3 :poly-aftertouch] [:push-3 :mono-aftertouch]]]
  (capture! device mode))
