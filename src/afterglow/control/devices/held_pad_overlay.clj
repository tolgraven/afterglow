(ns afterglow.control.devices.held-pad-overlay
  "Touch ownership shared by the two Push pad overlays."
  (:require [afterglow.control.devices.encoder-gesture :as encoder-gesture]))

(defn button-event [id]
  {:type :button :action :host/overlay-toggle :control-id id})

(defn remember-touch [state encoder pressed? target gesture]
  (cond
    (not pressed?) (update state :pad-overlay-held-targets dissoc encoder)
    (contains? (:pad-overlay-held-targets state) encoder) state
    :else (assoc-in state [:pad-overlay-held-targets encoder]
                   (when (and (:param target) (not (:temporary? gesture)))
                     {:target (assoc (select-keys target [:instance-id :param :component]) :encoder encoder)
                      :gesture (select-keys gesture [:control-id :gesture-id])}))))

(defn held-targets [state model]
  (into {}
        (keep (fn [[encoder {:keys [target gesture]}]]
                (let [{:keys [instance-id param]} target
                      active (when (seq gesture) (encoder-gesture/active state (:control-id gesture)))
                      instance (get-in model [:instances instance-id])]
                  (when (and (= :running (:phase instance)) (get-in instance [:definition :params param])
                             (or (empty? gesture)
                                 (and (= (:gesture-id gesture) (:gesture-id active))
                                      (#{:accepted :pass-through} (:status active)))))
                    [encoder target]))))
        (:pad-overlay-held-targets state)))

(defn live? [state model]
  (let [target (:pad-overlay-host-target state)]
    (or (nil? target) (= target (get (held-targets state model) (:encoder target))))))

(defn reset-touches [state previous]
  ;; A press from the old show needs a real lift before acquiring a new target.
  (cond-> state
    (:pad-overlay-held-targets previous)
    (assoc :pad-overlay-held-targets (update-vals (:pad-overlay-held-targets previous) (constantly nil)))))
