(ns compound-history
  (:require [cljs.reader :as edn]
            [reagent.core :as r]
            [reagent.dom.client :as dom]
            [tolglow.studio.operator-history :as history]))

(defn init! []
  (let [projection (edn/read-string js/window.historyProjection)
        state (r/atom nil)
        root (dom/create-root (.getElementById js/document "app"))]
    (dom/render root
                [(fn []
                   [history/panel {:projection projection :view-state @state
                                   :dispatch-local! #(swap! state history/update-interaction projection %)
                                   :command! (fn [op request]
                                               (set! js/window.lastHistoryCommand (clj->js (assoc request :op (str op)))))
                                   :on-close (fn [])}])])))
