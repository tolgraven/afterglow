(require '[clojure.java.io :as io])
(create-ns 'afterglow.render.coverage)
(alias 'coverage 'afterglow.render.coverage)
(doseq [path *command-line-args*]
  (with-open [source (clojure.lang.LineNumberingPushbackReader. (io/reader path))]
    (loop [forms 0]
      (if (= ::eof (read {:eof ::eof} source))
        (println path forms "readable forms")
        (recur (inc forms))))))
