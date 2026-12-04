# Held encoder pad overlay capture

The same captured button and encoder sequence was replayed against baseline `71674f953ca18ee3fd8a472bee55fd787abe4d86` and candidate `d4229dd708f9e7ab24345d3469f68682a39e5407`. Both opened a regular Afterglow session with in-memory MIDI and semantic display transports. The Push 3 replay used the test fixture's captured `:right` button in Poly and Mono Aftertouch. The Push 2 replay used channel-zero CC 90. The capture exercise used a show with a scalar Level parameter.

The baseline produced a normal encoder begin and end and no host callback or parameter write. The candidate rendered `Held parameter` on the configured button press, showed `Choice staged` after feedback receipt and a pad press, and preserved Level at `0.5` while staging. The second button edge produced a single `:param/set` and the owner value became `0.75`. The normal encoder lift still ended the gesture. Push 2 used MIDI LED acknowledgement. Push 3 used the semantic display presentation mailbox. The graphic summarizes these logged events in all three virtual sessions. [Baseline transcript](before.tsv) · [Candidate transcript](after.tsv) · [Comparison](comparison.png) · [Animated replay](capture.gif)

The separate regression log includes duplicate and wrong-channel edges, press before presentation, frozen target across selection, lift and epoch cleanup, Accent-temporary exclusion, and the existing grid and legacy encoder overlay priority. [Test log](tests.log)

## Replay

Check out both cited Afterglow revisions. Set `AFTERGLOW_BASE` and `AFTERGLOW_CANDIDATE` to those checkouts. Set `AFTERGLOW_JARS` to a colon-separated classpath of the project's dependency jars. Run from this evidence directory with Java 21. The candidate fixture supplies the same host callback and virtual input layout to both revisions.

```bash
run_capture() {
  local root="$1"
  java -Xmx512m -Djava.awt.headless=true \
    -cp "$root/src:$AFTERGLOW_CANDIDATE/test:$root/test:$root/resources:$AFTERGLOW_JARS" \
    clojure.main capture.clj
}

run_capture "$AFTERGLOW_BASE" >before.tsv
run_capture "$AFTERGLOW_CANDIDATE" >after.tsv
python3 render.py
```

The render script uses Pillow and DejaVu Sans. [Capture script](capture.clj) · [Render script](render.py)
