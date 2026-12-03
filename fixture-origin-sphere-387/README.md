# Fixture-origin sphere evidence

The proposed production source at Afterglow `189f02fbf96f5a7e5686a4d3e1d1b8517f1aa0dd` is byte-for-byte identical to the Linux timing overlay on Afterglow `b191f62a1a4f48bf97af9c85d461fa2254aa32e6`. The draft adds two public query regression tests. The fixed-step replay used Tolglow `b23ab9298493f3cceb136dd9b05c6fe93772f26b` for every frame pair. [Original code path and numerical guard](SOURCE.md) · [Raw Linux timing and controls](TIMING.md)

Sixteen fixed-step frame pairs matched on the 20,000 RGBW pixel and 64 moving-head show as all four spheres moved and a fixture was moved at frame 8. The replay matched the complete model, ordered intents, 3,022 ordered spatial events, 41,412,096 compact value and validity bytes and all 2,528 captured ArtDMX packets. For 16 queries across four frozen poses, all 171,904 fixture origins in the existing X windows agreed with the original predicate. The candidate skipped both `hypot` calls for each one. The edge corpus checked 13,320 point decisions, of which 9,349 used the original predicate, and eight mixed-rig cases. The focused run passed 70 tests and 1,158 assertions. [Parity receipt](parity.edn) · [Focused log](focused.log)

The chart and video replay the observed Linux calling-thread p50 and p95 for batches of four origin membership queries. Both candidate arms used less CPU than both reference arms. The unchanged controls varied and the host recorded throttling. Linux timings cover the isolated substage with prepared geometry. The fixed-step parity capture has no physical deadline, so missed-deadline counts and Mac cadence need the separate live-scheduler repeat. [Still](origin-query-timing.png) · [10-second replay](origin-query-replay.mp4)

## Reproduce the deterministic parity

Start in the pinned Tolglow checkout. Use separate checkouts at the exact Afterglow candidate and reference SHAs above. Set `candidate`, `reference`, and `kit` to their corresponding absolute paths and use Java 21 or later with the project's Leiningen version. The scripts use an in-memory ArtDMX capture.

```sh
export AFTERGLOW_ROOT="$candidate"
capture=$(mktemp -d "${TMPDIR:-/tmp}/origin-sphere.XXXXXXXX")
cp_snapshot=$(lein with-profile +benchmark classpath)
java -Djava.awt.headless=true -Dtolglow.spatial.workers=1 \
  -XX:+UseSerialGC -XX:ActiveProcessorCount=1 -Xms768m -Xmx768m \
  -cp "$cp_snapshot:$candidate/test" clojure.main "$kit/parity.clj" \
  "$capture/parity.edn" "$capture/origins.edn"
shasum -a 256 "$capture/origins.edn" "$kit/origins.edn"
```

The parity script calls the reference `shape/prepare` predicate through the original fixture-origin loop and validates all candidate work in the same process, including complete packet bytes. It writes the raw count and packet digest receipt and exits unsuccessfully on a mismatch. For the existing Linux replay Java used C1 and low process priority.

## Reproduce the isolated query timing

Use the same Tolglow checkout, JDK, and settings in all four arms. Retain the raw samples and process metadata. The frozen input includes only synthetic fixture IDs and origin points from the four replay poses. The query script checks membership sets against a primitive `hypot` oracle before timing.

```sh
for arm in A1 B1 B2 A2; do
  case "$arm" in
    A*) export AFTERGLOW_ROOT="$reference" ;;
    B*) export AFTERGLOW_ROOT="$candidate" ;;
  esac
  cp_snapshot=$(lein with-profile +benchmark classpath)
  java -Djava.awt.headless=true -XX:+UseSerialGC -XX:ActiveProcessorCount=1 \
    -Xms768m -Xmx768m -cp "$cp_snapshot" clojure.main "$kit/query.clj" \
    "$arm" "$capture/$arm.edn" "$kit/origins.edn" > "$capture/$arm.log" 2>&1 || exit
done
```

## Measure deadline behavior on a quiet Mac

Keep the same pinned Tolglow checkout and the same two Afterglow checkouts. Run the existing 40 Hz benchmark on one quiet host in a separate A1/B1/B2/A2 series under the same settings. Use the existing host CPU wrapper and start a fresh JVM in each arm. The command below uses the embedded capture sink and produces 240 measured slots after warming up for 160. Verify exercised output and all 158 universes for the non-idle receipts. Retain the per-render and per-slot EDN.

```sh
AFTERGLOW_ROOT=/absolute/path/to/arm/afterglow \
  python3 /path/to/cpu_controls.py run --mode host -- \
  lein with-profile +benchmark run -m tolglow.perf.weighted-live "$capture/ARM-live.edn" 20000 160 240
```

Compare ready renders, render time p50 and p95, renders completed within 25 ms, renders ready by their target, current and held sends, missing slots, allocation per fresh render and GC. Report arm order and the actual host, JVM, worker settings and load. [Capture field definitions](https://github.com/tolgraven/tolglow/blob/b23ab9298493f3cceb136dd9b05c6fe93772f26b/docs/performance/live-weighted-publication.md)

## Afterglow tests

The four focused namespaces passed 70 tests and 1,158 assertions. The Afterglow pure runner passed 899 tests and 15,894 assertions using the candidate tree and the workspace dependency classpath. The definition-spacing check covered 276 Clojure files. [Focused log](focused.log) · [Pure runner log](pure.log) · [Spacing check](definition-spacing.log)
