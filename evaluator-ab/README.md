# Rich-keyhole evaluator A/B

This replay runs the stock rich keyhole and wash from Tolglow `8d753f839344f0b9fe7f09784648443432f6b8cf` with Afterglow `82f36d598577a91eccdb5c46bc70bfca1e6b713c`. The pinned baseline evaluator is byte-identical to the implementation at Afterglow `3261bae1095ad10cc54da229b08ed29c85299542`. The candidate overlays only `src/afterglow/render/ir.clj` from `27ed5055fdd1b3dcc9ffcbe6c2d6a7b17a56a927`. The launcher checks both evaluator blobs before replay. [Afterglow #217](https://github.com/tolgraven/afterglow/issues/217) · [Original fixture](https://github.com/tolgraven/tolglow/blob/8d753f839344f0b9fe7f09784648443432f6b8cf/test/tolglow/typed_layers_host_test.clj)

The fixture launches both effects through the real show model and runs 40 owner ticks at logical times 25–1000 ms. It uses 192 RGB fixtures, one white-only fixture, two effect workers, the default 500 ms mapping deadline, and the in-memory ArtDMX capture. The launcher starts a fresh JVM for each arm in baseline, candidate, candidate, baseline order. Each JVM warms up for two rehearsals per profile, then records five rehearsals per profile. Every rehearsal creates and closes a fresh show runtime.

- The wall profile times each synchronous owner tick, including the capture sink, and each blocking worker map, including dispatch and collection. The worker callable is untouched in this profile.
- The allocation profile takes `ThreadMXBean` allocated-byte readings on each worker around the actual effect callable. The measured bytes include that callable's allocations. The owner’s frame composition and packet capture happen outside that call, as does the probe work surrounding the two readings.
- For each measured replay, the verifier compares canonical rich CPU target values and the complete 530-byte ArtDMX packet per universe on every committed frame. It uses direct byte equality after each rehearsal. The launcher compares the materialized references across JVMs. The three universes are 1, 2 and 9.
- Deadline and output faults are reported for every profile, including warmups. The raw timing samples use nanoseconds, and the summaries use nearest-rank percentiles. A 25 ms comparison describes the synchronous owner or worker map duration against a nominal interval. This is a capture-only logical-time replay.

## Run

Use HotSpot JDK 21, Git, and Leiningen 2.13.1 or newer. Online use fetches the exact public source pins and Maven dependencies. An offline launch can select source mirrors and an existing classpath. Use `./run.sh --help` for the optional parameters.

```sh
./run.sh
```

Choose a writable temporary filesystem with `TMPDIR`. On Linux, `TMPDIR=/dev/shm` keeps disposable sources and frame captures in RAM. The JVM uses a 128 MiB initial heap and 1 GiB maximum heap, two active processors, tiered compilation capped at level 1, and nice +8. Set `KEYHOLE_RECEIPTS` to an existing directory to retain EDN timing samples. The launcher discards temporary CPU and ArtDMX captures.

## Shared Linux result

Mean worker allocation fell from **9.778 MB to 2.062 MB per frame**, a **78.9% reduction** across the two JVMs per evaluator. All **1,600 measured ticks** matched the baseline's rich CPU output and complete ArtDMX captures, and all 640 warmup ticks committed. There were zero 500 ms worker deadline misses, held outputs, effect faults or output errors. The stock rich composition reported its `:member-writes` fallback on every measured wall tick.

| JVM order | Mean worker MB/frame | Owner p50 / p95 / p99 / max (ms) | Batch p50 / p95 / p99 / max (ms) | Owner >25 ms | Batch >25 ms |
|---|---:|---:|---:|---:|---:|
| baseline-1 | 9.778 | 37.517 / 50.885 / 67.855 / 108.284 | 12.356 / 21.014 / 28.534 / 31.663 | 200/200 | 3/200 |
| candidate-1 | 2.062 | 30.551 / 43.996 / 54.953 / 69.695 | 5.764 / 11.332 / 16.281 / 22.112 | 200/200 | 0/200 |
| candidate-2 | 2.062 | 29.690 / 44.225 / 69.571 / 92.389 | 5.411 / 9.742 / 13.957 / 17.458 | 200/200 | 0/200 |
| baseline-2 | 9.778 | 35.431 / 47.964 / 54.291 / 70.391 | 10.829 / 17.693 / 26.983 / 28.599 | 200/200 | 3/200 |

Wall and allocation each have 200 measured frames per JVM. The shared Linux run used OpenJDK 21.0.13 and the pinned sources from local mirrors with a cached offline classpath. [EDN summaries](summary.edn) · [Per-frame receipts](receipts) · [Cross-JVM byte comparisons](validation.log)
