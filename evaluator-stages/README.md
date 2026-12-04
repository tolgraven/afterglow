# Rich-keyhole owner-stage timing

The candidate spent a median **19.71 ms** in layer composition on the rich `:member-writes` fallback. The 80 phase-timed ticks spent **77.3% of their measured elapsed time outside the worker batch** inside `afterglow.render.frame/compose-layers`. This phase was the largest measured interval in the capture. [Layer composition and routing](https://github.com/tolgraven/afterglow/blob/82f36d598577a91eccdb5c46bc70bfca1e6b713c/src/afterglow/render/frame.clj#L1670-L1713)

The replay uses the same pinned fixture, evaluator candidate, capture sink and JVM settings as the [A/B evidence](../evaluator-ab/README.md). One fresh OpenJDK 21.0.13 JVM ran two warmups followed by control, phase-timed, phase-timed and control. A rehearsal creates a new show runtime and advances 40 logical ticks at 25 ms intervals. Controls use the original owner and blocking batch stopwatches. The phase-timed condition adds entry and exit probes to actual synchronous functions. All **240 ticks** committed and matched the reference rich CPU values and each complete ArtDMX packet. There were zero worker deadline misses, held outputs, effect faults or output errors.

| Phase | Median (ms) | p95 (ms) | Share of time outside the batch |
|---|---:|---:|---:|
| Layer composition | 19.708 | 26.770 | 77.3% |
| Other time within contribution resolution | 2.331 | 4.281 | 9.7% |
| Rich values and DMX packing | 1.060 | 1.516 | 4.3% |
| Other owner work outside render and output handoff | 0.728 | 2.353 | 3.9% |
| Engine call outside the worker map | 0.388 | 0.875 | 2.6% |
| Render input preparation before engine entry | 0.242 | 0.528 | 1.1% |
| Output handoff through the capture sink | 0.037 | 0.078 | 0.3% |

The other three intervals together accounted for 0.8% of elapsed time outside the batch. Each share divides the sum for that interval by the sum of the paired per-tick differences between owner and batch time across the 80 phase-timed ticks. Phase medians and p95s use nearest rank. The packing scope includes building the rich fixture values. Unpartitioned intervals retain their enclosing boundary names. [All phases](phase-summary.tsv) · [Packing source](https://github.com/tolgraven/afterglow/blob/82f36d598577a91eccdb5c46bc70bfca1e6b713c/src/afterglow/render/frame.clj#L948-L958)

The four measured rehearsals had outside-batch medians of **23.945, 26.645, 23.935, and 24.390 ms** in run order. One phase-timed rehearsal stayed near the controls and one ran slower. The timings describe this instrumented, unpaced capture and include any pauses that occurred inside the respective intervals. [Trial timings](trial-summary.tsv) · [Per-tick receipt](receipt.edn)

## Reproduce

Use HotSpot JDK 21 and Leiningen 2.13.1 or later, or a cached classpath. The launcher uses the sibling `evaluator-ab` source and checks the candidate evaluator blob. It accepts local Git mirrors and offline dependencies through the environment options in the [A/B launcher](../evaluator-ab/run.sh). Use a writable temporary directory for disposable sources and captures.

```sh
./run.sh stage-receipt.edn
```
