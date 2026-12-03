# Isolated fixture-origin query timing

Four fresh JVMs ran serially through the shared workspace lock in A1/B1/B2/A2 order. A loaded the original Afterglow geometry and B loaded the reviewed scratch overlay. Each JVM used Debian OpenJDK 21.0.13 on Linux x86-64 on a Xeon Platinum 8573C, a 768 MiB Serial GC heap, ordinary tiered compilation and one JVM-visible processor. The cgroup CPU budget was four processors. Each trial ran 80 warmup and 100 measured batches of four live sphere origin queries, cycling through four admitted poses from the weighted replay. The code used the same prepared rig and original X-index windows on both sides. Timed work included origin membership-set construction. [Tested revisions](SOURCE.md) · [Frozen fixture and shape input](origins.edn)

| Calling-thread CPU, ms | A1 | B1 | B2 | A2 |
| --- | ---: | ---: | ---: | ---: |
| Four physical origin queries p50 | 3.915 | 3.572 | 2.481 | 4.149 |
| Four physical origin queries p95 | 6.815 | 4.623 | 3.535 | 6.575 |
| Primitive nested-hypot control p50 | 3.676 | 5.171 | 3.873 | 4.025 |
| Nonidentity translation control p50 | 3.908 | 5.864 | 4.297 | 4.111 |
| Cgroup throttled periods | 6 | 2 | 0 | 0 |

Both candidate query medians and p95 values were below both reference arms. The pooled calling-thread CPU median was 3.985 ms before and 2.976 ms after. The pooled p95 was 6.747 ms before and 4.195 ms after. The primitive nested-hypot control ran the same comparison code in every arm. Its pooled median moved from 3.817 to 4.677 ms. The nonidentity translation control retained the original distance calculation and moved from 3.991 to 4.767 ms. The controls varied, and the A1 and B1 processes recorded throttling. Treat the observed 0.34 and 1.67 ms median reductions across adjacent A/B pairs as this run's range. All three cases had identical hit-count trajectories across all four JVMs. Pooled median query allocation increased by 2,848 bytes from 624,920 to 627,768 bytes per four-query batch. [A1](timing/A1.edn) · [B1](timing/B1.edn) · [B2](timing/B2.edn) · [A2](timing/A2.edn)

The timing covers a single substage with prepared geometry. The fixed-step show replay establishes full-output parity. Live producer deadlines, optical sampling costs and Mac throughput remain unmeasured by this trial. [Show parity](parity.edn) · [Naut's separate stage measurement](https://github.com/tolgraven/tolglow/issues/387#issuecomment-7388116068)
