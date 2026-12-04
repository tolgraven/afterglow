# Compiled IR evaluator microbenchmark for Afterglow #217

The source snapshots are from Afterglow baseline
`3261bae1095ad10cc54da229b08ed29c85299542` and candidate
`27ed5055fdd1b3dcc9ffcbe6c2d6a7b17a56a927`. The only difference under
`src/` is `afterglow/render/ir.clj`. The benchmark compiles every expression
through `ir/compile-expression`, then measures calls to the resulting evaluator
over 256 prebuilt environment maps. It checks the exact number classes and raw
double bits of every scalar and vector component in every environment. A checksum
consumes the evaluated outputs during timing.

## Workloads

- **Scalar sine** uses the lowered stock sine LFO and pure-double arithmetic.
- **Scalar fog** lowers the stock fog transmission block and applies it to a
  captured dimmer. It exercises unary, binary, and ternary evaluation.
- **Scalar exact** folds and bounds a captured Ratio level, preserving generic
  Clojure numeric arithmetic and the output type.
- **Scalar four add** sums two captured levels and two scalar constants.
- **RGB constructor** constructs three channels from captured scalar inputs.
- **Scalar partial max** calls the unchanged fused partial-max blend evaluator
  with three scalar parameter leaves. It provides a compiled scalar control.
- **RGB gel** lowers the stock color gel, including scalar bounds broadcast
  over a vector and vector-vector multiplication.
- **RGB mix** mixes two captured RGB colors by a scalar wet/dry amount.
- **RGB water/fog** lowers the stock through-water, gel and fog blocks into one
  RGB expression using charted surface coordinates with world-position fallbacks.

## Recorded results

Each workload pools 240 measured batches per revision, with 51,978,240 total
timed evaluations across all four forks. The CPU columns report nanoseconds per
evaluation. Allocation reports bytes per evaluation.

| Workload | Allocation p50 | CPU p50 | CPU p95 | CPU p99 |
| --- | ---: | ---: | ---: | ---: |
| scalar-sine | 5,864 → 272 | 2,214 → 288 | 2,491 → 1,457 | 2,950 → 1,694 |
| scalar-fog | 6,880 → 432 | 2,657 → 313 | 3,237 → 398 | 4,735 → 558 |
| scalar-exact | 2,935 → 1,031 | 1,287 → 453 | 1,583 → 539 | 2,085 → 813 |
| scalar-four-add | 1,400 → 416 | 593 → 178 | 738 → 253 | 896 → 378 |
| rgb-three-construct | 2,040 → 680 | 951 → 367 | 1,101 → 486 | 1,179 → 688 |
| scalar-partial-max | 1,552 → 1,552 | 666 → 656 | 1,170 → 871 | 1,297 → 1,327 |
| rgb-gel | 6,720 → 1,336 | 3,011 → 900 | 4,391 → 1,367 | 5,463 → 1,747 |
| rgb-mix | 4,008 → 1,232 | 1,853 → 709 | 2,335 → 853 | 3,285 → 1,484 |
| rgb-water-fog | 42,368 → 3,664 | 18,567 → 3,056 | 31,603 → 5,182 | 42,497 → 6,567 |

All nine output signatures matched across both pairs. All eight changed
workloads used fewer bytes at p50, p95 and p99 in each pair. The unchanged
partial-max control had the same pooled allocation distribution. Its CPU
p99 moved in both directions across the two pairs.

[Raw samples and summary](raw/)

## Reproduce

Use HotSpot JDK 21 and the Clojure 1.12.7, spec.alpha 0.5.238, and
core.specs.alpha 0.4.74 JARs. Set `CLOJURE_CP` to their colon-separated absolute
paths. Pass the source roots that contain `afterglow/render/ir.clj`.

```sh
git clone --single-branch --branch evidence/217-cpu-operand-allocations \
  https://github.com/tolgraven/afterglow.git
cd afterglow

sources=$(mktemp -d)
mkdir "$sources/base" "$sources/head"
git archive 3261bae1095ad10cc54da229b08ed29c85299542 src | tar -x -C "$sources/base"
git archive 27ed5055fdd1b3dcc9ffcbe6c2d6a7b17a56a927 src | tar -x -C "$sources/head"

CLOJURE_CP='/path/clojure-1.12.7.jar:/path/spec.alpha-0.5.238.jar:/path/core.specs.alpha-0.4.74.jar' \
  ./evidence/217-cpu-operand-allocations/run-pair.sh \
  "$sources/base/src" "$sources/head/src" "$sources/raw"
```

The fixed JVM options are recorded with every fork. The runner starts four fresh
JVMs sequentially in baseline, candidate, candidate, baseline order. Each
adjacent pair uses the same workload order, reversing the order in the second
pair. Each workload gets 40 warmup batches of 12,032 calls and then 120 measured
batches of 12,032 calls per fork. Adjust `WARMUP_BATCHES`, `SAMPLE_BATCHES`,
`CALLS_PER_BATCH`, or `JAVA_BIN` through the environment if needed.

Raw TSV files hold wall time, current-thread CPU time, current-thread allocation,
and an output check for each batch. The summary gives nearest-rank p50, p95
and p99 as per-evaluation rates from these batches. Batch tails are aggregate
rates. The numbers include walking the prebuilt input maps and consuming values,
and cover evaluator calls only. Allocation excludes worker threads. Timing
depends on local JVM profiles, scheduling, and garbage collection.
