# Indexed covered-write experiment

Afterglow PR #151 asks whether a later, opaque effect can cheaply identify earlier writes that it covers on arbitrary fixture rows. The experiment keeps validating every covered input so the show still reports a bad effect at its original row.

## Reproduce the host comparison

Use Git, Java 21, Leiningen 2.13.1 and Python 3.10 or later. Run the following in a fresh directory. The script fetches exact revisions of both projects. All output goes to a new directory and every DMX packet is captured in memory.

```sh
git clone --branch evidence/151-indexed-host-replay https://github.com/tolgraven/afterglow.git indexed-replay
./indexed-replay/run-replay.sh 256 ./comparison
```

Choose 20000 instead of 256 for the historical large-pixel rig. Both sizes include 64 moving heads. If the two repositories already exist locally, AFTERGLOW_REPOSITORY and TOLGLOW_REPOSITORY may point to their Git roots. The reference loads Afterglow's original frame and coverage code from `f972f07e`, and the candidate uses `b9c3ccd2`. Both run on Tolglow `98c7b27f`.

Each of three scenes runs for 12 deterministic ticks. The comparison covers complete ArtDMX streams, compact fields and masks, mover previews, cue state, ordered intents, reload faults and saved-show restoration. Restore creates its own epoch boundary before the next ordinary frame command. Its packet count, packet digest and model digest are compared separately. Reference and candidate must pass the same checks, including detecting a bad hidden effect and accepting its corrected version.

The raw captures retain exception class names. For cross-JVM comparison the verifier normalizes only generated anonymous function numbers in Clojure stack frames. The enclosing class and function, source file, line, method, exception type, message and scene identifiers are all compared. The per-frame JSON keeps both the raw and normalized state digests. The `marked` diagnostic reports the candidate's optimization opportunities and is intentionally compared to expectations for each scene.

## What the smaller replay measured

With 256 pixels and 64 movers, both arms matched 144 ordinary ArtDMX packets across 36 frame pairs, plus four packets for each of three restore boundaries. On the first six ticks of the overlap scene, the candidate identified 570 covered component writes per tick. The disjoint and original scenes had zero. This deterministic run measures correctness.

## Historical 20,000-pixel experiment

The original render-stage comparison fed precomputed effect results to the compositor. All 96 pairs matched across 158 universes. In the deliberately overlapping case the candidate reduced median owner CPU from 70.36 to 66.22 ms, while p95 rose from 150.16 to 252.92 ms. The disjoint case allocated 49,064 more bytes per frame. The original weighted venue had no eligible indexed writes in four sampled ticks. These historical stage samples are preserved in `historical/`, alongside the recovered stage and host drivers. The draft remains an archived experiment.

[Source PR](https://github.com/tolgraven/afterglow/pull/151) · [Original performance report and demo](https://github.com/tolgraven/tolglow/issues/306#issuecomment-7158702842)

The two historical stage packet files were byte-identical across all 12 captured frames. The first ten also matched the original published prefix digest. The bundle preserves one losslessly compressed copy of the complete packet stream (1,896 ArtDMX packets), its matching projected frame data, and the original source for regenerating them.

## Recovered full-host result

At 20,000 RGBW pixels and 64 moving heads, all three 12-tick scenes completed with 158 universes. The reference and candidate produced 5,688 identical ordinary ArtDMX packets. Three additional restore boundaries matched by packet count and SHA-256 (474 packets). For each scene, 34,538,136 serialized compact-field bytes matched by digest. Mover projections, cue state, intents and fault attribution passed their comparisons. The reports retain the ticks where unnormalized digests differed due to compiler-assigned anonymous class numbers in the fault stacks.

Only the deliberately overlapping opaque writes triggered the candidate. It marked 44,994 component writes on each of the first six ticks and zero after the upper cues ended. The disjoint and original scenes marked zero throughout. These checks cover deterministic execution and state transitions. The original timing evidence still supports holding the optimization for a demonstrated whole-show improvement.

[20,000-pixel report](20000-pixel-host-replay.json) · [256-pixel report](256-pixel-host-replay.json)
