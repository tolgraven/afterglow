# Capture GC causes and allocation stacks

Run the pinned replay with an existing directory as the destination for private recordings.

```sh
mkdir -m 700 worker-recordings
TOLGLOW_1016_GC_OUTPUT="$PWD/worker-recordings" ./run.sh
```

The launcher gives the raw JFR a new private subdirectory and prints the file path locally. Keep that recording and the complete console output inside the capture workspace. A shareable receipt needs only the source pins, JVM settings, trial and frame numbers, durations, GC event fields, and aggregate allocation stacks reviewed against the pinned public fixture.

The opt-in capture runs the same five unforced rich-keyhole trials, with up to 40 frames per trial, the stock 500 ms executor deadline, and the in-memory ArtDMX sink. It omits the forced park from this recording. The recording begins before fixture setup and retains up to 8 MiB. It enables the GC collection, heap summary and stack-traced allocation sample events along with the original pause and wait events. Allocation sampling uses a 150-events-per-second throttle. The additional recording has its own instrumentation cost.

The analyzer intersects recorded stop-the-world pauses with each available executor budget window through the actual timeout decision. It joins pause, collector name, JVM trigger and before/after heap use by GC ID. A trace-disabled miss can lack an executor window. If no pause crosses an observed deadline, the analyzer reports the longest recorded pause as a capture check.

The analyzer ranks allocation sample weights over the second before the start of the matched collection cycle. It falls back to pause start when that cycle start is unavailable. It includes every sampled application thread and assigns a weight to an effect only when the current and previous samples fall in the same tracked worker call. The analyzer discards each thread's first sample in a ranking window because its weight can carry in allocations from before the window. A separate ranking covers stock executor threads across the full recording. The public stack summaries contain class and method names and omit file paths, Java thread identifiers and wall-clock times. Sample weights estimate allocation pressure. They do not identify an individual allocation that caused a collection.

## Shared Linux capture

One bounded launcher run committed all 200 unforced frames. Every instrumented pass matched the trace-disabled ArtDMX payloads. The longest recorded JVM pause was 52.10 ms, for a G1 remark whose matched collection event reported `CodeCache GC Threshold`. The remark began 107.72 ms into that cycle. The final ranking was checked offline against the retained recording. An offline check placed a synthetic deadline inside that recorded pause to verify the interval calculation. No timeout recurred in the fixture. The earlier 2.25-second miss, the original concert failure, and physical-host timings still have separate evidence requirements. [Curated receipt](gc-capture.edn)
