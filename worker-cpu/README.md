# Rich-keyhole worker CPU replay

This hardware-free replay pairs Tolglow 8d753f839344f0b9fe7f09784648443432f6b8cf with the merged Afterglow [#215](https://github.com/tolgraven/afterglow/pull/215) timing probe at 82f36d598577a91eccdb5c46bc70bfca1e6b713c. It runs the existing rich-keyhole fixture through the stock owner, its 500 ms worker deadline and the in-memory ArtDMX capture.

## Run

Install a HotSpot-based JDK 21, Git 2.38 or later and Leiningen 2.13.1 or later. Source and Maven access are needed for the first run.

```sh
git clone --single-branch --branch media/effect-worker-timeout-1016 \
  https://github.com/tolgraven/afterglow.git worker-evidence
cd worker-evidence/worker-cpu
./run.sh
```

The launcher fetches the exact revisions into a writable temporary directory, runs with two active JVM processors at nice +8 and a 128 MiB initial heap and 1 GiB maximum heap, and removes the temporary sources and JFR when finished. With GNU timeout installed as timeout or gtimeout, it bounds the measured JVM to 145 seconds. Run ./run.sh --help for Java selection, source mirrors and use of a populated Maven cache.

## What the replay measures

The five unforced trials attempt 40 frames each. One keeps the stock trace disabled, one enables the stock trace only, and three add worker sampling. Completed passes compare their actual ArtDMX packets with the trace-disabled pass. A busy host can produce a genuine timeout. Look for a :timeout entry with a natural trial label. The forced park runs last after serial setup. Its expected timeout uses the real executor and checks that frame 10's exact packets are held.

The sampler checks active workers about every 20 ms, plus at callable entry and exit. It joins CPU, allocated bytes and thread state to the stock job key. Only reads that end before the timeout decision contribute to its lower bounds. The CPU upper bound allows full CPU use during the unobserved tail and the initial counter read. The JFR summary intersects GC pauses and recorded worker waits with the batch window. A worker park can include its pool idle time after that job returns. Treat off-CPU time without a matching event as unattributed. The byte comparison checks behavior with instrumentation.

## Reference capture

[The compact receipt](reference.edn) records one shared Linux capture. All 200 unforced frames committed. The cold batch took 109.83 ms, with 28.54 ms of batch-overlapping GC pause. Keyhole spent 33.41–41.07 ms on CPU over 99.84 ms, and wash spent 44.23–55.18 ms over 106.00 ms. Both allocated at least 5 MB during their sampled windows. The remaining off-CPU time was unattributed.

In the forced control each worker had about 508.60 ms of overlapping ThreadPark, with all 46 scheduled state samples WAITING. Each used less than 0.38 ms of observed CPU through its last pre-decision sample. All unforced frames finished within budget, leaving the previous misses unattributed. [Tolglow #1016](https://github.com/tolgraven/tolglow/issues/1016)

## Launcher validation

A separate shared Linux launch used the public source pins and an offline Maven cache from an unrelated working directory containing spaces. The [validation receipt](validation.edn) records three unforced 500 ms misses, two with CPU and JFR correlation. The VM's one-minute load was 7.86 near the end of that check. That reading describes aggregate load.

- In sampled trial 2, frame 4, both jobs entered by 62.28 ms. One JFR stop-the-world GC phase occupied 2,248.69 ms of the batch window and crossed the 500 ms deadline. The owner made its timeout decision at 2,467.83 ms. The sampler gap spans the pause, so the GC event supplies the attribution. This is one pause measurement. Worker parks may overlap it.
- In sampled trial 3, frame 1, the unfinished wash worker spent at most 46.29 ms on CPU over 496.67 ms. No GC pause overlapped that batch in the retained JFR summary. The off-CPU delay remains unattributed.
- In the trace-only trial, keyhole was still running when frame 3 timed out. This trial supplied job timestamps and no matched CPU samples. The cause remains open.

The replay uses the JVM's default collector policy. A fresh launch on the same Linux host with the same JVM arguments reported G1. The original receipt retains the GC phase duration and overlap. The paused collection's exact trigger and collector metadata are unavailable from that receipt. The earlier CI and physical-host cases remain open.
