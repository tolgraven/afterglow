# Replay the keyframe column validator comparison

This bundle reproduces the captured lighting outputs for Afterglow PR #111. It contains the original 369-frame input, the replay driver and the validator patch. Each run exports pinned Afterglow source (4463c67c4158d02cee39041abb25bc2f230a2999) into a temporary directory, then runs the reference and the candidate in separate JVMs using an in-memory sink.

With Git, Java 21, Leiningen, Bash, patch and Python 3 installed, run the following. Choose a new output directory for each run.

```sh
git clone --branch evidence/111-portable-keyframe-replay https://github.com/tolgraven/afterglow.git keyframe-replay
./keyframe-replay/run-replay.sh keyframe-replay ./replay-output
```

Leiningen resolves the pinned project's dependencies. An offline checkout can supply its matching resolved classpath in AFTERGLOW_CLASSPATH_FILE. The driver validates the archived input, compares the results byte for byte and checks the packed DMX, native output and trace against the November capture hashes. Each output directory contains both JVM logs and the full capture for each arm.

The original M4 trial saw fewer fresh frames with the candidate despite reduced allocation. This deterministic replay verifies output equivalence. The live performance decision remains open.

[Original allocation, bytecode, and replay receipts](https://github.com/tolgraven/afterglow/tree/935a6fffba32b4d4f3c10242d95e2850d28ab5af) · [Physical M4 results](https://github.com/tolgraven/tolglow/issues/387#issuecomment-7118716566) · [Draft PR](https://github.com/tolgraven/afterglow/pull/111)
