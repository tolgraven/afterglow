# Afterglow #211 capture replay

The Tolglow compiler and show owner run the same Shift encoder detent against
the reference and candidate Afterglow revisions. The sink copies the emitted
bytes into memory and compares them with the committed render output. The
replay opens no MIDI device or hardware output.

![Reference and candidate captured DMX bytes](detent.png)

![Captured before and after states](detent.gif)

[Reference replay](reference.log) · [Candidate replay](candidate.log) ·
[Prior Haze reproducer](https://github.com/tolgraven/tolglow/tree/cc4be3890ef2d745cd3d4f6a54a10be78e398094)

## What the replay checks

- The shipped Haze patch, with equivalent named and indexed block bindings.
- A vector with red before dimmer, so index 1 must follow authored order and
  resolve the 8-bit dimmer instead of the 16-bit red channel.
- Two insertion orders for shorthand maps. The compiler sorts dimmer before
  green. Index 0 follows that order and gets the 16-bit dimmer width even when
  the 8-bit green channel was entered first.
- A mixed 8/16-bit patch, then each fixture alone through instance targets. A
  16-bit detent crosses the byte boundary from `[0 255]` to `[1 0]`.
- A block's explicit base and a full-wet replace stage both displace the dry
  parameter. Nudging the displaced raw parameter keeps its stored edit and
  leaves the emitted bytes unchanged. The live output parameter also keeps an
  exact typed value of `0.123456789`.
- Unused prefab defaults and unused coordinate bindings do not turn an 8-bit
  parameter into a 16-bit control.

## Rerun

Use Java 21 and Leiningen with local clones of both repositories. The script
extracts the selected source revisions to temporary directories, leaving each
checkout untouched. It keeps Tolglow fixed at
`fc2ad9d36b7bbbf0f71f3fc0d315710581dadb92`.

```sh
bash run-replay.sh /path/to/tolglow /path/to/afterglow dde534b4618eab0747e04ef53177df9b087c9127 baseline
bash run-replay.sh /path/to/tolglow /path/to/afterglow 65c3e42f4319f18e2e6cafeb70fa545fc7d960eb candidate
```

The optional image generator reads both saved logs and uses Pillow and DejaVu
Sans on Linux. The hexadecimal revision labels and displayed decimal bytes
come from those logs.
