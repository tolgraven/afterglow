# Afterglow #213 captured replay

The replay sends one Shift detent through the Push 2 profile and the Tolglow show owner. An in-memory sink captures the output. Every captured packet is checked against the committed frame. The replay opens no MIDI or DMX device.

![Before and after DMX bytes](nested-fog-detent.png)

![Animated captured before and after states](nested-fog-detent.gif)

[Baseline raw output](baseline.jsonl) · [Candidate raw output](candidate.jsonl)

Both runs use Tolglow `fc2ad9d36b7bbbf0f71f3fc0d315710581dadb92`. The fixture has an 8-bit fog byte and a 16-bit pan pair. The replay captures 14 cases per revision, covering plain controls and nested parameter and varying chains through ordinary, named, and indexed outputs. A full replacement leaves pan fixed. An additive stage keeps its real pan dependency.

Each row records its path, reported resolution, decimal precision, and before/after bytes in the order `[fog pan-coarse pan-fine]`.

## Rerun

Use Java 21, Leiningen, and local clones containing the two commits. The script archives the selected sources in a temporary directory and leaves both checkouts intact.

```sh
TMPDIR=/dev/shm bash run-replay.sh /path/to/tolglow /path/to/afterglow bf798e99af8ff9f86a67e24d4e17ab58e0107dad baseline > baseline.jsonl
TMPDIR=/dev/shm bash run-replay.sh /path/to/tolglow /path/to/afterglow 1075237d380bf2e99b5b8787e0828c3ec0f3a3da candidate > candidate.jsonl
python3 render.py
```

Use a writable temporary directory in place of `/dev/shm` if needed. The optional image renderer uses Pillow and DejaVu Sans.
