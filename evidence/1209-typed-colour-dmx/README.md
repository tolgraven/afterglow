# Typed colour DMX parity

Five hardware-free probes call Afterglow’s frame resolver for one RGB fixture on
universe 1. The figures compare captured DMX bytes and exception data with typed
layers enabled and with the general compositor forced. The GIF highlights the
groups in sequence and uses the same values as the PNG. [Tolglow #1209](https://github.com/tolgraven/tolglow/issues/1209)

![Captured DMX and fault outcomes. Before and after red bytes are 26 to 25 for all three near-one cases and 128 to 0 for positive underflow. Compact HDR changes from a dimmer byte of 255 to a long-overflow fault from lower-2.](dmx-parity.png)

| Input | Typed enabled before | Typed enabled after | Forced general |
| --- | ---: | ---: | ---: |
| Near-one member opacity | Red 26 | Red 25 | Red 25 |
| Near-one lower batch opacity | Red 26 | Red 25 | Red 25 |
| Near-one lower assignment opacity | Red 26 | Red 25 | Red 25 |
| Positive lower backdrop opacity | Red 128 | Red 0 | Red 0 |
| Compact HDR scalar overflow | Dimmer 255 | `long overflow` from `:lower-2` | `long overflow` from `:lower-2` |

The near-one input is the exact ratio `999999999999999999999999/1000000000000000000000000`.
The tiny positive input is the Clojure decimal literal `1E-400M`. Both opacity
results hold in rich and compact output. The HDR case already throws the same
attributed fault in rich output at baseline.

The two raw JSON files preserve both output modes, all four fixture bytes
in red/green/blue/dimmer order, rich colour values, and exception data. The
general outcomes match across the two captures. [Baseline JSON](baseline.json) ·
[Candidate JSON](candidate.json) · [GIF](dmx-parity.gif)

## Reproduce

Both captures used OpenJDK 21.0.13. The capture baseline and its published
merge commit have the identical tree
`21a1f275a5f5ce5826e579f0f3cffcd9923711c9`.
[Capture baseline](https://github.com/tolgraven/afterglow/commit/b9e79ca3d5631f72adf602e5de284e0b4c51eb11) ·
[Published baseline](https://github.com/tolgraven/afterglow/commit/82cbf2bcd52a5a98b956b47ed252f37165c15b93) ·
[Candidate](https://github.com/tolgraven/afterglow/commit/cfa786f2dd8a298cce1c2460106b6e24dfb733ee)

Set `AFTERGLOW_REPO` to your local Afterglow clone and run this from the
evidence directory. Leiningen supplies the classpath for each revision.

```bash
evidence_dir=$PWD
capture_dir=$(mktemp -d)
while read -r arm revision; do
  git -C "$AFTERGLOW_REPO" worktree add --detach "$capture_dir/$arm" "$revision"
  (
    cd "$capture_dir/$arm"
    java -Djava.awt.headless=true -cp "$(lein classpath)" clojure.main \
      "$evidence_dir/repro.clj" "$revision" "$evidence_dir/$arm.json"
  )
done <<'REVISIONS'
baseline b9e79ca3d5631f72adf602e5de284e0b4c51eb11
candidate cfa786f2dd8a298cce1c2460106b6e24dfb733ee
REVISIONS
git -C "$AFTERGLOW_REPO" worktree remove "$capture_dir/baseline"
git -C "$AFTERGLOW_REPO" worktree remove "$capture_dir/candidate"
rmdir "$capture_dir"
```

With Python 3, Pillow 13.0.0 and the DejaVu Sans fonts installed, run
`python3 render.py` to regenerate the two media files from the JSON.
