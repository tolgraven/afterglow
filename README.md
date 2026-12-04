# Rich colour compositor review captures

These images use the installed Afterglow `88740466bd860c26158aac2369a269d41811e64c` and the Tolglow fixture at `8614025ae58d496b9a1fa56b96f9595a8f205941`. The replay runs the existing show with rich output, two workers, 192 RGB fixtures and a white-only fixture. The fixture panels compare the wash alone with the same wash under the moving keyhole at 60% and 100% modifier opacity. [Tolglow #908](https://github.com/tolgraven/tolglow/issues/908)

![Frame 20 showing a wash, a softened keyhole at 60%, and two deeper dark bands at 100%](fixture-capture.png)

Each cell in the still shows the exact eight-bit RGB triplet from the captured ArtDMX at the fixture's grid position. The white-only fixture held its wash byte at 102. The GIF replays all 40 captured frames at 100 ms per frame, four times slower than the logical show clock, and uses a reduced GIF palette. [View the GIF](fixture-capture.gif)

![Synchronous show-tick timing against a 25 ms budget, with 158 of 160 typed ticks and zero of 160 general ticks within budget](whole-tick-timing.png)

The timing chart uses measured `show/tick!` milliseconds on a Linux/JDK 21 capture-sink replay. Each route ran two 40-tick passes per opacity. Typed composition hit the 25 ms budget in **158/160** ticks, compared with **0/160** on the general path. The typed route missed one tick at each opacity, with a 69.12 ms maximum at 60%. For all seven qualified fixture cases, candidate and pinned reference rich values, target order and full ArtDMX packets matched. Timing covers synchronous show work and the in-memory capture sink.

## Regenerate the images

The pinned installed replay includes the three `.artdmx` captures and `candidate.edn`. Run with Python 3.10+ and Pillow. The renderer checks every packet header, both candidate packet digests and the wash-only stream hash before drawing. [Replay and source captures](https://github.com/tolgraven/tolglow/tree/6cb5a0a5f5a3294e3c73766bb98f4d9fe4916dd3)

```sh
python render_evidence.py \
  --capture-dir capture \
  --candidate-edn candidate.edn \
  --candidate 88740466bd860c26158aac2369a269d41811e64c \
  --wash-sha256 2e0f747ba8b31be22255cd82390fb5a04d7039a4113dca8c35da4fb73c280f7f \
  --output .
```
