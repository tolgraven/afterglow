# Push 3 compound encoder history

Product revisions tested together

| Project | Commit | Draft |
| --- | --- | --- |
| Afterglow | `c444567918170cd561996f2a462e61d4a62977c7` | [#207](https://github.com/tolgraven/afterglow/pull/207) |
| Tolglow | `119ae271e48cdedee9b55f81a0e14c550225d8f8` | [#1129](https://github.com/tolgraven/tolglow/pull/1129) |

The Push 3 User Mode test injects synthetic MIDI packets into the production device session and show owner. Physical hardware remains unverified. The five-frame GIF reconstructs the release and disconnect sequences from the committed owner receipts and embeds two Chromium captures of the production Studio panel. The screenshots use the owner projections from the recorded commit and Undo, with their synthetic runtime ID replaced by a stable evidence label. [Afterglow #205](https://github.com/tolgraven/afterglow/issues/205)

![Virtual MIDI replay of independent X and Y gestures, Accent restoration, Undo and disconnect](compound-encoder-replay.gif)

| Input to the owner | Committed XYZ | Result |
| --- | --- | --- |
| Ordinary Y and Accent X each turn once | `[0.375 0.625 0.75]` | Two live previews |
| A pending Y turn and both lifts arrive before the next tick | `[0.25 0.75 0.75]` | X restored, one Y edit committed |
| Trusted Undo | `[0.25 0.5 0.75]` | History returned to its root |
| Independent disconnect replay with both encoders still held | `[0.25 0.625 0.75]` | X restored, Y committed, no open gestures |

![Studio after both lifts, with the committed Y edit selected](studio-committed-y.png)

![Studio after Undo, with History start current and the Y edit available for redo](studio-after-undo.png)

`replay.clj` runs the paired Tolglow regression and logs packets and receipts. Pass an absolute evidence directory as its first argument to export both Studio projections. `disconnect.clj` runs the separate disconnect capture. `compound_history.cljs` is the loopback mount entry point for the production Studio panel. To capture both projections, run `browser.cjs` with the directory containing the compiled mount bundle, Tolglow’s `resources/studio` directory and the local `playwright-core` module path. `make_demo.py` builds the GIF from the two screenshots and replay receipts using Pillow and DejaVu Sans.

The owner rejected an untrusted cancel as `operator-required`. Both release receipts and both disconnect receipts were accepted. Chromium verified the `offset · component 2` label, the values `0.5` and `0.75`, the guarded Undo request and the retained Y edit after Undo. [MIDI release log](replay.log) · [Disconnect log](disconnect.log) · [Chromium receipt](browser.log)

The final Afterglow control and runtime engine run passed 379 tests and 5,003 assertions. The final Tolglow owner and waveform run passed 45 tests and 692 assertions. The review regression checks cover a detent stopped at a numeric bound, return to the starting component value, and preservation of modulation holds when a component edit records no history on release or save. [Afterglow control log](afterglow-control.log) · [Tolglow owner and waveform log](tolglow-focused.log)
