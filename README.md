# Push 3 encoder slot replay

Afterglow `0a8026d8decf5e93e614a8e3f339006e6e89c8d8` projects declared encoder columns and compound components. Tolglow `c4b41de0d7ec14aacd9959ef5dff0ea1e2fa8518` preserves the gaps through its Parameters projection. [Afterglow draft](https://github.com/tolgraven/afterglow/pull/204) · [Tolglow draft](https://github.com/tolgraven/tolglow/pull/1123)

The virtual source learned the addresses from synthetic User Mode messages in the same layout family used by Naut’s qualification kit. An actual Push 3 User-port recording and on-device verification remain open. [Naut qualification state](https://github.com/tolgraven/tolglow/issues/219#issuecomment-7388647883)

| Physical column | Control | Observed result |
| --- | --- | --- |
| 2 and 8 | Offset Z | Both columns read the same component. Touch and lift apply to each column independently. |
| 5 | Offset Y | This turn changes Y while the Z mapping remains held. |
| 7 | Level | This scalar follows its configured column even though it is outside the first authored bank. |
| 1, 3, 4, 6 | No shown parameter | An unmapped column stays empty. The unslotted spare encoder still works. |

`replay.clj` and `captured-layout.edn` contain the input setup. `replay.json` contains the authoritative parameter values, sampled display views and callback admission receipt. `browser.cjs` serves the configured Studio renderer on loopback and feeds those views into the production Chromium capture worker. `browser.json` records the exact DOM columns, touched states and readouts. The still and animation combine real Parameters and Room screenshots, each captured at 960 × 160. [Compound operator history follow-up](https://github.com/tolgraven/afterglow/issues/205)

## Concurrent detents

Two virtual transport callbacks arrived before the owner was allowed to tick. The second callback waited for the session lock and the command queue held only the first detent. The owner admitted the second detent after the first receipt. Both cross-component changes and two consecutive changes to the same component accumulated without overwriting a sibling value.

| Input | Before | After first receipt | After second receipt |
| --- | --- | --- | --- |
| Y, then Z | `[0.25 0.5 0.75]` | `[0.25 0.625 0.75]` | `[0.25 0.625 0.875]` |
| Y, then Y | `[0.25 0.625 0.875]` | `[0.25 0.75 0.875]` | `[0.25 0.875 0.875]` |

## Reproduce

Run the replay from the paired Tolglow checkout with its Afterglow source path configured and an absolute path to this evidence directory.

```bash
AFTERGLOW_ROOT=/path/to/afterglow lein with-profile +test run -m clojure.main "$PROOF/replay.clj" "$PROOF"
npm run studio:build
node "$PROOF/browser.cjs" "$PWD" "$PWD/resources/studio/js/main.js" "$PWD/node_modules/playwright-core"
```
