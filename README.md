# Push 3 gradient editor recovery

The replay compares two different points in the project.

* Afterglow `48b9c034216fe75693fddf31f31f06547d21c3b5` contains the archived editor from draft #150. The replay uses its actual device profile, decoder, synthetic MPE member channels, command dispatcher and in-memory show model. Two of its original tests passed with 26 assertions.
* Tolglow `6f8342973b28aa8f3b33e015154ccbd8be52eb8c` with its paired Afterglow `0258712873bd04bc8aeced2a44b0ad29095fee27` validates the same gradient and color types. Its stock Push 3 encoder overlay opens for the positive-control beat-ratio and XYZ inputs. Both color inputs return no overlay.

Holding two pads on the archived editor creates independent stops at 0 and 1. Bending and sliding the first voice leaves the second stop unchanged. Bending and sliding the second leaves the first unchanged. Stored show state holds its original color through the draft. Lifting the encoder sends one parameter write. The late release produces no second write. Tapping the released pad again launches its ordinary cue.

![Recorded draft and stored values during two-pad editing](gradient.png)

The historical replay also demonstrates an integration requirement. It committed the gradient with **no display sink installed**. The released chooser has a presentation acknowledgement so a pad is interpreted against the controls shown to the performer. Bringing back the prototype requires carrying the captured MPE voice through that path and testing one shared undo step. The archived replay counts commands and does not exercise Tolglow’s undo history. Its addresses and gestures are synthetic. Physical input, LEDs and finger calibration still require hardware evidence.

## Reproduce

With local clones containing the three commits, a JDK and Leiningen, run the replay.

```sh
AFTERGLOW_REPO=/path/to/afterglow TOLGLOW_REPO=/path/to/tolglow ./run.sh /tmp/push-gradient
```

The runner extracts the pinned source trees into a new temporary directory. The old profile uses its own test transport. The released comparison exercises the stock encoder callback against a running-instance model with valid parameter schemas. Both JSON files record the results. The archived capture also lists every input message, each draft and stored value, and the operations recorded to that point. The figure interpolates the recorded linear RGB stops before converting to display sRGB. Both images were generated from the replay data.
