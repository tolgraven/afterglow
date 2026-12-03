# Final incoming packet loss

The four logs are from real nonblocking Linux pipes exercising the native helper’s C packet callback and writer. The adapter extracts the code from each revision and substitutes the Apple packet type and an endpoint reconciliation stub. The stub aborts if the byte-loss path touches it. This exercises the ordering without Apple frameworks or MIDI devices.

Each trial filled the native pipe, paused the callback after its final write failed, allowed the writer to drain, and then resumed the callback. The test read the loss report before closing the input. The older writer undercounts by one in both cases. The revised writer reports all losses while the input is idle. Both deliver exactly the 240 MIDI records previously enqueued with no spurious payload.

From an Afterglow checkout containing both revisions, save the two source files and use the exact regression in this command. Pass `--burst` after the test path for the second scenario.

```sh
git show 27077ddfa9f48d396befaefda2f430deecad5220:native/CoreMIDIBridge/main.c > before.c
git show 56bf4f427cd84804e47df79e33c92cd1bc9035ba:native/CoreMIDIBridge/main.c > after.c
git show 56bf4f427cd84804e47df79e33c92cd1bc9035ba:native/CoreMIDIBridge/loss_test.c > loss_test.c
python3 run.py before.c loss_test.c
python3 run.py after.c loss_test.c
```

The previous revision exits 1 and the corrected revision exits 0. For the Apple SDK build use the instructions in the candidate's native/CoreMIDIBridge/README.md.
