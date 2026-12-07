# Architecture migration

Afterglow owns the rendering path from ordered effect contributions to physical
fixture channels. Tolglow supplies show configuration and authored effects.

* [Adaptive effect evaluation](adaptive-keyframes.md)
* [Overdrive and spatial highlight spill](highlight-spill.md)
* [Moving volumes and fixture contact events](spatial-fields.md)
* [Native effect layers and typed transforms](native-layers.md)
* [Beam footprints and live edge tracking](beam-footprints.md)
* [Calibrated moving-head rotation after effect blending](moving-head-shaders.md#render-movement-after-effect-blending)
* [Named fixture field expressions and their GLSL layout](numeric-shader-fields.md)
* [Native execution and GPU readback for fixture fields](native-expression-shaders.md)
* [Fragment-shader video frames with typed uniforms and owned readback](shader-frames.md)
* [Predictive musical effect keyframes](effect-keyframes.md)
* [Physical output and RDM](physical-output.md)
* [Architecture review and historical fixes, 22 November 2026](https://github.com/tolgraven/tolglow/issues/1284) and the [control, import and device boundary review](https://github.com/tolgraven/tolglow/issues/1285); dated records live in Tolglow issues labelled [`record`](https://github.com/tolgraven/tolglow/issues?q=label%3Arecord+label%3A%22project%3A+afterglow%22)
* [Documentation index](https://github.com/tolgraven/tolglow/blob/master/docs/README.md)
* [Code survey, 21 November 2026 (record)](https://github.com/tolgraven/tolglow/issues/1280)
* [Functional runtime](https://github.com/tolgraven/tolglow/blob/master/docs/architecture/functional-runtime.md)
* [Rendering and acceleration](https://github.com/tolgraven/tolglow/blob/master/docs/architecture/rendering.md)
* [Shared controls and web](https://github.com/tolgraven/tolglow/blob/master/docs/architecture/control-and-web.md)
* [Implementation status and work on both projects](https://github.com/tolgraven/tolglow/issues)

The companion documentation links assume a sibling Tolglow checkout. In the
shared issue tracker, use the project labels to find work affecting Afterglow
alone or both repositories.

This change adds characterization tests and an experimental pure runtime; it
does not replace the live engine or device drivers. The old `IEffect` API, show
atoms and render loop remain. The new kernel requires callers to supply pure
steps and any worker mapper, and returns data without publishing a frame.

Run `lein test` from the project root. CI runs on Java 17, 21 and 25.
`lein test-pure` and `lein test-parity` select the namespaces in
`dev/afterglow/test_runner.clj`. The same `project.clj` supplies both classpaths.
`bin/bench` uses the benchmark profile and records the current Git revision.

Run `lein run` to start Afterglow. Packaging with `npm ci` and `lein uberjar`
builds the embedded Antora guide, API docs and Git version resources.

[Numeric effect materials](effect-blocks.md) covers shader-backed prefab stages, musical generators, geometry coordinates and inspecting intermediate values.
