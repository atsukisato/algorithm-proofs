# Frame–Stewart proof dependency

[Palomar 000099 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000099&version=1) · [Pinned source](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d) · [MIT license](LICENSE)

The 53 files under `Hanoi/` and the license are unmodified copies from agolkjaoi/frame-stewart-lean at commit `941154e5b43051f800da2db9b5345c36c0b02c5d`. The counting project builds the complete dependency graph of [HanoiAllExact.lean](Hanoi/HanoiAllExact.lean) with Lean 4.36.0 and Std. The original Mathlib wrapper, comparison targets and submission files are outside this dependency.

The proof of the registry statement uses `Hanoi.frame_stewart_exact`. The counting proof uses this move-list theorem and `Hanoi.Propagation.optimal_split_cost` for the increments. The paper also cites `Hanoi.grosu_exact` for free-endpoint paths. See [the conversion to counted paths](../../Hanoi/FrameStewartBridge.lean). The registry entry covers the upstream tower theorem. It does not certify the counting project.

To compare with the pinned [source archive](https://github.com/agolkjaoi/frame-stewart-lean/archive/941154e5b43051f800da2db9b5345c36c0b02c5d.zip), extract it and run `shasum -a 256 -c /path/to/SHA256SUMS` in the extracted repository using the manifest in this directory. The verification script checks the digests of all listed files. To preserve the original sources, Lake suppresses deprecated-name, unused-simp-argument and unnecessary-simpa warnings only for the vendor library.
