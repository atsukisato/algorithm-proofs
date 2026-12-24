# Counting optimal solutions to the Tower of Hanoi

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- hanoi-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-lightgrey)](../docs/HANOI_RELEASE.md#palomar)
[![Hexagon unpublished](https://img.shields.io/badge/Hexagon-unpublished-lightgrey)](../docs/HANOI_RELEASE.md#hexagon)
<!-- /hanoi-badges -->

Fix distinct source and destination pegs among $p$ labeled pegs. Write $P_p(n)$ for the number of shortest move sequences that transfer a tower of $n$ disks between them.

With four pegs and ten disks, moving the six smallest disks aside, transferring the four largest and then restoring the small tower gives 648 shortest sequences. Allowing the two groups to interleave their moves gives 2,178. The proof counts all such sequences.

## Theorem 1. Universal constants

For each fixed $p\ge4$, put

$$
x=((p-2)!\,n)^{1/(p-2)},\qquad
f_p(n)=\frac{x^{p-4}2^{x-(p-3)/2}}{(p-4)!}.
$$

There exist constants $A,C$, independent of $p$, such that

$$
\liminf_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=A,\qquad
\limsup_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=C,
$$

and

$$
0.948107<A\le0.948108,\qquad 2.301503<C\le2.301504.
$$

## Proof and verification

The Frame–Stewart recurrence gives the minimum number of moves. The key counting problem is to recover the order in which moves from different parts of a shortest path occur. With four pegs the proof counts the possible orders exactly. With more pegs it bounds their contribution to the logarithm.

| Claim | Paper | Proof or check |
| --- | --- | --- |
| Shortest path lengths and decomposition | §§1–2 and Appendix A | [Length formula](lean/Hanoi/FrameStewartBridge.lean), [central tower](lean/Hanoi/Structure.lean), [four pegs](lean/Hanoi/FourStructureTower.lean) |
| Exact four-peg recurrence and initial counts for 6–9 disks | §3 | [Interleavings](lean/Hanoi/MergeCombine.lean), [initial rows](lean/Hanoi/SeedProof.lean) |
| Decimal intervals for both constants | §4 | [Integer certificates](lean/Hanoi/DigitBounds.lean) |
| Universal liminf and limsup on the stage scale | §5 | [Hanoi.main_theorem](lean/Hanoi/Main.lean), [statement and axioms](lean/CheckMain.lean) |
| Conversion to $f_p(n)$ | §5 | [Analytic argument in the paper](paper/main.pdf#page=10) |

## Reproduction

From this directory on macOS or Linux, use the [pinned Lean toolchain](lean/lean-toolchain) and Lake. The full check also needs pdfLaTeX, latexmk, leanexport, leanchecker and con-ron.

~~~sh
./verify.sh --main   # build and check the Lean statement
./verify.sh          # also build the paper, compare statements and replay the proof
~~~

The [Lean guide](lean/README.md) explains the representation of the limits and the separate Palomar specification. See the [release checklist](../docs/HANOI_RELEASE.md) for submission and badge updates.

The [vendored Frame–Stewart proof](lean/vendor/frame-stewart/) by agolkjaoi retains its MIT license. OpenAI Codex drafted most of the manuscript and assisted with the Lean proofs and verification. The author has checked and understood parts of the argument. [Formalization metadata](lean/formalization.yaml) records the contributions and review status.
