# Counting optimal solutions to the Tower of Hanoi

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- hanoi-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000139.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000139&version=1)
[![Hexagon 2612.07907v1](https://img.shields.io/badge/Hexagon-2612.07907v1-285ea8)](https://hexagonmath.org/2612.07907v1)
<!-- /hanoi-badges -->

Consider the Tower of Hanoi with $n$ disks and $p$ pegs, where the task is to move the whole tower from one given peg to another. [agolkjaoi (2026)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000099&version=1) proved that the Frame–Stewart strategy attains the minimum number of moves for every $p\ge3$. Here we count the move sequences that attain this minimum, treating the pegs as distinguishable, and write $P_p(n)$ for their number.

For $p=3$ there is only one such sequence, but for every $p\ge4$ the number grows explosively with $n$. We determine the order of its logarithm. For each fixed $p\ge4$,

```math
\log_2 P_p(n)=\Theta_p\!\left(n^{(p-4)/(p-2)}\,2^{((p-2)!\,n)^{1/(p-2)}}\right).
```

The constant factor does not converge. After dividing by an explicit function $f_p(n)$ of this order, the ratio keeps oscillating as $n$ grows, and the range of this oscillation, from its liminf to its limsup, is the same for every $p\ge4$.

## Theorem 1. Universal constants

For $p\ge4$ and $n\ge1$, put

```math
x=((p-2)!\,n)^{1/(p-2)},\qquad
f_p(n)=\frac{x^{p-4}2^{\,x-(p-3)/2}}{(p-4)!}.
```

There exist constants $A,C$ such that for every fixed $p\ge4$,

```math
\boxed{\displaystyle
\liminf_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=A,\qquad
\limsup_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=C.}
```

The same constants satisfy

```math
\boxed{\begin{aligned}
0.948107&\lt A\le0.948108,\\ 2.301503&\lt C\le2.301504.
\end{aligned}}
```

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
