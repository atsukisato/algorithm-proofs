# The universal constants in Lean

[Theorem 1](Hanoi/Main.lean) · [Paper](../paper/main.pdf) · [Statement check](CheckMain.lean) · [Verification script](../verify.sh)

[Hanoi.main_theorem](Hanoi/Main.lean) identifies the same lower and upper limits for every fixed $p\ge4$ on the stage scale, with

$$
0.948107<A\le0.948108,\qquad 2.301503<C\le2.301504.
$$

[Model.lean](Hanoi/Model.lean) counts legal move sequences from peg 0 to peg 1 at the least feasible length. [FrameStewartBridge.lean](Hanoi/FrameStewartBridge.lean) derives the lengths from the bundled [Frame–Stewart proof](vendor/frame-stewart/).

## Proof

The main theorem has no hypotheses. The following intermediate results supply the path structure and all finite calculations.

| Lean result | Role in the proof |
| --- | --- |
| [centralTower](Hanoi/Structure.lean) | For each fixed $p\ge5$, at sufficiently late stages the smallest disks occupy exactly one auxiliary peg at the central move. |
| [cover_of_central](Hanoi/Assemble.lean) | Three projected paths and two lists of polynomially many timestamps determine the original transfer. |
| [FourStructure.central_four](Hanoi/FourStructureTower.lean) | For four pegs the central tower exists from ten disks onward. |
| [Merge.decomposition](Hanoi/MergeCombine.lean) | The two marked halves count the four-peg observation timelines with their full multiplicities. |
| [seed_checks](Hanoi/SeedProof.lean) | For $6\le n\le9$, the kernel verifies the initial rows and the endpoint tests using the [finite recursion](Hanoi/SeedNumbers.lean). |

## Reading the statement

[Asymptotics.lean](Hanoi/Asymptotics.lean) represents each constant by the nonnegative rationals strictly below it. For a sequence of counts $Q_j$, the test for $a/b$ with $b>0$ is whether $2^{a2^j}<Q_j^b$ for some $j$. The two sequences use the four-peg count at each triangular number and the maximum over the closed interval up to the next triangular number. [Hanoi.four_peg_digits](Hanoi/DigitBounds.lean) uses the decomposition and initial rows to certify the decimal bounds by integer comparisons.

For $n=N_p(k)+r$ and $\alpha=r/W_p(k)$, Lean normalizes the integer part of $\log_2 P_p(n)$ by $2^kD_{p,k}2^\alpha$. Rounding the logarithm changes the ratio by at most $2^{-k}$. Section 5 of the paper proves the uniform equivalence $f_p(n)=2^kD_{p,k}2^\alpha(1+O_p(1/k))$.

## Verification

Run from this directory with Lean 4.36.0.

~~~sh
lake --wfail build Hanoi
lake env lean CheckMain.lean
~~~

The [full check](../verify.sh) replays the main theorem and its dependencies with Lean and con-ron. The permitted foundational principles are propositional extensionality, classical choice and quotient soundness.

The [vendored modules](vendor/frame-stewart/) retain agolkjaoi’s MIT license. [formalization.yaml](formalization.yaml) records authorship and scope.
