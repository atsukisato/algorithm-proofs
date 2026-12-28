# Algorithm proofs

Research notes, proofs and reproducible checks for algorithms and data structures by Atsuki Sato.

## Results

### 01 · [Counting optimal solutions to the Tower of Hanoi](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/)

<!-- hanoi-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/README.md)
[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-25-000139.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000139&version=1)
[![Hexagon 2612.07907v1](https://img.shields.io/badge/Hexagon-2612.07907v1-285ea8)](https://hexagonmath.org/2612.07907v1)
<!-- /hanoi-badges -->

25 December 2026 · [Paper](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/paper/main.pdf) · [Lean theorem](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/Hanoi/Main.lean) · [Reproduce the checks](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/#reproduction)

For every fixed number of pegs $p\ge 4$, the normalized logarithm of the number of shortest solutions has the same liminf $A$ and limsup $C$, with $0.948107<A\le0.948108$ and $2.301503<C\le2.301504$.

Lean proves both limits on the stage scale and certifies the decimal intervals. Section 5 of the paper converts the stage scale to the continuous normalization.

### 02 · [Approximate membership with bounded deletions](02-Approximate-membership-with-bounded-deletions/)

<!-- amq-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](02-Approximate-membership-with-bounded-deletions/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](docs/AMQ_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](docs/AMQ_RELEASE.md#hexagon)
<!-- /amq-badges -->

28 December 2026 · [Paper](02-Approximate-membership-with-bounded-deletions/paper/main.pdf) · [Bounds by deletion budget](02-Approximate-membership-with-bounded-deletions/#bounds-by-deletion-budget) · [Lean theorem](02-Approximate-membership-with-bounded-deletions/lean/AMQ/Main.lean) · [Reproduce the checks](02-Approximate-membership-with-bounded-deletions/#reproduction)

For capacity $n$, false-positive probability $\varepsilon=o(1)$ and universe size $u=\omega(n/\varepsilon)$, put $L=\log_2(1/\varepsilon)$. A lifetime budget of $D$ deletions permits $nL+o(n)$ bits exactly when $D=o(n/L)$. The full $n\log_2 e$ excess is necessary for $D=\omega(n/L)$.

Lean proves both bounds of Theorem 1 for arbitrary deletion budgets, including the three asymptotic regimes.

### 03 · [Random pop-stack sorting takes nearly n passes](03-Random-pop-stack-sorting/)

<!-- popstack-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](03-Random-pop-stack-sorting/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](docs/POPSTACK_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](docs/POPSTACK_RELEASE.md#hexagon)
<!-- /popstack-badges -->

29 December 2026 · [Paper](03-Random-pop-stack-sorting/paper/main.pdf) · [Lean theorems](03-Random-pop-stack-sorting/lean/PopStack/Defant.lean) · [Reproduction](03-Random-pop-stack-sorting/#reproduction)

For a uniformly random permutation of size $n$, the mean number of deterministic pop-stack passes is asymptotic to $n$, as conjectured by Defant. For every fixed $0<\varepsilon<1$, the probability of finishing in at most $(1-\varepsilon)n$ passes is $\exp(-\Theta_{\varepsilon}(n))$.

Lean proves the mean limit, both exponential bounds and convergence of the normalized time in probability and in every finite $L^p$ for $p\ge 1$.

## About this repository

The [publishing guide](PUBLISHING.md) explains how to reproduce and release each project. The [MIT license](LICENSE) covers this repository, including the manuscripts. The [Frame–Stewart sources](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/vendor/frame-stewart/) retain agolkjaoi’s MIT license.
