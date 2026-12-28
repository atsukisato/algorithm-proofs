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

### 03 · [A proof of Defant's conjecture on pop-stack sorting](03-Random-pop-stack-sorting/)

<!-- popstack-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](03-Random-pop-stack-sorting/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](docs/POPSTACK_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](docs/POPSTACK_RELEASE.md#hexagon)
<!-- /popstack-badges -->

29 December 2026 · [Paper](03-Random-pop-stack-sorting/paper/main.pdf) · [Lean proof](03-Random-pop-stack-sorting/lean/PopStack/Defant.lean#L62) · [Reproduction](03-Random-pop-stack-sorting/#reproduction)

**We prove [Defant’s conjecture](https://arxiv.org/pdf/2003.05935#page=16) on pop-stack sorting.** A uniformly random permutation of $1,\ldots,n$ takes $n-o(n)$ passes on average, asymptotically matching the worst case of $n-1$.

In each pass, cut the current permutation wherever an entry is smaller than the next one. Reverse all the resulting decreasing runs simultaneously. For example, $31542$ takes two passes. The bars mark the cuts before each pass.

```math
31\mid542 \;\longrightarrow\; 1\mid32\mid4\mid5 \;\longrightarrow\; 12345
```

Let $T_n$ count the passes until the permutation is first in increasing order, with $T_n=0$ for an already sorted input. We prove

```math
\lim_{n\to\infty}\frac{\mathbb E[T_n]}{n}=1.
```

This raises the asymptotic lower bound on the normalized mean from $0.600$ (Bauer and Copenhaver, 2025) to the sharp value $1$.

| Work | Lower bound on $\displaystyle\liminf_{n\to\infty}\frac{\mathbb E[T_n]}{n}$ |
| --- | :---: |
| [Defant (2021)](https://arxiv.org/pdf/2003.05935#page=16) | 0.500 |
| [Lichev (2022)](https://arxiv.org/pdf/2212.09316#page=2) | 0.503 |
| [Bauer and Copenhaver (2025)](https://doi.org/10.1016/j.ejc.2024.104046) | 0.600 |
| **This work** | **1** |

## About this repository

The [publishing guide](PUBLISHING.md) explains how to reproduce and release each project. The [MIT license](LICENSE) covers this repository, including the manuscripts. The [Frame–Stewart sources](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/vendor/frame-stewart/) retain agolkjaoi’s MIT license.
