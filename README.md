# Algorithm proofs

Research notes, proofs and reproducible checks for algorithms and data structures by Atsuki Sato.

## Results

### 05 · [Half-selection networks with leading coefficient one](05-Half-selection-networks/)

<!-- half-selection-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](05-Half-selection-networks/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](docs/HALF_SELECTION_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](docs/HALF_SELECTION_RELEASE.md#hexagon)
<!-- /half-selection-badges -->

29 December 2026 · [Paper](05-Half-selection-networks/paper/main.pdf) · [Lean proof](05-Half-selection-networks/lean/HalfSelection/Main.lean) · [Proof guide](05-Half-selection-networks/lean/README.md) · [Reproduction](05-Half-selection-networks/#reproduction)

**A fixed network can separate the two halves using $n\log_2 n+O(n)$ comparators.** We improve the leading coefficient in the size upper bound to one, with no depth restriction.

**Problem setting.** A comparator sends the smaller and larger of two keys to designated wires. All comparisons and connections are fixed before the input is known. Put the smallest $n/2$ keys on the left and the largest $n/2$ on the right, in any internal order. For example, $(2,1,3\mid 6,4,5)$ is a valid output for $(4,1,3,6,2,5)$. Let $H(n)$ be the smallest number of comparators that suffices for every input.

**Theorem 1.** There is an absolute constant $C$ such that for every even $n\ge2$,

```math
H(n)\le n\lfloor\log_2 n\rfloor+Cn.
```

**Leading coefficients**

| Source | Upper bound on the number of comparators | Coefficient of $n\log_2 n$ |
| --- | --- | --- |
| [Pippenger (1990), Section 6](https://www.cs.ubc.ca/sites/default/files/tr/1990/TR-90-12.pdf#page=14) | $(2+o(1))n\log_2 n$ | $2$ |
| Jimbo and Maruoka ([1992](https://doi.org/10.1007/3-540-56279-6_69), [1996](https://doi.org/10.1137/S0097539793248329)) | $cn\log_2 n+O_c(n)$ | Any fixed $c>3/\log_2 3$ |
| **This work** | **$n\log_2 n+O(n)$** | **$1$** |

The first row follows the technical report. The [project overview](05-Half-selection-networks/#leading-coefficients) explains the logarithm conventions and the additional depth guarantee in the second row. Lean proves the size bound, preservation of the input multiset and separation for every linear order, including ties.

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

## About this repository

The [publishing guide](PUBLISHING.md) explains how to reproduce and release each project. The [MIT license](LICENSE) covers this repository, including the manuscripts. The [Frame–Stewart sources](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/vendor/frame-stewart/) retain agolkjaoi’s MIT license.
