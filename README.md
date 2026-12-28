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

### 04 · [Sorting by length-weighted reversals for all exponents](04-Sorting-by-length-weighted-reversals/)

<!-- reversals-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](04-Sorting-by-length-weighted-reversals/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](docs/REVERSALS_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](docs/REVERSALS_RELEASE.md#hexagon)
<!-- /reversals-badges -->

29 December 2026 · [Paper](04-Sorting-by-length-weighted-reversals/paper/main.pdf) · [Lean proof](04-Sorting-by-length-weighted-reversals/lean/Reversals/Main.lean) · [Fixed exponents](04-Sorting-by-length-weighted-reversals/lean/Reversals/Fixed.lean) · [Reproduction](04-Sorting-by-length-weighted-reversals/#reproduction)

**The worst-case order is determined for every fixed exponent.** In the range $0<\alpha<1$, we raise the lower bound from $\Omega(n)$ to $\Omega_\alpha(n\log n)$, matching the upper bound in [Bender et al.](https://www3.cs.stonybrook.edu/~bender/pub/JCSS08-reversal.pdf#page=3).

**Problem setting.** Reverse one contiguous interval of a permutation at a time. A reversal of length $\ell$ costs $\ell^\alpha$. For example, $3124\to2134\to1234$ costs $3^\alpha+2^\alpha$. Let $B_\alpha(n)$ be the maximum over all input permutations of their minimum total sorting cost.

**Theorem 1.** For $n\ge2$ and $\alpha\ge0$, with constants independent of both parameters,

```math
B_\alpha(n)\asymp
\begin{cases}
 n\left(1+\alpha\log n\min\left\{\log n,\dfrac{1}{1-\alpha}\right\}\right)
     & 0\le\alpha\le1,\\[6pt]
 n^\alpha\min\left\{\log n,\dfrac{1}{\alpha-1}\right\}^{2}
     & 1<\alpha\le2,\\[6pt]
 2^\alpha n^2 & \alpha>2.
\end{cases}
```

Here $\log=\log_2$ and $1/(1-\alpha)=+\infty$ at $\alpha=1$. The same bounds hold in expectation and, with probability $1-\exp(-\Omega(n))$, for the same uniform random permutation simultaneously for all exponents.

**Consequences for fixed exponents**

| Fixed exponent | Worst-case cost | Matching bounds |
| --- | --- | --- |
| $\alpha=0$ | $\Theta(n)$ | Classical, see [Section 5](04-Sorting-by-length-weighted-reversals/paper/main.pdf#page=5) |
| **$0<\alpha<1$** | **$\Theta_\alpha(n\log n)$** | **This work** |
| $\alpha=1$ | $\Theta(n\log^2 n)$ | [Kozma (2026)](https://arxiv.org/abs/2611.25842) |
| $1<\alpha<2$ | $\Theta_\alpha(n^\alpha)$ | [Bender et al. (2008)](https://doi.org/10.1016/j.jcss.2007.08.008) |
| $\alpha\ge2$ | $\Theta_\alpha(n^2)$ | [Bender et al. (2008)](https://doi.org/10.1016/j.jcss.2007.08.008) |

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
