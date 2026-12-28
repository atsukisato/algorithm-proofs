# Sorting by length-weighted reversals for all exponents

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- reversals-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/REVERSALS_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/REVERSALS_RELEASE.md#hexagon)
<!-- /reversals-badges -->

**We determine the worst-case order for every fixed exponent.** For $0<\alpha<1$ we improve the lower bound from $\Omega(n)$ to $\Omega_\alpha(n\log n)$, matching the upper bound of [Bender et al.](https://www3.cs.stonybrook.edu/~bender/pub/JCSS08-reversal.pdf#page=3). The same theorem tracks the cost when $\alpha$ varies with $n$.

## Problem setting

Choose any contiguous interval of a permutation of $1,\ldots,n$ and reverse it. A move of length $\ell$ costs $\ell^\alpha$. For example, reverse the first three entries of $3124$, then the first two.

```math
\underline{312}\,4 \xrightarrow{\ 3^\alpha\ } \underline{21}\,34
  \xrightarrow{\ 2^\alpha\ } 1234
```

This sequence costs $3^\alpha+2^\alpha$. Let $D_\alpha(\pi)$ be the minimum total cost of sorting $\pi$. The worst-case cost is $B_\alpha(n)=\max_{\pi\in S_n}D_\alpha(\pi)$. How does it depend on both $n$ and $\alpha$?

## Theorem 1 · Uniform bounds

For all $n\ge2$ and $\alpha\ge0$, with $\Pi_n$ uniform on $S_n$, we prove

```math
\boxed{B_\alpha(n)\asymp \mathbb{E}D_\alpha(\Pi_n)\asymp F_\alpha(n)}
```

where the constants are independent of both parameters and

```math
F_\alpha(n)=
\begin{cases}
 n\left(1+\alpha\log n\min\left\{\log n,\dfrac{1}{1-\alpha}\right\}\right)
     & 0\le\alpha\le1,\\[6pt]
 n^\alpha\min\left\{\log n,\dfrac{1}{\alpha-1}\right\}^{2}
     & 1<\alpha\le2,\\[6pt]
 2^\alpha n^2 & \alpha>2.
\end{cases}
```

All logarithms are base two. At $\alpha=1$ take $1/(1-\alpha)=+\infty$. With probability $1-\exp(-\Omega(n))$, the **same** random permutation has cost comparable to $F_\alpha(n)$ simultaneously for every $\alpha\ge0$.

## Consequences for fixed exponents

The sublinear case closes the gap in [Table 1 of Bender et al. (2008)](https://www3.cs.stonybrook.edu/~bender/pub/JCSS08-reversal.pdf#page=3). Together the five rows cover the entire range.

| Fixed exponent | Worst-case cost | Matching bounds |
| --- | --- | --- |
| $\alpha=0$ | $\Theta(n)$ | Classical, see [Section 5](paper/main.pdf#page=5) |
| **$0<\alpha<1$** | **$\Theta_\alpha(n\log n)$** | **This work** |
| $\alpha=1$ | $\Theta(n\log^2 n)$ | [Kozma (2026)](https://arxiv.org/abs/2611.25842) |
| $1<\alpha<2$ | $\Theta_\alpha(n^\alpha)$ | [Bender et al. (2008)](https://doi.org/10.1016/j.jcss.2007.08.008) |
| $\alpha\ge2$ | $\Theta_\alpha(n^2)$ | [Bender et al. (2008)](https://doi.org/10.1016/j.jcss.2007.08.008) |

The uniform bounds explain how the rows meet. For $\alpha=1/\log n$ the cost is linear. At $\alpha=1-1/\sqrt{\log n}$ it grows as $n(\log n)^{3/2}$. At $\alpha=1-1/\log n$ it already has order $n\log^2 n$.

[Theorem 1 in Lean](lean/Reversals/Main.lean) · [All five rows in Lean](lean/Reversals/Fixed.lean) · [Proof guide](lean/README.md)

## Proof idea

Writing down the location of each reversal separately can take $\log n$ bits even for adjacent swaps. Instead, we start with every position marked. A mark can be discarded when no feasible next move uses it. Otherwise it specifies a point inside the next interval, so only the length and a local offset need to be recorded. The marks move with their entries, and each reversal adds its two endpoints.

This gives an encoding of the resulting permutation with at most $n+13\sum_i\lfloor\log\ell_i\rfloor$ bits. Counting endpoints proves the lower bound for fixed sublinear exponents. To track exponents close to one, we restrict the permutation to random subsets of labels and sum the lower bounds over powers of two. A telescoping inequality controls the total contribution of each reversal. The matching algorithm groups entries by destination and changes the number of groups when long reversals are inexpensive.

## Reproduction

With Git, elan and the pinned Lean toolchain installed, run these commands from this directory.

```sh
./verify.sh --main
./verify.sh --full
```

The first command builds the proof and audits its axioms. The second also rebuilds the paper with pdfLaTeX and latexmk, compares four targets with a standalone specification, and replays the exported proofs with leanchecker and con-ron. The initial build requires access to the pinned mathlib dependencies or a local cache. See the [Lean guide](lean/README.md) and [release checklist](../docs/REVERSALS_RELEASE.md).

## Contributions and review

Atsuki Sato selected the problem and directed the project. OpenAI Codex developed the argument, wrote the manuscript and Lean sources, and ran the checks. This draft has not undergone independent human review.
