# A proof of Defant's conjecture on pop-stack sorting

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- popstack-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/POPSTACK_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/POPSTACK_RELEASE.md#hexagon)
<!-- /popstack-badges -->

**We prove [Defant’s Conjecture 4.3](https://arxiv.org/pdf/2003.05935#page=16).** On average, a random permutation takes almost as many pop-stack passes to sort as the worst possible input.

## Problem setting

Choose a permutation uniformly from the $n!$ orderings of $1,\ldots,n$. In one **pop-stack pass**, cut the current permutation wherever an entry is smaller than the next one. This splits it into maximal decreasing runs. Reverse all the runs simultaneously, then find the new runs before the next pass.

For example, start with $31542$. The bars mark the cuts before each pass.

```math
31\mid542 \;\longrightarrow\; 1\mid32\mid4\mid5 \;\longrightarrow\; 12345
```

The first pass reverses $31$ and $542$, giving $13245$. The second pass reverses $32$ and leaves the other entries in place.

Let $T_n$ count the passes until the permutation is first in increasing order. Thus $T_5=2$ for $31542$ and $T_n=0$ for an already sorted input. The worst case takes $n-1$ passes. How many passes does a random permutation need on average?

## Theorem 1 · Defant’s conjecture

The mean number of passes is $n-o(n)$.

```math
\boxed{\displaystyle\lim_{n\to\infty}\frac{\mathbb E[T_n]}{n}=1.}
```

We raise the asymptotic lower bound on the normalized mean from $0.600$ (Bauer and Copenhaver, 2025) to $1$. The worst-case bound makes this optimal.

| Work | Lower bound on $\displaystyle\liminf_{n\to\infty}\frac{\mathbb E[T_n]}{n}$ |
| --- | :---: |
| [Defant (2021)](https://arxiv.org/pdf/2003.05935#page=16) | 0.500 |
| [Lichev (2022)](https://arxiv.org/pdf/2212.09316#page=2) | 0.503 |
| [Bauer and Copenhaver (2025)](https://doi.org/10.1016/j.ejc.2024.104046) | 0.600 |
| **This work** | **1** |

[Proof in the paper](paper/main.pdf#page=10) · [Lean proof of Theorem 1](lean/PopStack/Defant.lean#L62)

## Proof

In the example above, the entry $5$ moves two positions to the right in one pass. In a random permutation, some entry typically has to travel almost $n$ positions. How much time can it save by making jumps like this one?

After the first pass an entry can move two places in a single step only by participating in a decreasing triple. The number of times such jumps can increase its displacement beyond unit speed is bounded by the number of parity changes in the ordered list of earlier descents.

The key estimate concerns the density of decreasing triples. We run the process on the integer line, starting with independent uniform labels. A positive interval of thresholds with bounded crossing deficits would force a positive density of permanent labels. Counting those labels in two windows of different lengths would leave too little room for the initial fluctuations of the number of low minus high labels. Ranking finite restrictions of the line transfers the resulting density estimate to uniform permutations.

## Further results

| Paper | Result | Lean proof |
| --- | --- | --- |
| Proposition 8 | On the infinite line with independent uniform labels, every label eventually moves in a fixed direction at asymptotic speed one. | [IID.infinite_motion](lean/PopStack/Infinite.lean) |
| Proposition 10 | For fixed $0<\varepsilon<1$, the probability of sorting in at most $(1-\varepsilon)n$ passes is $\exp(-\Theta_\varepsilon(n))$. | [main_theorem](lean/PopStack/Defant.lean) |
| Proposition 10 | $T_n/n$ converges to one in probability and in every finite $L^p$ with $p\ge1$. | [convergence](lean/PopStack/Defant.lean) |
| Proposition 11 | Vanishing expected density of decreasing triples suffices for the mean limit and the exponential bounds. | [pivot_criterion](lean/PopStack/Main.lean) |

The [Lean guide](lean/README.md) explains the correspondence between the paper, the proofs and the independent specification.

## Reproduction

Run these commands in this directory with Git, elan and the pinned Lean toolchain installed.

```sh
./verify.sh --main
./verify.sh --full
```

The first command builds the proofs and audits their dependencies. The second also rebuilds the PDF with pdfLaTeX and latexmk, compares the three finite target statements with an independent specification, and replays those proofs and Proposition 8 with leanchecker and con-ron. The first build requires access to the pinned mathlib dependencies or a local cache.

## Contributions and review

Atsuki Sato selected the problem and directed the project. OpenAI Codex developed the proof, prepared the manuscript and Lean sources, and ran the checks. This draft has not undergone independent human review.
