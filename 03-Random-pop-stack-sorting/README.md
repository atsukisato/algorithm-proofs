# A proof of Defant's conjecture on pop-stack sorting

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- popstack-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/POPSTACK_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/POPSTACK_RELEASE.md#hexagon)
<!-- /popstack-badges -->

**We prove [Defant’s Conjecture 4.3](https://arxiv.org/pdf/2003.05935#page=16).** A uniformly random permutation of size $n$ takes $n-o(n)$ deterministic pop-stack passes on average. We improve the asymptotic lower bound on the mean divided by $n$ from $0.600$ (Bauer and Copenhaver, 2025) to the sharp value $1$.

## Theorem 1 · Defant’s conjecture

Let $T_n$ be the number of passes needed to sort a uniformly random permutation of $[n]$. Each pass reverses all maximal contiguous decreasing runs simultaneously. Then

```math
\boxed{\displaystyle\lim_{n\to\infty}\frac{\mathbb E[T_n]}{n}=1.}
```

The worst case takes $n-1$ passes, so $1$ is the largest possible asymptotic lower bound.

| Work | Lower bound on $\displaystyle\liminf_{n\to\infty}\frac{\mathbb E[T_n]}{n}$ |
| --- | :---: |
| [Defant (2021)](https://arxiv.org/pdf/2003.05935#page=16) | 0.500 |
| [Lichev (2022)](https://arxiv.org/pdf/2212.09316#page=2) | 0.503 |
| [Bauer and Copenhaver (2025)](https://doi.org/10.1016/j.ejc.2024.104046) | 0.600 |
| **This work** | **1** |

[Proof in the paper](paper/main.pdf#page=10) · [Lean proof of Theorem 1](lean/PopStack/Defant.lean#L62)

## Proof

In $471836952$ the decreasing runs are $4$, $71$, $83$, $6$ and $952$. One pass gives $417386259$, moving the $9$ two positions to the right. In a random permutation, some entry typically has to travel almost $n$ positions. Why can it save so few passes by making jumps like this one?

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
