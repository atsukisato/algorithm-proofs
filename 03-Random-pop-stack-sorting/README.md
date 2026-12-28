# Random pop-stack sorting takes nearly n passes

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- popstack-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/POPSTACK_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/POPSTACK_RELEASE.md#hexagon)
<!-- /popstack-badges -->

One deterministic pop-stack pass reverses every maximal contiguous decreasing run. For example, the runs of $471836952$ are $4$, $71$, $83$, $6$ and $952$. One pass gives $417386259$.

For a uniform permutation of size $n$, let $T_n$ be the first time the result is sorted. The worst case is $n-1$ passes. [Defant’s Conjecture 4.3](https://arxiv.org/pdf/2003.05935#page=16) predicts that a random input takes asymptotically as many passes on average.

## Theorem 1

For every fixed $0<\varepsilon<1$ there are positive constants $c_\varepsilon$ and $C_\varepsilon$ such that, for all sufficiently large $n$,

```math
e^{-C_\varepsilon n}\leq \Pr\{T_n\leq (1-\varepsilon)n\}\leq e^{-c_\varepsilon n}.
```

Consequently $T_n/n$ converges to one in probability and in every finite $L^p$ with $p\geq 1$. In particular,

```math
\boxed{\displaystyle\lim_{n\to\infty}\frac{\mathbb E T_n}{n}=1.}
```

## Results and verification

| Claim | Scope | Lean declaration |
| --- | --- | --- |
| Mean limit and exponential bounds | Uniform permutations, fixed fractional saving | [main_theorem](lean/PopStack/Defant.lean) |
| Convergence in probability and in mean power | Every fixed finite real $p\ge1$ | [convergence](lean/PopStack/Defant.lean) |
| Eventual direction and unit speed | All labels simultaneously on the independent two-sided line | [IID.infinite_motion](lean/PopStack/Infinite.lean) |
| Finite criterion | Vanishing expected density of decreasing triples at late fixed times | [pivot_criterion](lean/PopStack/Main.lean) |

## Proof

After the first pass an entry can move two places in a single step only by participating in a decreasing triple. The number of times such jumps can increase its displacement beyond unit speed is bounded by the number of parity changes in the ordered list of earlier descents.

The key estimate concerns the density of decreasing triples. We run the process on the integer line, starting with independent uniform labels. A positive interval of thresholds with bounded crossing deficits would force a positive density of permanent labels. Counting those labels in two windows of different lengths would leave too little room for the initial fluctuations of the number of low minus high labels. Ranking finite restrictions of the line transfers the resulting density estimate to uniform permutations.

[Defant.lean](lean/PopStack/Defant.lean) proves Theorem 1. [Main.lean](lean/PopStack/Main.lean) isolates the finite implication in Theorem 3. The [Lean guide](lean/README.md) describes the proofs, the independent statements, and the relation to the paper.

## Reproduction

Run these commands in this directory with Git, elan and the pinned Lean toolchain installed.

```sh
./verify.sh --main
./verify.sh --full
```

The first command builds the proofs and audits their dependencies. The second also rebuilds the PDF with pdfLaTeX and latexmk, compares the three finite target statements with an independent specification, and replays those proofs and Theorem 2 with leanchecker and con-ron. The first build requires access to the pinned mathlib dependencies or a local cache.

## Contributions and review

Atsuki Sato selected the problem and directed the project. OpenAI Codex developed the proof, prepared the manuscript and Lean sources, and ran the checks. This draft has not undergone independent human review.
