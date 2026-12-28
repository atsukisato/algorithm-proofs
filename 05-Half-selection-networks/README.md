# Half-selection networks with leading coefficient one

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- half-selection-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/HALF_SELECTION_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/HALF_SELECTION_RELEASE.md#hexagon)
<!-- /half-selection-badges -->

**A fixed network can separate the two halves using $n\log_2 n+O(n)$ comparators.** The upper bound has leading coefficient one and a linear remainder. It applies to every even input size and makes no restriction on depth.

## Problem setting

A comparator sends the smaller of two keys to one specified wire and the larger to the other. The network fixes every wire connection and comparison in advance. Its size is the number of comparators. Fixed wire permutations are free.

For $n=2N$ we want the smallest $N$ keys on the left and the largest $N$ on the right. For example, this is a valid output.

```math
(4,1,3,6,2,5) \quad\longmapsto\quad
(\underbrace{2,1,3}_{\text{left}}\mid\underbrace{6,4,5}_{\text{right}})
```

The left keys are all at most the right keys. The two halves can be in any internal order, and ties are allowed. Let $H(n)$ be the minimum size of a network that succeeds on every input.

## Theorem 1 · Half selection

There is an absolute constant $C$ such that for every even $n\ge2$,

```math
\boxed{H(n)\le n\lfloor\log_2 n\rfloor+Cn.}
```

For each size the same network works for every linearly ordered set of keys.

[Theorem 1 in Lean](lean/HalfSelection/Main.lean) · [Circuit model](lean/HalfSelection/Order.lean) · [Proof guide](lean/README.md)

## Leading coefficients

| Source | Upper bound on the number of comparators | Coefficient of $n\log_2 n$ |
| --- | --- | --- |
| [Pippenger (1990), Section 6](https://www.cs.ubc.ca/sites/default/files/tr/1990/TR-90-12.pdf#page=14) | $(2+o(1))n\log_2 n$ | $2$ |
| Jimbo and Maruoka ([1992](https://doi.org/10.1007/3-540-56279-6_69), [1996](https://doi.org/10.1137/S0097539793248329)) | $cn\log_2 n+O_c(n)$ | Any fixed $c>3/\log_2 3$ |
| **This work** | **$n\log_2 n+O(n)$** | **$1$** |

The threshold $3/\log_2 3$ is about $1.89279$. Jimbo and Maruoka allow any fixed coefficient strictly above it. Their journal result also guarantees logarithmic depth. We improve the size bound with unrestricted depth.

The first row uses the proof in Pippenger’s technical report. The [journal abstract](https://doi.org/10.1137/0220054) displays $2n\log_e n$. Jimbo and Maruoka quote the base-two expression from the report.

## Proof idea

It suffices to handle binary inputs with exactly $N$ ones. A threshold at an inverted output would give a binary inversion. By monotonicity we can balance this input while preserving a misplaced bit.

1. **Make the errors sparse.** A constant number of perfect matchings leaves at most $N/L$ ones on the left and the same number of zeros on the right, for a large absolute constant $L$.
2. **Certify fixed outputs.** On the left, a network with at most $k(\lfloor\log_2 N\rfloor+1)+N$ comparators guarantees zeros at $k\ge N/2$ fixed positions. Its dual guarantees $k$ ones on the right.
3. **Recurse on the rest.** The remaining $2(N-k)$ wires form a balanced instance of at most half the original size. The logarithmic term pays only for the $2k$ outputs that leave the recursion. Each wire receives this charge once. The linear terms sum to $O(n)$.

The key to step 2 is to group active wires into packets. Each stage uses local comparisons to ensure that one retained bit equal to one requires a certificate of $2^j$ distinct input ones. A counting argument gives a single permutation that prevents too many new packets from having such certificates at once. The cost already spent on wires set aside during these stages is only $O(N)$.

The wiring exists by a probabilistic argument. The resulting circuit is deterministic. The constants in the linear term are large, so the result concerns asymptotic size.

## Reproduction

With Git, elan and the pinned Lean toolchain installed, run these commands from this directory.

```sh
./verify.sh --main
./verify.sh --full
```

The first command builds the solution and checks its axioms. The second also rebuilds the paper with pdfLaTeX and latexmk, compares the theorem and its definitions with a standalone specification, and replays the exported solution with leanchecker and con-ron. The first build requires the pinned mathlib dependencies or a local cache. See the [Lean guide](lean/README.md) and [release checklist](../docs/HALF_SELECTION_RELEASE.md).

## Contributions and review

Atsuki Sato selected the problem and directed the project. OpenAI Codex developed the argument, wrote the manuscript and Lean sources, and ran the checks. This draft has not undergone independent human review.
