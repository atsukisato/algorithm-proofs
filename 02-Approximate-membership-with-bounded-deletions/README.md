# Approximate membership with bounded deletions

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

<!-- amq-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-707070)](../docs/AMQ_RELEASE.md#palomar)
[![Hexagon unsubmitted](https://img.shields.io/badge/Hexagon-unsubmitted-707070)](../docs/AMQ_RELEASE.md#hexagon)
<!-- /amq-badges -->

A filter holds at most $n$ keys and allows at most $D$ deletions over its lifetime. Let $m^{\ast}=m^{\ast}(n,u,\varepsilon,D)$ be its minimum worst-case space in bits. For $n\to\infty$, $0<\varepsilon=o(1)$ and universe size $u=\omega(n/\varepsilon)$, write $L=\log_2(1/\varepsilon)$ and $c=DL/n$. The excess over $nL$ becomes linear at $D=\Theta(n/L)$.

## Bounds by deletion budget

The entries bound $(m^{\ast}-nL)/n$ up to $o(1)$. A single value indicates matching bounds. The starred insertion-only result assumes $L\le n$. Our bound for $D=0$ removes this restriction.

| Deletion budget $D$ | Previous bounds | This work |
| --- | :---: | :---: |
| $D=0$ | $0^{*}$ | $\mathbf{0}$ |
| $1\le D,\ D=o(n/L)$ | $[0,\log_2 e]$ | $\mathbf{0}$ |
| $D=\Theta(n/L)$ | $[0,\log_2 e]$ | $[(1-2^{-c})\log_2 e,\min\{c,\log_2 e\}]$ |
| $D=\omega(n/L),\ D=O(n)$ | $[0,\log_2 e]$ | $\log_2 e$ |
| $D=\omega(n)$ | $\log_2 e$ | $\log_2 e$ |

The previous bounds follow from [Carter et al.](https://doi.org/10.1145/800133.804332), [Kuszmaul and Walzer](https://doi.org/10.1145/3618260.3649649) and [Kuszmaul, Liang and Zhou](https://arxiv.org/abs/2510.18129) as explained in Section 1. In the critical row the lower bound improves throughout, and the upper bound improves for $c<\log_2 e$.

## Theorem 1. Deletion budget

The filter starts empty. Insertions add absent keys, deletions remove present keys, and reinsertion is allowed. Present keys must always be accepted. After any legal history fixed independently of the random tape, each absent key, including a deleted one, is accepted with probability at most $\varepsilon$. We count persistent bits, allow a free read-only random tape and impose no running-time bound. Queries leave the state unchanged.

For every sequence of integer budgets $D\ge0$,

```math
\boxed{(1-2^{-c})\log_2 e-o(1)\ \le\ \frac{m^{\ast}-nL}{n}\ \le\ \min\{c,\log_2 e\}+o(1).}
```

Thus $m^{\ast}=nL+o(n)$ exactly when $D=o(n/L)$. For $D=\omega(n/L)$ we obtain $m^{\ast}=nL+n\log_2 e+o(n)$. For example, when $\varepsilon=1/n$, a budget of $\lceil n/\sqrt{\log_2 n}\rceil$ deletions already forces the full fingerprinting cost, even though it is sublinear.

## Proof and verification

For the upper bound, we compress the support of a multiset of fingerprints once, record removed entries by rank and store later insertions separately. For the lower bound, we resample the old set while preserving the state and future deletion labels. This bounds how many old keys can be discarded at each stage. With a fixed number of deletions, the proof also uses the integrality of that count.

Lean proves both bounds of Theorem 1 from the machine model for every deletion budget. [Main.lean](lean/AMQ/Main.lean) gives the inequalities in bits and their three asymptotic consequences. The [Lean guide](lean/README.md) explains how the formal proof implements resampling using a shared list of future deletion blocks.

## Future work

For $D=\Theta(n/L)$ the excess is $\Theta(n)$. Its sharp linear coefficient remains open.

## Reproduction

From this directory, with Git, elan and the pinned Lean toolchain installed, run

```sh
./verify.sh --main
./verify.sh --full
```

The first command builds the Lean development and prints the statements and axiom dependencies. The second also rebuilds the PDF with pdfLaTeX and latexmk, compares both declarations with the independent specification, and replays the exported proof with Lean and con-ron on macOS or Linux. The first build needs access to the pinned mathlib dependencies or a local cache.

## Contributions and review

Atsuki Sato selected the problem and the scope of Theorem 1. OpenAI Codex developed the proof, drafted the manuscript, wrote the Lean formalization and ran the build checks. This is a research draft.
