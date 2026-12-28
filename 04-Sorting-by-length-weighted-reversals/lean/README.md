# Lean proof of the uniform reversal bounds

[Paper](../paper/main.pdf) · [Main statement](Reversals/Main.lean) · [Fixed exponents](Reversals/Fixed.lean) · [Standalone specification](Challenge.lean) · [Metadata](formalization.yaml)

The project uses Lean 4.36.0 and mathlib v4.36.0. All four comparison targets are in the namespace `Reversals`. The proof covers the whole theorem, including the order of the quantifiers in the probability statement.

## Problem setting

An input is a permutation of the list $[0,1,\ldots,n-1]$. The zero-based labels change neither the legal reversals nor their cost. In [Basic.lean](Reversals/Basic.lean), `Path x y ls` asserts that a sequence of actual contiguous reversals takes row `x` to row `y` with successive lengths `ls`. Each step replaces $UVW$ by $U\,\mathrm{rev}(V)\,W$ with $|V|\ge2$. The function `cost` sums the real powers of these lengths. The example in [CheckMain.lean](CheckMain.lean) verifies the two moves on the first page of the paper.

The arrangement set `words` in [ProjectDefs.lean](Reversals/ProjectDefs.lean) enumerates permutations without duplication. [Optimum.lean](Reversals/Optimum.lean) defines `optimal` as the infimum of attainable sorting costs and `worst` as the supremum over inputs. The proof shows that both are attained. Existence of a minimizing path follows from a finite bound on the number of moves and on each move length.

## Theorem 1

[main_theorem](Reversals/Main.lean) uses `scale n a` from [Scale.lean](Reversals/Scale.lean). This is the piecewise $F_\alpha(n)$ displayed in the [project README](../README.md). The function `lg` is the real logarithm to base two. The function `window` returns its first argument when the denominator is zero, which handles $\alpha=1$ exactly.

For every $n\ge2$ and every real $\alpha\ge0$ the checked inequalities are

```math
\frac{F_\alpha(n)}{10^{10}}
\le \mathbb E D_\alpha(\Pi_n)
\le B_\alpha(n)
\le 10^5 F_\alpha(n).
```

For each $n\ge122880$, a set of good permutations exists whose complement has fraction at most $2^{-\lfloor n/3840\rfloor}$. Every member satisfies the same two outer bounds on its own optimal cost for **all** nonnegative real exponents. The good set is chosen before the exponent. These numerical constants were chosen for ease of verification.

[fixed_exponent](Reversals/Fixed.lean) proves the five rows of the table for the mean and the worst case, with positive comparison constants chosen after the exponent and before the size. The code makes no claim about publication priority.

## Proof map

| Paper | Lean declarations | Role |
| --- | --- | --- |
| Problem setting | [optimal_spec and worst_spec](Reversals/Optimum.lean) | Attainment of the two extrema |
| Lemma 2 | [Coding.transfer](Reversals/CodeMark.lean), [coding_lemma](Reversals/Code.lean) | Preserve marked positions and encode the endpoint |
| Lemma 3 | [Count.hard and Count.bad_card](Reversals/Count.lean) | Count easy orders at each size |
| Section 3.1 | [Restriction.sample_cost](Reversals/ProjectMoment.lean), [projection](Reversals/Project.lean) | Restrict a path, then average over labels and permutations |
| Lemma 4 | [Dyad.pay](Reversals/Hill.lean), [Dyad.mass_lower and Dyad.mass_pointwise](Reversals/Kernel.lean) | Bound the sum over dyadic sample sizes |
| Section 4.1 | [Dyad.mass_low and Dyad.mass_upper](Reversals/Mass.lean) | Evaluate the two geometric sums needed in the proof |
| Section 5 | [LB.small and LB.large](Reversals/LowerSmall.lean), [UB.upper](Reversals/UpperScale.lean) | Handle the two ends of the exponent range and construct sorting paths |
| Lemma 5 | [Restriction.exceptional_tail](Reversals/ProjectExp.lean), [typical_projection_large](Reversals/ProjectTail.lean) | Control all restriction sizes on the same event |
| Theorem 1 | [uniform_lower and uniform_upper](Reversals/Bounds.lean), [main_theorem](Reversals/Main.lean) | Assemble the bounds without additional hypotheses |

## Checks

Run from the project directory, one level above this file.

```sh
./verify.sh --main
./verify.sh --full
```

The main command builds the proof with warnings treated as errors and checks the axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. There are no proof holes in the solution.

The full command also rebuilds the six-page paper and runs [CheckStatements.lean](CheckStatements.lean). The standalone [Challenge.lean](Challenge.lean) contains four intentional `sorry` placeholders for the four statements to be compared. It imports no solution module, and the proof never imports it. The two modules are exported separately. The local comparison checks the target types and their definitions, then replays the **solution** with leanchecker and con-ron. The local run uses a trusted checkout. Registry processing is separate and requires a public revision.
