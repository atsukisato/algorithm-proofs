# Lean proof of Defant’s conjecture on pop-stack sorting

[Paper](../paper/main.pdf) · [Independent specification](Challenge.lean) · [Main proof](PopStack/Defant.lean) · [Infinite process](PopStack/Infinite.lean) · [Metadata](formalization.yaml)

The project uses Lean 4.36.0 and mathlib v4.36.0. All declarations below are in the namespace `PopStack`. The main statement has no assumptions.

## Problem setting

Choose a permutation of $1,\ldots,n$ uniformly at random. At each pass, cut wherever an entry is smaller than its right neighbor and reverse the resulting blocks simultaneously. The bars mark the cuts before each pass.

```math
31\mid542 \;\longrightarrow\; 1\mid32\mid4\mid5 \;\longrightarrow\; 12345
```

Let $T_n$ count the passes until the permutation is first in increasing order. It is two for this input and zero for a sorted input. In [Finite.lean](PopStack/Finite.lean), `pop` performs one pass, `row` iterates it and `passes` gives the first sorting time. Lean numbers the entries from zero, so the example starts at `[2, 0, 4, 3, 1]` and ends at `[0, 1, 2, 3, 4]`.

## Theorem 1 · Defant’s conjecture

[PopStack.defant_conjecture](PopStack/Defant.lean#L62) proves that $\mathbb E[T_n]/n$ tends to $1$ for uniform permutations. This raises the 2025 lower bound of $0.600$ to the sharp value $1$. The [comparison table](../README.md) gives the earlier bounds.

## Correspondence with the paper

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1 | [defant_conjecture](PopStack/Defant.lean#L62) | The normalized mean tends to one. |
| Proposition 8 | [IID.infinite_motion](PopStack/Infinite.lean) | Almost surely all labels on the line eventually move strictly in the stated direction and have absolute speed one. |
| Problem setting and Proposition 10 | [finite_bounds](PopStack/Main.lean) | The hitting time is least, is at most $n-1$, and satisfies the lower bound on the chance of a fractional saving. |
| Theorem 1 and Proposition 10 | [main_theorem](PopStack/Defant.lean) | The mean limit together with both exponential bounds for each $0<\varepsilon<1$. |
| Proposition 10 | [convergence](PopStack/Defant.lean) | Convergence in probability and in every finite $L^p$ with $p\ge1$. |
| Proposition 11 | [pivot_criterion](PopStack/Main.lean) | The finite implication from `SparsePivots`. The theorem [sparse_pivots](PopStack/Defant.lean) proves its premise. |

The full library also proves [shortfall_diverges and no_permanent_site](PopStack.lean), the assertions of Proposition 6. The integer-valued deficit is twice the shortfall of the paper.

## Checking the statements

[Finite.lean](PopStack/Finite.lean) defines the list scan and its iteration. A permutation of `Fin n` is read as a list of its values, starting at index zero. The target list is `List.range n`. The infimum in `passes` is taken over natural times. The least-element assertion checks that this set contains the proposed time even for the empty input.

[Challenge.lean](Challenge.lean) restates the algorithm, stopping time, normalized mean and fast-sorting fraction independently. Its three theorem placeholders are confined to this specification. The default library and the proof sources never import it.

From the project directory containing this README, run

```sh
../verify.sh --main
../verify.sh --full
```

The first command builds the library with warnings treated as errors and runs [CheckMain.lean](CheckMain.lean). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The full command also builds the manuscript and runs [CheckStatements.lean](CheckStatements.lean). The standalone comparison covers the three finite statements in [comparator.json](comparator.json). The local solution export also includes Proposition 8 for replay by leanchecker and con-ron. The independent comparison does not specify the infinite process.

## Proof structure

1. [Dynamics](PopStack/Dynamics.lean) constructs the two-sided process and its cut heights. [RandomLine](PopStack/RandomLine.lean) specializes it to the product distribution. [ZeroOne](PopStack/ZeroOne.lean) proves the zero-one law by cylinder approximation. [Endpoint](PopStack/Endpoint.lean) turns failure of the desired one-site estimate into an interval of bounded thresholds.
2. [Stationary](PopStack/Stationary.lean) and [BandLaw](PopStack/BandLaw.lean) identify the law of permanent labels under that assumption. [AnchorsTracks](PopStack/AnchorsTracks.lean) counts crossings, [AnchorsPool](PopStack/AnchorsPool.lean) bounds the number of possible witnesses, and [Anchors](PopStack/Anchors.lean) counts successive slices.
3. [Deviation](PopStack/Deviation.lean), [Mesh](PopStack/Mesh.lean) and [Profiles](PopStack/Profiles.lean) apply the local probability estimates at the two scales. [Field](PopStack/Field.lean) relates the four cuts by translation and reflection. [Moments](PopStack/Moments.lean), [FieldMeans](PopStack/FieldMeans.lean) and [Integral](PopStack/Integral.lean) give the contradiction. This proves `IID.no_plateau`.
4. [LineLaw](PopStack/LineLaw.lean) gives the vanishing one-site pivot probability. [IID](PopStack/IID.lean) ranks a finite restriction with an independent uniform mark. [Exhaust](PopStack/Exhaust.lean) proves local agreement at fixed time, and [Transfer](PopStack/Transfer.lean) passes the estimate to finite permutations.
5. [Records](PopStack/Records.lean) bounds displacement by odd gaps. [Holes](PopStack/Holes.lean) and [Pivots](PopStack/Pivots.lean) find a time with a small expected count. [ScoreSwap](PopStack/ScoreSwap.lean) bounds its sensitivity to one transposition. [Concentration](PopStack/Concentration.lean) and [SparseTail](PopStack/SparseTail.lean) yield the upper tail estimate for a fractional saving. [Blocks](PopStack/Blocks.lean) gives the matching exponential order from below.
6. [SpeedLaw](PopStack/SpeedLaw.lean) applies concentration in expanding windows and transfers the odd gaps through [GapBridge](PopStack/GapBridge.lean). [Speed](PopStack/Speed.lean) bounds displacement uniformly within linear windows. [Motion](PopStack/Motion.lean) uses the cut estimates to prove eventual direction and speed.

See the [release checklist](../../docs/POPSTACK_RELEASE.md) for the separate registry preflight.
