# Lean verification

[Project overview](../README.md) · [Paper](../paper/main.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Axiom audit](Audit.lean)

Lean 4.36.0 verifies the path count and proves both stage-scale limit identities for every fixed $p\ge4$ under explicit hypotheses. [Main.lean](Hanoi/Main.lean) gives the general theorems `sharp_of_interleavings` and `universal_brackets`. The first uses the optimal length formula and an upper bound on the number of interleavings for five or more pegs. The second also uses the four-peg upper bound and stage-42 bit lengths. The library depends only on the pinned Lean toolchain.

## What is counted?

Disk zero is the smallest. A board assigns a peg to each disk. The start and goal put every disk on peg 0 and peg 1 respectively. A board in [Model.lean](Hanoi/Model.lean) has type `Fin n → Nat`. The start is in range for $p\ge3$ and each move assigns a destination in `Fin p`, so no reachable peg is out of range. A legal move changes the peg of one disk and all smaller disks must avoid both pegs.

`ways` sums over all legal first moves. `countAt p n k` counts completions of exactly $k$ moves. `P p n` selects the count at the least feasible length and defaults to zero if no such length exists. [Positive.lean](Hanoi/Positive.lean) constructs a legal transfer in $2^n-1$ moves for every $p\ge3$, ruling out the default. For example, `P_zero` proves $P_p(0)=1$ and `P_four_two` proves $P_4(2)=2$.

[Bridge.lean](Hanoi/Bridge.lean) defines a second description directly on consecutive boards. The starting board is implicit. A path of $k$ moves lists the $k$ boards reached after those moves. The proof shows that a transition determines a unique disk and destination, characterizes the paths enumerated by the recursion, and proves there are no duplicates.

## Eight comparison targets

All names below are in the `Hanoi` namespace. [Challenge.lean](Challenge.lean) contains definitions, private helper lemmas and complete proofs of the eight statements. It imports no project files. [Solution.lean](Solution.lean) uses the same mathematical arguments organized into separate modules. The local check compares the statements and their definitions, then replays both sets of proofs.

| Declaration | Meaning and scope | Source |
| --- | --- | --- |
| `P_counts_all_optimal_paths` | For every $p\ge3$ there is a duplicate-free list of length $P_p(n)$ containing exactly the shortest legal paths. | [AllPaths](Hanoi/AllPaths.lean) |
| `P_pos` | At least one shortest solution exists for every $p\ge3$ and every $n$. | [Positive](Hanoi/Positive.lean) |
| `optimal_count_by_cut` | Given shortest length $k+l$, sum the products of the two path counts over a duplicate-free list covering every possible board at time $k$. The result is $P_p(n)$. | [Solution](Solution.lean), [Checkpoint](Hanoi/Checkpoint.lean) |
| `P_ge_three_segments` | If the three lengths sum to the minimum, the product for two fixed intermediate boards is a lower bound on $P_p(n)$. | [Counting](Hanoi/Counting.lean) |
| `stage_bounds` | A starting bit length and the two squaring inequalities imply bounds at every later stage. This is the integer form of the tail estimate in Section 5. | [Tail](Hanoi/Tail.lean) |
| `four_stage_enclosures` | Under `FourStep` and `FourBits`, bound the left endpoint and maximum at every stage $k\ge42$. | [Stage](Hanoi/Stage.lean) |
| `four_interior_enclosure` | Under the same hypotheses, bound each offset $22\le r\le k-20$ by the interval for the stage maximum. | [Interior](Hanoi/Interior.lean) |
| `four_stage_enclosures_of_splits` | Derive the same endpoint and maximum bounds from `ParkBound`, `FourSplitBounds` for every stage starting at 43, and `FourBits`. | [Overhead](Hanoi/Overhead.lean) |

The last three rows involve $\log_2 P_4(\Delta_k+r)/2^k$, where $\Delta_k=k(k+1)/2$. This stage normalization differs from the final $f_4(n)$ by the factor discussed in Section 3. `StageEnclosure s l h k x` represents $l/s\le(\log_2 x)/2^k<h/s$ by comparing $x^s$ against powers of two.

### Inputs to the numerical results

- `FourStep j` states that each count at stage $j+1$ dominates the square of each eligible predecessor at stage $j$ and is bounded above by one such square times $2^{4(j+1)^3}$. The two targets in [Stage](Hanoi/Stage.lean) and [Interior](Hanoi/Interior.lean) assume this for all $j\ge42$.
- The eighth target derives `FourStep`. For $b>0$, `ParkBound T` requires $T(0)=0$ and $T(u+b)+1\le2T(u)+2^b$. At stage $k$, `FourSplit` allows $\Delta_{k-1}\le m\le\Delta_k$ and $n-m\in\{k,k+1\}$. For each $n$ in that stage, `FourSplitBounds` requires $P_4(m)^2P_3(n-m)\le P_4(n)$ for every such split and $P_4(n)\le4(P_4(m)(T(m)+1)^m)^2$ for at least one. Lean translates the split indices and bounds the interleaving cost by $4k^3$ bits.
- `FourBits` supplies the left bit length 4,169,821,264,014 and the maximum bit length 10,122,118,733,640 at stage 42. It requires a lower witness at offset 22 and an upper bound for all offsets 0 through 43. [constants.py](../checks/constants.py) computes these inputs. There is no Lean proof that the Python program computes the correct counts.
- [Enclosures.lean](Hanoi/Enclosures.lean) checks the endpoint arithmetic with integers. [Interior.lean](Hanoi/Interior.lean) propagates the witness at offset 22 to every reachable offset. The interval bounds apply before taking any limit.

## Limits for all fixed peg counts

[Asymptotics.lean](Hanoi/Asymptotics.lean) defines the proposition `SharpAsymptotics` proved under the hypotheses below. It uses rational comparisons to express the two limits. With $N=N_p(k)$, $W=W_p(k)$, and $D=\binom{k+p-4}{p-4}$ from Section 3, `above p k r a b` tests

$$
\frac{\lfloor\log_2 P_p(N+r)\rfloor}{2^kD\,2^{r/W}}>\frac ab
\qquad (b>0).
$$

Raising both sides to the power $W$ gives an integer comparison. The floor changes the ratio by at most $2^{-k}$. Section 3 shows that the stage denominator is asymptotic to $f_p(N+r)$ uniformly over the offsets. The formal proof of that equivalence is still needed.

For a threshold $a/b$, `liminfAbove` asks whether some strictly larger rational is exceeded at every offset eventually. `limsupAbove` asks whether such a rational is exceeded at some offset in arbitrarily late stages. The strict margin handles equality at a rational endpoint. `SharpAsymptotics` identifies the two sets of thresholds with those for the suprema of the normalized four-peg left endpoints and maxima from stage 42 onward. By monotonicity in the paper these suprema are $A$ and $C$.

### Four-peg case

The proofs in this section and the next are included in the local kernel replay. They are outside the eight comparison targets in `comparator.json`.

1. [Embedding.lean](Hanoi/Embedding.lean) proves `four_ge_split`. It assigns one spare peg to the smaller tower and embeds the large-disk transfer on the other three pegs. When the three minimum lengths add to the full minimum, this gives at least $P_4(m)^2P_3(b)$ distinct shortest transfers.
2. [FourLimits.lean](Hanoi/FourLimits.lean) proves `four_sharp_asymptotics` from the lower bounds alone. A strict inequality at a fixed stage leaves a positive margin after taking the integer logarithm and propagating by repeated squaring. A maximizing offset stays fixed for the upper limit. For the lower limit the left endpoint covers small offsets and the preceding right endpoint supplies a factor of two for all remaining offsets.
3. [FourPeg.lean](Hanoi/FourPeg.lean) proves `four_limits_of_lengths`, the two rational cut identities for $p=4$. Its only mathematical input is `FourOptimalLengths`. For each indicated split of every stage $k\ge43$, the minimum lengths $i$ and $j$ of the four- and three-peg subproblems satisfy that $i+j+i$ is optimal for the full tower. Section 1 obtains this from the Frame–Stewart length formula. The formal proof takes it as a hypothesis. The identities need no bit lengths or upper bound on interleavings.
4. `four_limit_brackets` combines this result with `ParkBound`, the interleaving upper estimate `FourUpper` and `FourBits` to bound the two limiting cuts. The strict lower tests use one unit of slack in the ninth decimal place. The enclosures in the paper use the non-strict lower bound directly.

### Adding a peg

Let $L_{p,k}(r)=\lfloor\log_2 P_p(N_p(k)+r)\rfloor$. In [Main.lean](Hanoi/Main.lean) the two assumptions of `sharp_of_interleavings` are as follows.

- `OptimalLengths T` says that $T$ gives the shortest lengths and satisfies the increment formula of Section 1. [LengthFormula.lean](Hanoi/LengthFormula.lean) derives the identity for every admissible split. [Embedding.lean](Hanoi/Embedding.lean) injects the three transfers into the larger puzzle for arbitrary peg counts. Together these give the lower bound for every split.
- `InterleavingBound` is the upper estimate in Section 3. With $p\ge5$, for each stage $k\ge1$ and offset $r$, some admissible split $i+j=r$ gives an upper bound of $2^{M k^s}$ times the product of the three subproblem counts. The constants $M,s$ can depend on $p$. The manuscript proves the structural decomposition and bounds the length of an encoding.

[LogProduct.lean](Hanoi/LogProduct.lean) accounts for rounding the three logarithms. For each admissible pair $i,j$ we have

$$
2L_{p,k-1}(i)+L_{p-1,k}(j)\le L_{p,k}(r).
$$

For at least one such pair the difference is at most $(M+3)k^s$. [Peak.lean](Hanoi/Peak.lean) applies this inequality to the left endpoints and the maxima separately. [UpperAverage.lean](Hanoi/UpperAverage.lean) and [PolynomialError.lean](Hanoi/PolynomialError.lean) show that any strict upper bound at $p-1$ pegs transfers to $p$ with arbitrarily small slack.

For the lower bound, the Lean proof propagates a whole interval of offsets at once. A four-peg witness at offset $i$ and distance $l$ from its right endpoint gives the same strict lower bound, with some margin, on

$$
iD\le r\le W-lD
$$

at all sufficiently late stages. [LowerAverage.lean](Hanoi/LowerAverage.lean) splits that interval between the two subproblems. [Transfer.lean](Hanoi/Transfer.lean) inducts on the number of pegs. The identity $(p-3)W=(k+p-3)D$ in [StageSize.lean](Hanoi/StageSize.lean) makes $D/W$ tend to zero. For the upper limit, choose $r=iD$. For the lower limit, the witnesses from opposite endpoints cover the entire stage once $k$ is large enough. [Normalize.lean](Hanoi/Normalize.lean) handles the factor $2^{r/W}$, and [Sharp.lean](Hanoi/Sharp.lean) proves the two cut identities.

`universal_brackets` combines them with `FourUpper` and `FourBits`. It derives the parking bound from feasible transfers. The strict cuts place the lower limit in $(0.948107585,0.948107665]$ and the upper limit in $(2.301503338,2.301503418]$. These suffice for the two reported six-decimal values. The paper gives slightly tighter closed intervals.

## Reproduction

From this directory, with [elan](https://github.com/leanprover/elan) available, run

```sh
lake --wfail build Solution Challenge
lake env lean Audit.lean
```

Both default targets must build without warnings. [Audit.lean](Audit.lean) lists all 121 public solution theorems. The source check compares this list with the theorem headers in the solution modules. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For the complete local check from a trusted checkout run `../verify.sh`. [CheckStatements.lean](CheckStatements.lean) exports both modules with `leanexport` and compares the eight selected statements and definitions with Lake's comparison library. It checks axiom dependencies and replays the eight Challenge proofs and all 121 audited Solution declarations with `leanchecker` and `con-ron --verified`. All definitions are fixed, so `definition_names` in [comparator.json](comparator.json) is empty.

To run the separate isolated Comparator on Linux with bubblewrap and user namespaces, use

```sh
lake comparator --config comparator.json
```

The local checks ran on macOS. No isolated Linux run, registry review or independent human review is claimed. [Submission metadata](formalization.yaml) records the scope, authorship, [MIT license](../../LICENSE) and use of AI. See the [registration guide](../../docs/PALOMAR.md) for the submission process.

## Reference formalizations

- [Frame–Stewart optimality, Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000099&version=1) · [Pinned source](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d). `FrameStewart.optimal` determines the minimum transfer length. The paper also uses the essential-path estimate from the accompanying argument. Our Lean count is defined directly from legal paths, without assuming this formula.
- [Cyclic colors Hanoi, Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000038&version=1) · [Pinned source](https://github.com/skyho0526/cyclic-colors-hanoi/tree/ae23e8408a63341be2845c78d8ec86adad3beb72). The separation between puzzle rules, optimality, and proof modules informed the organization here. Its colored move rules play no role in this model.

Neither development is imported. The eight targets concern the ordinary labeled puzzle and the stated conditional estimates.
