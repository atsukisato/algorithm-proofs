# Lean verification

[Project overview](../README.md) · [Paper](../paper/main.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Axiom audit](Audit.lean)

Lean 4.36.0 proves the counting model and several finite estimates. **The sharp liminf and limsup for all fixed peg counts are proved in the paper. Their Lean formalization remains open.** The library depends only on the pinned Lean toolchain.

## What is counted?

Disk zero is the smallest. A board assigns a peg to each disk. The start and goal put every disk on peg 0 and peg 1 respectively. A board in [Model.lean](Hanoi/Model.lean) has type `Fin n → Nat`. The start is in range for $p\ge3$ and each move assigns a destination in `Fin p`, so no reachable peg is out of range. A legal move changes the peg of one disk and all smaller disks must avoid both pegs.

`ways` sums over all legal first moves. `countAt p n k` counts completions of exactly $k$ moves. `P p n` selects the count at the least feasible length and defaults to zero if no such length exists. [Positive.lean](Hanoi/Positive.lean) constructs a legal transfer in $2^n-1$ moves for every $p\ge3$, ruling out the default. For example, `P_zero` proves $P_p(0)=1$ and `P_four_two` proves $P_4(2)=2$.

[Bridge.lean](Hanoi/Bridge.lean) defines a second description directly on consecutive boards. The starting board is implicit. A path of $k$ moves lists the $k$ boards reached after those moves. The proof shows that a transition determines a unique disk and destination, characterizes the paths enumerated by the recursion, and proves there are no duplicates.

## Seven comparison targets

All names below are in the `Hanoi` namespace. [Challenge.lean](Challenge.lean) states the definitions and seven claims without importing any proof module. [Solution.lean](Solution.lean) imports the proofs and supplies the fixed-time identity.

| Declaration | Meaning and scope | Source |
| --- | --- | --- |
| `P_counts_all_optimal_paths` | For every $p\ge3$ there is a duplicate-free list of length $P_p(n)$ containing exactly the shortest legal paths. | [AllPaths](Hanoi/AllPaths.lean) |
| `P_pos` | At least one shortest solution exists for every $p\ge3$ and every $n$. | [Positive](Hanoi/Positive.lean) |
| `optimal_count_by_cut` | Given shortest length $k+l$, sum the products of the two path counts over a duplicate-free list covering every possible board at time $k$. The result is $P_p(n)$. | [Solution](Solution.lean), [Checkpoint](Hanoi/Checkpoint.lean) |
| `P_ge_three_segments` | If the three lengths sum to the minimum, the product for two fixed intermediate boards is a lower bound on $P_p(n)$. | [Counting](Hanoi/Counting.lean) |
| `stage_bounds` | A starting bit length and the two squaring inequalities imply bounds at every later stage. This is the integer form of the tail estimate in Section 5. | [Tail](Hanoi/Tail.lean) |
| `four_stage_enclosures` | Under `FourStep` and `FourBits`, bound the left endpoint and maximum at every stage $k\ge42$. | [Stage](Hanoi/Stage.lean) |
| `four_interior_enclosure` | Under the same hypotheses, bound each offset $22\le r\le k-20$ by the interval for the stage maximum. | [Interior](Hanoi/Interior.lean) |

The last two rows involve $\log_2 P_4(\Delta_k+r)/2^k$, where $\Delta_k=k(k+1)/2$. This stage normalization differs from the final $f_4(n)$ by the factor discussed in Section 3. `StageEnclosure s l h k x` represents $l/s\le(\log_2 x)/2^k<h/s$ by comparing $x^s$ against powers of two.

### Inputs to the numerical results

- `FourStep j` states that each count at stage $j+1$ dominates the square of each eligible predecessor at stage $j$ and is bounded above by one such square times $2^{4(j+1)^3}$. The proofs take this as an assumption for every $j\ge42$. Its mathematical justification uses Sections 3–5.
- `FourBits` supplies the left bit length 4,169,821,264,014 and the maximum bit length 10,122,118,733,640 at stage 42. It requires a lower witness at offset 22 and an upper bound for all offsets 0 through 43. [constants.py](../checks/constants.py) computes these inputs. There is no Lean proof that the Python program computes the correct counts.
- [Enclosures.lean](Hanoi/Enclosures.lean) checks the endpoint arithmetic with integers. [Interior.lean](Hanoi/Interior.lean) propagates the witness at offset 22 to every reachable offset. The interval bounds apply before taking any limit.

## The remaining theorem

[Asymptotics.lean](Hanoi/Asymptotics.lean) defines `SharpAsymptotics` as a proposition, with no axiom or proof attached. It uses rational comparisons to express the two limits. With $N=N_p(k)$, $W=W_p(k)$, and $D=\binom{k+p-4}{p-4}$ from Section 3, `above p k r a b` tests

$$
\frac{\lfloor\log_2 P_p(N+r)\rfloor}{2^kD\,2^{r/W}}>\frac ab
\qquad (b>0).
$$

Raising both sides to the power $W$ gives an integer comparison. The floor changes the ratio by at most $2^{-k}$. Section 3 shows that the stage denominator is asymptotic to $f_p(N+r)$ uniformly over the offsets. The formal proof of that equivalence is still needed.

For a threshold $a/b$, `liminfAbove` asks whether some strictly larger rational is exceeded at every offset eventually. `limsupAbove` asks whether such a rational is exceeded at some offset in arbitrarily late stages. The strict margin handles equality at a rational endpoint. `SharpAsymptotics` identifies the two sets of thresholds with those for the suprema of the normalized four-peg left endpoints and maxima from stage 42 onward. By monotonicity in the paper these suprema are $A$ and $C$.

## Reproduction

From this directory, with [elan](https://github.com/leanprover/elan) available, run

```sh
lake build
lake env lean Audit.lean
lake build Challenge
```

The default build checks the solution. The audit prints 24 declarations and allows only `propext`, `Classical.choice` and `Quot.sound`. Seven `sorry` warnings are expected when building the standalone Challenge. No solution imports it.

For the full local check from a trusted checkout run `../verify.sh`. [CheckStatements.lean](CheckStatements.lean) uses `leanexport` on both modules, Lake's statement and axiom checks on the exports, and `leanchecker` to replay the solution. All definitions in the challenge are fixed, so `definition_names` in [comparator.json](comparator.json) is empty. The command below runs the separate isolated Comparator on Linux with bubblewrap and user namespaces.

```sh
lake comparator --config comparator.json
```

The local check has been run on macOS. The isolated Linux run and Palomar registration are pending. Before submission, confirm the repository license, human attribution, and review status for the [registration metadata](../../docs/PALOMAR.md).

## Reference formalizations

- [Frame–Stewart optimality, Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000099&version=1) · [Pinned source](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d). `FrameStewart.optimal` determines the minimum transfer length. The paper also uses the essential-path estimate from the accompanying argument. Our Lean count is defined directly from legal paths, without assuming this formula.
- [Cyclic colors Hanoi, Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000038&version=1) · [Pinned source](https://github.com/skyho0526/cyclic-colors-hanoi/tree/ae23e8408a63341be2845c78d8ec86adad3beb72). The separation between puzzle rules, optimality, and proof modules informed the organization here. Its colored move rules play no role in this model.

Neither development is imported. The seven targets concern the ordinary labeled puzzle and the stated conditional estimates.
