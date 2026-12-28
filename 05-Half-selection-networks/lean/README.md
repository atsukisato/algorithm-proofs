# Lean proof of the half-selection bound

[Paper](../paper/main.pdf) · [Main statement](HalfSelection/Main.lean) · [Standalone specification](Challenge.lean) · [Metadata](formalization.yaml)

Lean 4.36.0 and mathlib v4.36.0 check the full size bound for exact half selection. The single comparison target is `HalfSelection.main_theorem`.

## Theorem 1

The theorem chooses one constant $C$ for all widths. Given a half-width $h$, it produces a circuit $F$ on the wire set `Fin h ⊕ Fin h`. The two summands specify the left and right outputs. With $n=2h$ the theorem gives

```math
F.\mathrm{cost}\le n\bigl(\lfloor\log_2 n\rfloor+C\bigr).
```

The term `Nat.log 2 (2*h)` is the floor of the base-two logarithm for positive $h$. The empty width is also handled in Lean. The type of keys, the linear order and the input are quantified **after** the circuit. For each input $x$, Lean proves two properties of the output $y$.

- There is a bijection $e$ of positions with $y=x\circ e$. In particular all multiplicities are preserved.
- For all $i,j$, the left output at $i$ is at most the right output at $j$.

The bijection describing how the keys moved may depend on $x$. The circuit is fixed. Existence of this circuit directly implies the paper’s upper bound on the minimum $H(n)$.

## Circuit model

[Order.lean](HalfSelection/Order.lean) defines `Circuit`, its evaluator `run` and its actual comparator count `cost`. The constructors permit wire bijections, a two-wire minimum/maximum comparator, series and parallel composition, and copies on disjoint bundles. A relabeling costs zero. The index `s` is an upper bound on cost. The constructor `weaken` can increase that budget without changing the network or its cost. The theorem bounds `F.cost` itself.

[Network.lean](HalfSelection/Network.lean) gives an auxiliary judgment `Net s f` for realizable Boolean maps. `Net.realize` turns such a derivation into circuit syntax. `Circuit.selects` transfers balanced binary correctness to every linear order by thresholding and monotonicity. No sorting-network existence theorem is assumed.

## Proof map

| Paper | Lean declarations | Role |
| --- | --- | --- |
| Section 1 | [Circuit.permutes and Circuit.selects](HalfSelection/Order.lean) | Preserve the input and lift the balanced case |
| Lemma 2 | [compaction](HalfSelection/Compaction.lean), [iterate](HalfSelection/Iteration.lean) | Certify $k$ zeros for cost at most $kK+N$ |
| Lemma 3 | [exists_matchings](HalfSelection/Shuffle.lean), [exists_reduce](HalfSelection/NetworkExtra.lean) | Make misplaced bits sparse with fixed comparisons |
| Section 2 | [finish](HalfSelection/Finish.lean) | Recurse only on the remaining balanced wires |
| Lemma 4 | [exists_block](HalfSelection/Block.lean) | Bound the cost, exceptions and certificate family |
| Section 4 | [Step.range and Step.big](HalfSelection/Schedule.lean), [cap_gap](HalfSelection/Allowance.lean) | Schedule increments and account for rounding |
| Lemma 5 | [exists_shuffle](HalfSelection/Shuffle.lean), [union_small](HalfSelection/Union.lean), [exists_layer](HalfSelection/Layer.lean) | Choose one wiring that works for every admissible input |
| Lemma 6 | [discard_bound](HalfSelection/Discard.lean), [pay_step](HalfSelection/Budget.lean) | Bound the cost of wires set aside |
| Theorem 1 | [boolean_half](HalfSelection/Boolean.lean), [main_theorem](HalfSelection/Main.lean) | Assemble the network and its guarantees |

The counting arguments are over finite sets of permutations. The numerical bounds in the formalization use natural numbers and rational numbers. The table of prior results is bibliographic context and lies outside the comparison.

## Checks

Run from the project directory, one level above this file.

```sh
./verify.sh --main
./verify.sh --full
```

The main check treats build warnings as errors and audits the axioms of the [main theorem and key lemmas](CheckMain.lean). The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The solution contains no proof holes.

The full check also rebuilds the paper, then runs [CheckStatements.lean](CheckStatements.lean) on macOS or Linux. The standalone [Challenge.lean](Challenge.lean) repeats the circuit model and contains one deliberate `sorry` for the comparison target. Neither module imports the other. Separate exports allow Lake to compare the statement and its definitions and check the solution’s axioms. The solution is replayed by leanchecker and con-ron. Registry processing is separate from this local check.
