# Lean verification for approximate membership with bounded deletions

[Main.lean](AMQ/Main.lean) proves Theorem 1 from the machine model. The theorem applies to every sequence of nonnegative integer deletion budgets, including sequences that oscillate between regimes.

## Statements

Write $L=\log_2(1/\varepsilon)$, $c=DL/n$, and $R=(m^{\ast}-nL)/n$.

| Lean declaration | Statement in bits |
| --- | --- |
| `AMQ.main_theorem` | For each $\delta>0$, eventually $(1-2^{-c})\log_2 e-\delta\le R\le\min\{c,\log_2 e\}+\delta$. |
| `AMQ.main_cases` | $R\to0$ iff $c\to0$. If $c$ stays bounded away from zero, then $R$ lies between two positive constants eventually. If $c\to\infty$, then $R\to\log_2 e$. |

[Guards.lean](AMQ/Guards.lean) defines `Regime`. It requires $n\to\infty$, $\varepsilon\to0$ through positive values, an eventually positive universe size $u$, and $n/(\varepsilon u)\to0$. [CheckMain.lean](CheckMain.lean) instantiates the theorem at the capacity index $n$ with those hypotheses written out. No separate hypothesis about the resampling experiment is required.

## Reproduce

The [toolchain](lean-toolchain) pins Lean 4.36.0 and the [manifest](lake-manifest.json) pins mathlib and its dependencies. With Git and [elan](https://github.com/leanprover/elan) installed, run the following commands from this directory.

```sh
lake exe cache get
lake --wfail build AMQ
lake env lean -DwarningAsError=true CheckMain.lean
```

The first command fetches cached dependencies. The last two are also available as `../verify.sh --main`. The audit prints the theorem types and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. For an additional kernel check, run either command after the build.

```sh
# Replay the declarations in the main module against its imports.
lake env leanchecker AMQ.Main

# Replay the full import closure, including mathlib, in an empty environment.
lake env leanchecker --fresh AMQ
```

## Independent check for Palomar

Run `../verify.sh --full` on Linux or macOS to rebuild the paper and run the local comparison. [Challenge.lean](Challenge.lean) states both targets independently of the solution. Its two `sorry` placeholders belong to the specification alone. The default target `AMQ` does not import it.

[CheckStatements.lean](CheckStatements.lean) exports the specification and solution separately. It checks both theorem types, their definitions and the permitted axioms listed in [comparator.json](comparator.json), then replays the solution with Lean and con-ron. See the [release checklist](../../docs/AMQ_RELEASE.md) for the separate GitHub Actions preflight.

## Machine model and upper bound

[Model.lean](AMQ/Model.lean) defines legal updates, read-only queries and the least feasible bit count. An update sees the fixed random tape, the current state and its input. Present keys must be accepted. Each absent key, including a deleted key, has error at most $\varepsilon$ after every legal history fixed independently of the tape. A key can be reinserted.

[CountingBound.lean](AMQ/CountingBound.lean) proves the static lower bound by counting ordered inputs. [Fingerprint.lean](AMQ/Fingerprint.lean) stores a multiset of fingerprints. The second construction compresses its support once, records deletions by rank and stores later insertions separately. [Cover.lean](AMQ/Cover.lean), [Storage.lean](AMQ/Storage.lean), [Ghosts.lean](AMQ/Ghosts.lean) and [GhostPack.lean](AMQ/GhostPack.lean) verify the covering, update and space arguments. [Upper.lean](AMQ/Upper.lean) combines the constructions.

## Lower bound

The formal proof uses natural logarithms internally. Set $\ell=\ln(1/\varepsilon)$ and $s=d\ell/n$ for a block of $d$ deletions. The proof uses a variant of the paper's resampling argument. At a given depth all branches share the same list of future deletion blocks. Only the deletion blocks on a single path are ever applied to the machine.

1. **Initialization.** [StartLaw.lean](AMQ/StartLaw.lean) samples the initial set, fresh insertions and disjoint candidate blocks independently of the tape. [Replay.lean](AMQ/Replay.lean) proves path legality. [Initial.lean](AMQ/Initial.lean) invokes filter correctness on those paths. [Seed.lean](AMQ/Seed.lean) restricts the initial law to a positive-probability event with small average path cost.
2. **State of the induction.** [Arena.lean](AMQ/Arena.lean) tracks the entropy of the old set and insertion list given the tape, and the entropy of the future deletion labels given the state, tape, insertion list and old set. [Terminal.lean](AMQ/Terminal.lean) defines the labels accepted on every continuation until deleted. A path attaining minimum cost supplies a short description of a set containing all such labels. [Branch.lean](AMQ/Branch.lean) selects a block with both low expected cost and a small entropy deficit.
3. **Resampling.** [Reveal.lean](AMQ/Reveal.lean) exposes a prefix of a uniform ordering of the remaining old labels. [Tilt.lean](AMQ/Tilt.lean) and [BlockComparison.lean](AMQ/BlockComparison.lean) compare the conditional entropies of a deletion block and the next exposed label. [PrefixBound.lean](AMQ/PrefixBound.lean) sums the estimates and selects one prefix length. [Crossing.lean](AMQ/Crossing.lean) takes two conditionally independent draws. One supplies the update and the other supplies the old set. [Advance.lean](AMQ/Advance.lean) bounds the expected number of lost labels using [EntropyBudget.lean](AMQ/EntropyBudget.lean).
4. **Iteration.** [Jump.lean](AMQ/Jump.lean) selects a positive-probability event with a common upper bound on the number lost. [Landing.lean](AMQ/Landing.lean) trims to a common set size while retaining all future labels. [Induction.lean](AMQ/Induction.lean) iterates this step and uses [Last.lean](AMQ/Last.lean) at the terminal stage. With $k$ stages the target in nats is $1-(1+s)^{-k}$. For $d=1$, integrality gives the stronger $1-e^{-ks}$ using [Fixed.lean](AMQ/Fixed.lean). [OneStep.lean](AMQ/OneStep.lean) handles an arbitrarily large step.
5. **Limits.** [SamplingScale.lean](AMQ/SamplingScale.lean) and [GateScale.lean](AMQ/GateScale.lean) prove that the finite estimates apply eventually. [Scales.lean](AMQ/Scales.lean) takes the input limit before increasing the number of stages. [Limit.lean](AMQ/Limit.lean) treats arbitrary budgets. [Main.lean](AMQ/Main.lean) converts the result to bits.

At $D=\Theta(n/L)$ the theorem bounds the excess above and below by positive multiples of $n$. The sharp linear coefficient remains open.
