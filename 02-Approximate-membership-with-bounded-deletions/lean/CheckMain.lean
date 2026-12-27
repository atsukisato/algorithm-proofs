module

import AMQ
import Lean

/-!
Check the bounds on sequences of universe sizes, deletion budgets and
false-positive probabilities. The last example is Theorem 1 in bits.
-/

open AMQ Filter Topology Real

variable {u D : ℕ → ℕ} {ε : ℕ → ℝ}

example (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (optimalBits (u n) n (D n) (ε n) : ℝ) * log 2 ≤
        n * log (1 / ε n) + min (D n * log (1 / ε n)) (n : ℝ) + n * δ :=
  upper_eventually u D (n := id) tendsto_id he hp hδ

example (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (hu : ∀ᶠ n in atTop, 0 < u n)
    (hs : Tendsto (fun n : ℕ => (n : ℝ) / (ε n * u n)) atTop (𝓝 0))
    (hd : Tendsto (fun n : ℕ => D n * log (1/ε n) / (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (optimalBits (u n) n (D n) (ε n) : ℝ) * log 2 / n -
      log (1 / ε n)) atTop (𝓝 0) :=
  small_budget (u := u) (D := D) (n := id) (ε := ε) ⟨tendsto_id,he,hp,hu,hs⟩ hd

example (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < ε n)
    (hu : ∀ᶠ n in atTop, 0 < u n)
    (hs : Tendsto (fun n : ℕ => (n : ℝ) / (ε n * u n)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let L := log (1/ε n) / log 2
      let c := D n * L / n
      let a := 1 / log 2
      let R := ((optimalBits (u n) n (D n) (ε n) : ℝ) - n * L) / n
      a * (1 - (2 : ℝ) ^ (-c)) - δ ≤ R ∧ R ≤ min c a + δ :=
  main_theorem (u := u) (D := D) (n := id) (ε := ε) ⟨tendsto_id,he,hp,hu,hs⟩ hδ

#check AMQ.upper_eventually
#check AMQ.small_budget
#check AMQ.bounds
#check AMQ.threshold
#check AMQ.critical
#check AMQ.large
#check AMQ.main_theorem
#check AMQ.main_cases
#print axioms AMQ.upper_eventually
#print axioms AMQ.small_budget
#print axioms AMQ.main_theorem
#print axioms AMQ.main_cases

open Lean in
run_cmd do
  for decl in [``AMQ.upper_eventually, ``AMQ.static_lower, ``AMQ.small_budget,
      ``AMQ.Law.prefix_bound, ``AMQ.Law.reservoir_bounds, ``AMQ.Law.trim_source,
      ``AMQ.Correct.initial, ``AMQ.Regime.seed, ``AMQ.Sizes.step,
      ``AMQ.Sizes.gate, ``AMQ.Sizes.oneGate, ``AMQ.Arena.forward,
      ``AMQ.Arena.bounded, ``AMQ.Arena.one_step,
      ``AMQ.fixed_limit, ``AMQ.growing_limit, ``AMQ.large_limit,
      ``AMQ.lower_eventually, ``AMQ.bounds, ``AMQ.threshold,
      ``AMQ.critical, ``AMQ.large, ``AMQ.main_theorem, ``AMQ.main_cases] do
    for name in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected dependency of {decl} on {name}"
