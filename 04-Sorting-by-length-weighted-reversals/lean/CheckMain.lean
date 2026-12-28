module

import Reversals
import Lean
import Mathlib.Tactic.NormNum

open Reversals

-- Zero-based version of the example on the first page.
example : Path [2,0,1,3] [0,1,2,3] [3,2] :=
  .cons [] [2,0,1] [3] (by decide) (.cons [] [1,0] [2,3] (by decide) (.nil _))

example (a : ℝ) : cost a [3,2] = (3:ℝ)^a + (2:ℝ)^a := by simp [cost]

example (n : ℕ) : scale n 1 = n * (1 + lg n ^ 2) := by simp [scale, window, sq]
example (n : ℕ) : fixedScale n 2 = (n:ℝ)^2 := by norm_num [fixedScale]

#check main_theorem
#check fixed_exponent
#print axioms main_theorem
#print axioms fixed_exponent
#print axioms optimal_spec
#print axioms worst_spec

open Lean in
run_cmd do
  for decl in [``main_theorem, ``fixed_exponent, ``optimal_spec, ``worst_spec,
      ``coding_lemma, ``projection, ``typical_projection_large, ``Dyad.mass_pointwise,
      ``Dyad.mass_low, ``Dyad.mass_upper, ``uniform_lower, ``uniform_upper] do
    for name in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected dependency of {decl} on {name}"
