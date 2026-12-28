module
import PopStack
import Lean

open PopStack Filter Topology

example (n : ℕ) (π : Equiv.Perm (Fin n)) :
    row (input π) (passes π) = List.range n ∧ passes π ≤ n - 1 :=
  ⟨(finite_bounds.1 n π).1.1, (finite_bounds.1 n π).2⟩

example : Tendsto normalizedMean atTop (𝓝 1) :=
  main_theorem.1

example (ε : ℝ) (he : 0 < ε) (hu : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C*n) ≤ fastFraction n ε ∧ fastFraction n ε ≤ Real.exp (-c*n) :=
  main_theorem.2 ε he hu

example : pop [4,7,1,8,3,6,9,5,2] = [4,1,7,3,8,6,2,5,9] := by decide
example : row [4,3,2,1,0] 1 = [0,1,2,3,4] := by decide
example : row [2,0,1] 2 = [0,1,2] := by decide

#check finite_bounds
#check main_theorem
#check convergence
#check IID.infinite_motion
#print axioms IID.infinite_motion
#print axioms main_theorem
#print axioms convergence
#print axioms finite_bounds
#print axioms pivot_criterion

open Lean in
run_cmd do
  for decl in [``main_theorem, ``convergence, ``defant_conjecture, ``IID.infinite_motion,
      ``IID.shortfall_diverges, ``IID.no_permanent_site, ``sparse_pivots,
      ``finite_bounds, ``pivot_criterion, ``total_bound, ``sparse_of_pivots,
      ``Holes.average_holes, ``score_swap, ``early_bound, ``finite_displacement,
      ``crossing_count, ``slicing_bound, ``fluctuation_bound, ``stationary_window_impossible,
      ``ThresholdLine.right_crossing_bound, ``ThresholdLine.permanent,
      ``Tracks.probe_trace, ``Dynamics.line, ``Dynamics.history_meas,
      ``LineLaw.Sampling.mean, ``IID.sparse] do
    for name in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected dependency of {decl} on {name}"
