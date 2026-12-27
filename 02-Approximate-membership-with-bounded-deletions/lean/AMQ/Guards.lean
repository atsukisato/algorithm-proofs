module

public import AMQ.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Asymptotic assumptions on capacity, error and universe size. -/

namespace AMQ

open Filter Topology

/-- The last condition writes the large-universe assumption as a reciprocal. -/
structure Regime (l : Filter ι) (u n : ι → ℕ) (ε : ι → ℝ) : Prop where
  capacity : Tendsto n l atTop
  vanishes : Tendsto ε l (𝓝 0)
  positive : ∀ᶠ i in l, 0 < ε i
  inhabited : ∀ᶠ i in l, 0 < u i
  sparse : Tendsto (fun i => (n i : ℝ) / (ε i * u i)) l (𝓝 0)

end AMQ
