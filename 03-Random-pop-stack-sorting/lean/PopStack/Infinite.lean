module

public import PopStack.Defant
public import PopStack.Motion
public import PopStack.SpeedLaw

/-! # Direction and speed of every initial label on the two-sided line -/

@[expose] public section
namespace PopStack.IID
open MeasureTheory Filter Topology

/-- Theorem 2. One full-measure event suffices for all initial sites. -/
theorem infinite_motion :
    ∀ᵐ ω ∂μ, ∀ i : ℤ,
      (x ω i < 1/2 → ∀ᶠ t : ℕ in atTop, position ω (t+1) i < position ω t i) ∧
      (1/2 < x ω i → ∀ᶠ t : ℕ in atTop, position ω t i < position ω (t+1) i) ∧
      Tendsto (fun t : ℕ => |(position ω t i : ℝ) - (i : ℝ)| / t) atTop (𝓝 1) :=
  infinite_of_gaps (rare_gaps no_plateau)

end PopStack.IID
end
