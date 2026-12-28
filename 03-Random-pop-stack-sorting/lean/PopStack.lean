module

public import PopStack.Infinite
public import PopStack.Median

/-! # Additional consequences for cut deficits -/
@[expose] public section
namespace PopStack.IID
open Filter MeasureTheory

/-- Proposition 8, with the threshold fixed before the probability-one event. -/
theorem shortfall_diverges (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    ∀ᵐ ω ∂μ, ∀ i : ℤ, Tendsto (fun t => (sample q ω).deficit t i) atTop atTop :=
  deficit_diverges no_plateau q hq hu

theorem no_permanent_site :
    ∀ᵐ ω ∂μ, ∀ i : ℤ, ¬(sample (1/2) ω).Stationary i :=
  no_stationary no_plateau

end PopStack.IID
end
