module
public import PopStack.Mesh
public import PopStack.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Choosing one common mesh and exceptional event for the four cuts -/
@[expose] public section
namespace PopStack.Mesh
open Filter MeasureTheory IID
open scoped Classical

/-- The threshold margin is fixed before taking the large-m limit.
Both scales can therefore use the same drift parameter. -/
theorem field_hypotheses (a : ℝ) (ha : 1/4 ≤ a) (ha' : a < 1/2) :
    ∃ (m : ℕ) (q ρ : ℝ) (bad : Ω → ℝ),
      3072 < m ∧ wideQ a m ≤ q ∧ q + 2*ρ ≤ 1/2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      8 ≤ ρ*m ∧ Integrable bad μ ∧ (m:ℝ)^97 * (∫ ω, bad ω ∂μ) ≤ 1/4 ∧
      (∀ ω, 0 ≤ bad ω) ∧
      ∀ ω, bad ω < 1 → ω ∉ failure a q ρ m 5 64 ∧ ω ∉ failure a q ρ m 13 96 := by
  let ρ := (1/2-a)/4
  let q := a+ρ
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hρ' : ρ ≤ 1 := by unfold ρ; linarith
  have hq : 0 ≤ q := by unfold q; linarith
  have hq' : q < 1 := by unfold q ρ; linarith
  have hf := failure_limit a hq hq' hρ hρ'
  have he : (0:ℝ) < 1/8 := by norm_num
  have hm : ∀ᶠ m : ℕ in atTop, 8/ρ ≤ (m:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨m,h1,h2,h3,h4⟩ := ((eventually_gt_atTop 3072).and (hm.and
    (((hf 5 64).eventually_lt_const he).and ((hf 13 96).eventually_lt_const he)))).exists
  have hmρ := (div_le_iff₀' hρ).mp h2
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  let A := failure a q ρ m 5 64
  let B := failure a q ρ m 13 96
  have hmeas : MeasurableSet (A ∪ B) := (failure_meas _ _ _ _ _ _).union
    (failure_meas _ _ _ _ _ _)
  refine ⟨m,q,ρ,(A ∪ B).indicator 1,h1,?_,?_,hρ,hρ',hmρ,
    (integrable_const (1:ℝ)).indicator hmeas,?_,?_,?_⟩
  · apply add_le_add le_rfl
    rw [← one_div,div_le_iff₀ (by positivity)]
    have hp : (m:ℝ) ≤ (m:ℝ)^64 := by
      simpa only [pow_one] using pow_le_pow_right₀ hm1 (show 1 ≤ 64 by decide)
    exact (show (1:ℝ) ≤ 8 by norm_num).trans (hmρ.trans
      (mul_le_mul_of_nonneg_left hp hρ.le))
  · unfold q ρ
    linarith
  · rw [integral_indicator_one hmeas]
    apply (mul_le_mul_of_nonneg_left (measureReal_union_le A B) (by positivity :
      0 ≤ (m:ℝ)^97)).trans
    rw [mul_add]
    unfold A B
    linarith only [h3,h4]
  · intro ω
    exact Set.indicator_nonneg (fun _ _ => le_of_lt zero_lt_one) _
  · intro ω hω
    have hv : ω ∉ A ∪ B := by
      intro h
      rw [Set.indicator_of_mem h,Pi.one_apply] at hω
      exact lt_irrefl _ hω
    exact ⟨fun h => hv (Or.inl h), fun h => hv (Or.inr h)⟩

end PopStack.Mesh
end
