module

public import Reversals.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # The five fixed-exponent regimes -/
@[expose] public section
noncomputable section
namespace Reversals
open Dyad

private lemma compare_fixed (a : ℝ) (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * fixedScale n a ≤ scale n a ∧ scale n a ≤ C * fixedScale n a := by
  by_cases h : a = 0
  · subst a
    exact ⟨1,1,one_pos,one_pos,fun n _ => by simp [scale,fixedScale]⟩
  have h0 : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  rcases lt_trichotomy a 1 with h1 | rfl | h1
  · have hd : 0 < 1-a := by linarith
    refine ⟨a,1+a*(1/(1-a)), h0, by positivity, ?_⟩
    intro n hn
    obtain ⟨h2,h3,_⟩ := natlog hn
    have hl := h2.trans h3
    have hw := window_ge hl hd.le (by linarith)
    have h' : window (lg n) (1-a) ≤ 1/(1-a) := by
      rw [window, ite_eq_right hd.ne']
      exact min_le_right _ _
    rw [fixedScale, ite_eq_right h, ite_eq_left h1, scale, ite_eq_left h1.le,
      mul_left_comm a, mul_left_comm (1+a*(1/(1-a)))]
    have hh : 0 ≤ a * lg n := by positivity
    constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
    · linarith [mul_le_mul_of_nonneg_left hw hh]
    · linarith [mul_le_mul_of_nonneg_left h' hh]
  · refine ⟨1,2,one_pos,by norm_num,?_⟩
    intro n hn
    obtain ⟨h2,h3,_⟩ := natlog hn
    have h4 : 1 ≤ lg n * lg n := one_le_mul_of_one_le_of_one_le (h2.trans h3) (h2.trans h3)
    simp [fixedScale,scale,window,sq]
    constructor
    · gcongr
      linarith
    · linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) n)]
  · by_cases h2 : a ≤ 2
    · have hd : 0 < a-1 := by linarith
      refine ⟨1,(1/(a-1))^2,one_pos,by positivity,?_⟩
      intro n hn
      obtain ⟨h3,h4,_⟩ := natlog hn
      have hw := window_ge (h3.trans h4) hd.le (by linarith)
      have h' : window (lg n) (a-1) ≤ 1/(a-1) := by
        rw [window, ite_eq_right hd.ne']
        exact min_le_right _ _
      have hf : fixedScale n a = (n:ℝ)^a := by
        rw [fixedScale, ite_eq_right h, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne']
        split
        · rfl
        · rw [show a = 2 by linarith, Real.rpow_two]
      rw [hf, scale, ite_eq_right (not_le.mpr h1), ite_eq_left h2, mul_comm (1:ℝ),
        mul_comm ((1/(a-1))^2)]
      constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
      · nlinarith
      · gcongr
    · refine ⟨(2:ℝ)^a,(2:ℝ)^a,by positivity,by positivity,?_⟩
      intro n hn
      simp [fixedScale, scale, h, not_le.mp h2 |>.not_gt, h1.not_ge, h1.ne', h1.not_gt, h2]

/-- One row of the fixed-exponent table, with constants chosen before the input size. -/
theorem fixed_exponent (a : ℝ) (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * fixedScale n a ≤ mean a n ∧ mean a n ≤ worst a n ∧
        worst a n ≤ C * fixedScale n a := by
  obtain ⟨c,C,hc,hC,h⟩ := compare_fixed a ha
  refine ⟨c/10000000000, 100000*C, by positivity, by positivity, ?_⟩
  intro n hn
  obtain ⟨hl,hu⟩ := h n hn
  exact ⟨by linarith [uniform_lower hn ha], mean_le_worst _ _, by linarith [uniform_upper hn ha]⟩

end Reversals
end
end
