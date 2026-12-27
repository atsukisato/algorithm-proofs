module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The stopping argument for a fixed deletion budget

The charge is measured in nats per key. A jump counts the old keys
discarded by one transfer. Only this count has to be integral.
-/
namespace AMQ
open Real Finset

private theorem quad_le {p s : ℝ} (hp : p ≤ 1) :
    1 - exp (-s) ≤ p^2 + (1-p) * s := by
  by_cases h : s ≤ 2
  · have hl : 1 - s / 2 ≤ exp (-(s / 2)) := by
      linarith [Real.add_one_le_exp (-(s / 2))]
    have he : (1 - s / 2)^2 ≤ exp (-s) := by
      rw [show -s = -(s / 2) + -(s / 2) by ring, Real.exp_add, sq]
      exact mul_self_le_mul_self (by linarith) hl
    nlinarith [sq_nonneg (p - s / 2)]
  · nlinarith [Real.exp_pos (-s), sq_nonneg (1-p)]

private theorem quadratic {p s y : ℝ} (hp : y ≤ p) (hp' : p ≤ 1)
    (hy : 0 ≤ y) (hy' : y < 1) :
    1 - exp (-s) * (1 - y) ≤ p^2 + (1-p) * (s+y) := by
  let x := (p-y)/(1-y)
  have h : 0 < 1-y := by linarith
  have hx : x ≤ 1 := (div_le_one h).mpr (by linarith)
  have he : x * (1-y) = p-y := div_mul_cancel₀ _ h.ne'
  have hxp : x ≤ p := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left (quad_le (s := s) hx) h.le
  linear_combination h1 + (x-s) * he + mul_le_mul_of_nonneg_right hxp (sub_nonneg.mpr hp)

/-- The conditional mean is charged only up to one. -/
noncomputable def slope (s y p : ℝ) : ℝ :=
  if p < y then s else if p < 1 ∧ p < s+y then s+y-p else 0

def proceed (s y p : ℝ) (j : ℕ) : Prop :=
  p < y ∨ (p < 1 ∧ p < s+y ∧ j = 0)

noncomputable instance (s y p : ℝ) (j : ℕ) : Decidable (proceed s y p j) :=
  inferInstanceAs (Decidable (p < y ∨ (p < 1 ∧ p < s+y ∧ j = 0)))

/-- A supporting line valid at every nonnegative integer jump. -/
theorem first_jump {p s y : ℝ} (j : ℕ) (hs : 0 ≤ s) (hy : 0 ≤ y) (hy' : y < 1) :
    1 - exp (-s) * (1 - y) + slope s y p * (p-j) ≤
    if proceed s y p j then s * (1-(j:ℝ)) + y else min p 1 := by
  have hz : 1 - exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
  have hz' := mul_le_mul_of_nonneg_right hz (show 0 ≤ 1-y by linarith)
  by_cases h : p < y
  · rw [ite_eq_left (show proceed s y p j from Or.inl h)]
    simp only [slope, ite_eq_left h]
    nlinarith
  simp only [slope, ite_eq_right h]
  by_cases h' : p < 1 ∧ p < s+y
  · have hq := quadratic (s := s) (le_of_not_gt h) h'.1.le hy hy'
    rw [ite_eq_left h']
    by_cases hj : j = 0
    · rw [ite_eq_left (show proceed s y p j from Or.inr ⟨h'.1,h'.2,hj⟩), hj, Nat.cast_zero]
      linarith
    · have hnj : ¬ proceed s y p j := by simp [proceed, h, hj]
      rw [ite_eq_right hnj, min_eq_left h'.1.le]
      have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      nlinarith [mul_nonneg (sub_nonneg.mpr h'.2.le) (sub_nonneg.mpr hj')]
  · have hn : ¬ proceed s y p j := by
      rintro (h0|⟨h0,h1,_⟩)
      · exact h h0
      · exact h' ⟨h0,h1⟩
    rw [ite_eq_right h', ite_eq_right hn, zero_mul, add_zero]
    have hu : 1 - exp (-s) * (1 - y) ≤ 1 := by
      exact sub_le_self _ (mul_nonneg (exp_pos _).le (by linarith))
    refine le_min ?_ hu
    by_cases hp : p < 1
    · have hsy : s+y ≤ p := le_of_not_gt fun lt => h' ⟨hp,lt⟩
      nlinarith
    · exact hu.trans (le_of_not_gt hp)

end AMQ
