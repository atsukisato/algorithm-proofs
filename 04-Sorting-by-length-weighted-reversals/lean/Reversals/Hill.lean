module

public import Reversals.ProjectDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A telescoping bound for a single reversal

The projected cost of one reversal is bounded using two moments.
The function below pays for the normalized minimum of these estimates
each time the expected number of surviving entries doubles.
-/

@[expose] public section
namespace Reversals.Dyad
open Finset

noncomputable def hill (x : ℝ) : ℝ :=
  if x ≤ 1 then 160 - 8 * x ^ ((1:ℝ)/4) else 144 * x ^ (-((1:ℝ)/4))

theorem hill_range {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hill x ∧ hill x ≤ 160 := by
  unfold hill
  split
  · rename_i h
    have h1 := Real.rpow_le_one hx h (show (0:ℝ) ≤ 1/4 by norm_num)
    have h2 := Real.rpow_nonneg hx ((1:ℝ)/4)
    constructor <;> linarith
  · rename_i h
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (show -((1:ℝ)/4) ≤ 0 by norm_num)
    rw [Real.rpow_zero] at h1
    have h2 := Real.rpow_nonneg hx (-((1:ℝ)/4))
    constructor <;> linarith

private theorem fourth : (9:ℝ)/8 ≤ 2 ^ ((1:ℝ)/4) := by
  apply (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (show (0:ℝ) < 4 by norm_num)).mp
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem short {x : ℝ} (hx : 0 < x) (h : x ≤ 1) :
    x ^ ((1:ℝ)/4) ≤ hill x - hill (2*x) := by
  rw [hill, ite_eq_left h, hill]
  split
  · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le]
    linarith only [mul_le_mul_of_nonneg_right fourth (Real.rpow_nonneg hx.le ((1:ℝ)/4))]
  · rename_i h'
    have h1 := Real.rpow_le_one hx.le h (show (0:ℝ) ≤ 1/4 by norm_num)
    have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*x)
      (show -((1:ℝ)/4) ≤ 0 by norm_num)
    rw [Real.rpow_zero] at h2
    linarith

private theorem long {x : ℝ} (hx : 1 < x) :
    16 * x ^ (-((1:ℝ)/4)) ≤ hill x - hill (2*x) := by
  have h : (2:ℝ) ^ (-((1:ℝ)/4)) ≤ 8/9 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have ht := (inv_le_inv₀ (show (0:ℝ) < 2 ^ ((1:ℝ)/4) by positivity) (by norm_num : (0:ℝ) < 9/8)).mpr fourth
    exact ht.trans (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  rw [hill, ite_eq_right (by linarith : ¬ x ≤ 1), hill, ite_eq_right (by linarith : ¬ 2*x ≤ 1),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx0]
  linarith only [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx0 (-((1:ℝ)/4)))]

theorem pay {a x C : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 3/2)
    (hC : C ≤ 16) (hx : 0 < x) :
    ψ C x ≤ x ^ a * (hill x - hill (2*x)) := by
  unfold ψ
  by_cases h : x ≤ 1
  · refine (min_le_left _ _).trans ?_
    calc
      x ^ 2 = x ^ ((2:ℕ):ℝ) := (Real.rpow_natCast x 2).symm
      _ ≤ x ^ (a + 1/4) := Real.rpow_le_rpow_of_exponent_ge hx h (by norm_num; linarith)
      _ = x ^ a * x ^ ((1:ℝ)/4) := Real.rpow_add hx _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (short hx h) (Real.rpow_nonneg hx.le _)
  · refine (min_le_right _ _).trans ?_
    calc
      C * x ^ ((1:ℝ)/4) ≤ 16 * x ^ ((1:ℝ)/4) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le _)
      _ ≤ 16 * x ^ (a + -((1:ℝ)/4)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x ^ a * (16 * x ^ (-((1:ℝ)/4))) := by rw [Real.rpow_add hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (long (by linarith)) (Real.rpow_nonneg hx.le _)

end Reversals.Dyad
end
