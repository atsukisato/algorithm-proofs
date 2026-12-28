module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # A rational binomial coefficient bound for the reshuffling estimate -/

@[expose] public section
namespace HalfSelection

open Finset

/-- Bernoulli's inequality applied to the opposite perturbation bounds the
potential growth of `(1 + x)^n` when `n*x = 1/2`. -/
private theorem half_step (n : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hn : (n : ℚ) * x = 1 / 2) : (1 + x) ^ n ≤ 2 := by
  have h₁ : (1 : ℚ) / 2 ≤ (1 - x) ^ n := by
    have h := one_add_mul_le_pow (a := -x) (by linarith) n
    rw [mul_neg, hn, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    linarith
  have h₂ : ((1 + x) * (1 - x)) ^ n ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg x])
  rw [mul_pow] at h₂
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1 + x) ^ n by positivity)]

/-- Extract the `k`th term of the binomial expansion at `k/(2n)`, then apply
Bernoulli's inequality twice. No limiting or exponential estimates are needed. -/
theorem choose_bound (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℚ) ≤ (4 * (n : ℚ) / k) ^ k := by
  by_cases hkn : k ≤ n
  · have hn : 0 < n := hk.trans_le hkn
    have hn' : 1 ≤ (n : ℚ) := by exact_mod_cast hn
    let x : ℚ := 1 / (2 * n)
    have hx : 0 < x := by unfold x; positivity
    have hx' : x ≤ 1 := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hstep := half_step n x hx.le hx' (by unfold x; field_simp)
    have hterm : ((k : ℚ) * x) ^ k * n.choose k ≤ (1 + k * x) ^ n := by
      rw [add_comm, add_pow]
      simp only [one_pow, mul_one]
      exact single_le_sum (f := fun i => ((k : ℚ) * x) ^ i * n.choose i)
        (fun _ _ => by positivity) (mem_range_succ_iff.mpr hkn)
    apply le_of_mul_le_mul_left _ (show 0 < ((k : ℚ) * x) ^ k by positivity)
    calc
      _ ≤ (1 + k * x) ^ n := hterm
      _ ≤ ((1 + x) ^ k) ^ n :=
        pow_le_pow_left₀ (by positivity) (one_add_mul_le_pow (by linarith) k) n
      _ = ((1 + x) ^ n) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = _ := by
        rw [← mul_pow]
        congr 1
        unfold x
        field_simp
        ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn), Nat.cast_zero]
    positivity

end HalfSelection
