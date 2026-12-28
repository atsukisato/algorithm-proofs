module
public import Reversals.ProjectDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The uniform scale and elementary real estimates -/
@[expose] public section
noncomputable section
namespace Reversals
open Finset

def lg (n : ℕ) : ℝ := Real.log n / Real.log 2

/-- Truncate the reciprocal at u, including the value at zero. -/
def window (u δ : ℝ) : ℝ := if δ = 0 then u else min u (1 / δ)

/-- Scale of the optimal total cost. Constants will be independent of both arguments. -/
def scale (n : ℕ) (a : ℝ) : ℝ :=
  if a ≤ 1 then n * (1 + a * lg n * window (lg n) (1-a))
  else if a ≤ 2 then (n:ℝ)^a * (window (lg n) (a-1))^2
  else (2:ℝ)^a * (n:ℝ)^2

/-- Fixed-exponent orders in the table following Theorem 1. -/
def fixedScale (n : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then n
  else if a < 1 then n * lg n
  else if a = 1 then n * lg n ^ 2
  else if a < 2 then (n:ℝ) ^ a
  else (n:ℝ)^2

namespace Dyad

def b (x : ℝ) := (2:ℝ)^x
def mass (a : ℝ) (h : ℕ) := ∑ j ∈ range h, ((j:ℝ)+1) * b ((1-a)*((j:ℝ)+1))

theorem bp (x : ℝ) : 0 < b x := Real.rpow_pos_of_pos (by norm_num) _
theorem bm {x y : ℝ} (h : x ≤ y) : b x ≤ b y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

@[simp] theorem b0 : b 0 = 1 := by simp [b]
@[simp] theorem b1 : b 1 = 2 := by simp [b]
@[simp] theorem bn (n : ℕ) : b n = (2:ℝ)^n := Real.rpow_natCast _ _
theorem badd (x y : ℝ) : b (x + y) = b x * b y := Real.rpow_add (by norm_num) _ _
theorem bmul (x y : ℝ) : b (x * y) = (b x)^y := Real.rpow_mul (by norm_num) _ _
theorem bneg (x : ℝ) : b (-x) = (b x)⁻¹ := Real.rpow_neg (by norm_num) _
theorem bsub (x y : ℝ) : b (x-y) = b x / b y := Real.rpow_sub (by norm_num) _ _

lemma log2low : 1/2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

lemma blinear {x : ℝ} (hx : 0 ≤ x) : 1 + x/2 ≤ b x := by
  rw [b, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right log2low hx]) (Real.add_one_le_exp _)

lemma natlog {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ (n.log2 : ℝ) ∧ (n.log2 : ℝ) ≤ lg n ∧ lg n ≤ (n.log2:ℝ) + 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn' : (0:ℝ) < n := by positivity
  have h2 : 0 < Real.log 2 := by linarith [log2low]
  have h1 : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn0
  have h3 : (n:ℝ) ≤ 2^(n.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n:=n)).le
  have h4 := Real.log_le_log (by positivity) h1
  have h5 := Real.log_le_log hn' h3
  rw [Real.log_pow] at h4 h5
  push_cast at h5
  refine ⟨?_,(le_div_iff₀ h2).2 h4,(div_le_iff₀ h2).2 h5⟩
  exact_mod_cast (Nat.le_log2 (k:=1) hn0).2 hn

lemma natlog_rpow {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (ha : 0 ≤ a) :
    a * n.log2 ≤ 2 * (n:ℝ)^a := by
  have h0 : 0 < (n:ℝ) := by positivity
  have h1 : 0 < Real.log 2 := by linarith [log2low]
  have h2 := (le_div_iff₀ h1).1 (natlog hn).2.1
  have h3 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h0 a)
  rw [Real.log_rpow h0] at h3
  have h4 : n.log2 * (1/2:ℝ) ≤ Real.log n :=
    le_trans (mul_le_mul_of_nonneg_left log2low (by positivity)) h2
  linarith [mul_le_mul_of_nonneg_left h4 ha]

lemma logBound : LogBound 8 := by
  intro n
  by_cases h : 2 ≤ n
  · linarith [natlog_rpow h (1/4) (by norm_num)]
  · have h' : n.log2 < 1 := by
      by_cases hn : n = 0
      · simp [hn]
      exact (Nat.log2_lt hn).2 (by omega)
    rw [show n.log2 = 0 by omega, Nat.cast_zero]
    positivity

lemma window_le (u δ : ℝ) : window u δ ≤ u := by
  unfold window
  split
  · exact le_rfl
  · exact min_le_left _ _

lemma window_ge {u δ : ℝ} (hu : 1 ≤ u) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : 1 ≤ window u δ := by
  unfold window
  split
  · exact hu
  · exact le_min hu ((le_div_iff₀ (by positivity : 0 < δ)).2 (by simpa))

lemma window_mul {u δ : ℝ} (hδ : 0 ≤ δ) : window u δ * δ ≤ 1 := by
  unfold window
  split
  · simp_all
  · exact (le_div_iff₀ (by positivity : 0 < δ)).1 (min_le_right _ _)

lemma window_le_iff {u δ x : ℝ} (hδ : 0 ≤ δ) :
    x ≤ window u δ ↔ x ≤ u ∧ x * δ ≤ 1 := by
  unfold window
  split
  · simp_all
  · rw [le_min_iff,le_div_iff₀ (by positivity : 0 < δ)]

lemma window_big {u δ : ℝ} (h : 1/2 ≤ δ) : window u δ ≤ 2 := by
  nlinarith [window_mul (u:=u) (show 0 ≤ δ by linarith)]

end Dyad
end Reversals
end
end
