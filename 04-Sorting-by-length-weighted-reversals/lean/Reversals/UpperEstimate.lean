module
public import Reversals.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Costs of the binary schedule and the choice of a wide radix -/

@[expose] public section
namespace Reversals.UB

variable {a : ℝ} {n h j : ℕ}

theorem topCapacity (hn : 2 ≤ n) : n ≤ 2^(n.log2+1) :=
  ((Nat.log2_lt (show n ≠ 0 by omega)).mp (Nat.lt_succ_self _)).le

theorem capCost (hn : 2 ≤ n) : (2:ℝ)^(n.log2+1) ≤ 2 * n := by
  rw [pow_succ, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.log2_self_le (show n ≠ 0 by omega))
    (by norm_num)

theorem onePiece (ha : 0 ≤ a) (ha' : a ≤ 2) (hn : 2 ≤ n)
    (hj : j < n.log2+1) :
    ((j:ℝ)+1) * (2:ℝ)^j * ((2:ℝ)^(n.log2+1-j))^a ≤
      (8 * (n:ℝ)^a) * (((j:ℝ)+1) * (2:ℝ)^((1-a)*((j:ℝ)+1))) := by
  have e : (2:ℝ)^j * ((2:ℝ)^(n.log2+1-j))^a =
      ((2:ℝ)^(n.log2+1))^a * (2:ℝ)^((1-a)*(j:ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast (2:ℝ) j,
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
        Nat.cast_sub hj.le]
    congr 1
    ring
  have hpow : ((2:ℝ)^(n.log2+1))^a ≤ 4 * (n:ℝ)^a := by
    apply (Real.rpow_le_rpow (by positivity) (capCost hn) ha).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ n)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha'
    exact hh.trans (by norm_num)
  have hj' : (2:ℝ)^((1-a)*(j:ℝ)) ≤ 2 * (2:ℝ)^((1-a)*((j:ℝ)+1)) := by
    calc
      _ ≤ (2:ℝ)^(1 + (1-a)*((j:ℝ)+1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  rw [mul_assoc, e]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hpow hj' (by positivity) (by positivity))
    (show 0 ≤ (j:ℝ)+1 by positivity)).trans
  exact le_of_eq (by ring)

/-- A radix may use all h levels if the exponent vanishes. Otherwise take floor (1/a). -/
theorem selectWidth (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hh : 1 ≤ h) :
    ∃ d : ℕ, 1 ≤ d ∧ ((2:ℝ)^d)^a ≤ 2 ∧ (h:ℝ)/d ≤ 1 + 2*a*h := by
  rcases ha.eq_or_lt with h₀ | hpos
  · subst a
    exact ⟨h, hh, by norm_num, by simp [div_self (show (h:ℝ) ≠ 0 by positivity)]⟩
  let d := ⌊1/a⌋₊
  have hd : 1 ≤ d := Nat.le_floor (by rw [Nat.cast_one, one_le_div hpos]; linarith)
  have h₁ : (d:ℝ) * a ≤ 1 := (le_div_iff₀ hpos).mp (Nat.floor_le (by positivity))
  have h₂ : 1 ≤ 2 * a * d := by
    have hlt : 1 < ((d:ℝ)+1)*a := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (1/a))
    linarith
  refine ⟨d, hd, ?_, ?_⟩
  · rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₁).trans
      (by rw [Real.rpow_one])
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) h),
      Nat.cast_nonneg (α := ℝ) d]

end Reversals.UB
end
