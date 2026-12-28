module

public import Reversals.ProjectDefs
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of one restricted reversal

We count incidences between samples and subsets of a reversed interval.
The first moment controls long reversals, the second factorial moment
controls short reversals that usually vanish under restriction.
-/
@[expose] public section
namespace Reversals.Restriction
open Finset

/-- Count pairs $(s,t)$ with $s$ an $m$-sample and $t$ an $r$-subset
of the fixed set $v$ contained in $s$. -/
theorem incidence {n m r : ℕ} {v : Finset ℕ} (hv : v ⊆ range n) (hr : r ≤ m) :
    (∑ s ∈ (range n).powersetCard m, (v ∩ s).card.choose r) =
       v.card.choose r * (n-r).choose (m-r) := by
  have h (s : Finset ℕ) : (v ∩ s).card.choose r =
      ∑ t ∈ v.powersetCard r, if t ⊆ s then (1 : ℕ) else 0 := by
    rw [← card_powersetCard, ← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext t
    simp only [mem_powersetCard, mem_filter, subset_inter_iff]
    tauto
  simp_rw [h]
  rw [sum_comm]
  have h' (t : Finset ℕ) (ht : t ∈ v.powersetCard r) :
      (∑ s ∈ (range n).powersetCard m, if t ⊆ s then (1 : ℕ) else 0) =
        (n-r).choose (m-r) := by
    obtain ⟨hv', he⟩ := mem_powersetCard.mp ht
    rw [← sum_filter, ← card_eq_sum_ones, card_filter_powersetCard_subset _ _ _
      (hv'.trans hv) (by omega), he, card_range]
  rw [sum_congr rfl h', sum_const, smul_eq_mul, card_powersetCard]

theorem moment {n m r : ℕ} {v : Finset ℕ} (hv : v ⊆ range n) (hr : r ≤ m) :
    (∑ s ∈ (range n).powersetCard m, ((v ∩ s).card.choose r : ℝ)) * (n.choose r : ℝ) =
      ((range n).powersetCard m).card * (v.card.choose r : ℝ) * (m.choose r : ℝ) := by
  have h : (∑ s ∈ (range n).powersetCard m, (v ∩ s).card.choose r) * n.choose r =
      ((range n).powersetCard m).card * v.card.choose r * m.choose r := by
    rw [incidence hv hr, card_powersetCard, card_range,
      mul_right_comm (n.choose m), Nat.choose_mul hr]
    ring
  exact_mod_cast h

theorem first_moment {n m : ℕ} {v : Finset ℕ} (hv : v ⊆ range n) (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    (∑ s ∈ (range n).powersetCard m, ((v ∩ s).card : ℝ)) =
      ((range n).powersetCard m).card * ((m : ℝ) / n * v.card) := by
  have h := moment hv (r := 1) (m := m) (by omega)
  simp only [Nat.choose_one_right] at h
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply mul_right_cancel₀ hn.ne'
  rw [h]
  field_simp

theorem choose_two_le (k : ℕ) : (k.choose 2 : ℝ) * 2 ≤ (k : ℝ)^2 := by
  rw [Nat.cast_choose_two]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem le_choose_two {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ)^2 ≤ (k.choose 2 : ℝ) * 4 := by
  rw [Nat.cast_choose_two]
  have hk' : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith

theorem log_le_choose (k : ℕ) : k.log2 ≤ k.choose 2 := by
  by_cases h : k ≤ 2
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  exact (Nat.log2_le_self k).trans (by
    rw [Nat.choose_two_right]
    apply Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr
    exact Nat.mul_le_mul_left k (by omega))

theorem pairs_moment {n m : ℕ} {v : Finset ℕ} (hv : v ⊆ range n) (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    (∑ s ∈ (range n).powersetCard m, ((v ∩ s).card.log2 : ℝ)) ≤
      ((range n).powersetCard m).card * ((m : ℝ) / n * v.card) ^ 2 := by
  let b : ℝ := ((range n).powersetCard m).card
  have hb : 0 ≤ b := Nat.cast_nonneg _
  let t : ℝ := ∑ s ∈ (range n).powersetCard m, ((v ∩ s).card.choose 2 : ℝ)
  have ht : 0 ≤ t := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : t * (n.choose 2 : ℝ) = b * (v.card.choose 2 : ℝ) * (m.choose 2 : ℝ) :=
    moment hv hm
  apply le_trans (b := t)
  · exact sum_le_sum fun s _ => Nat.cast_le.mpr (log_le_choose _)
  apply (mul_le_mul_iff_left₀ (pow_pos hn 2)).mp
  calc
    t * (n : ℝ)^2 ≤ t * (n.choose 2 * (4:ℝ)) :=
      mul_le_mul_of_nonneg_left (le_choose_two (hm.trans hmn)) ht
    _ = b * ((v.card.choose 2 : ℝ)*2) * ((m.choose 2 : ℝ)*2) := by rw [← mul_assoc, h]; ring
    _ ≤ b * (v.card : ℝ)^2 * (m : ℝ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (choose_two_le _) hb)
        (choose_two_le _) (by positivity) (by positivity)
    _ = b * ((m : ℝ) / n * v.card) ^ 2 * (n : ℝ)^2 := by field_simp

/-- A linear majorant based at the mean, avoiding a derivative at zero. -/
theorem root_majorant {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y ^ ((1:ℝ)/4) ≤ x ^ ((1:ℝ)/4) * (1 + y/x) := by
  have h : (y/x)^((1:ℝ)/4) ≤ 1 + y/x := by
    rcases le_total (y/x) 1 with h|h
    · have b := Real.rpow_le_rpow (div_nonneg hy hx.le) h
        (by norm_num : (0:ℝ) ≤ 1/4)
      rw [Real.one_rpow] at b
      exact b.trans (le_add_of_nonneg_right (div_nonneg hy hx.le))
    · have b := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/4 ≤ 1)
      rw [Real.rpow_one] at b
      exact b.trans (le_add_of_nonneg_left zero_le_one)
  rw [Real.div_rpow hy hx.le, div_le_iff₀ (Real.rpow_pos_of_pos hx _), mul_comm] at h
  exact h

theorem long_moment {C : ℝ} (hC : 0 ≤ C) (hL : LogBound C) {n m : ℕ}
    {v : Finset ℕ} (hv : v ⊆ range n) (hvp : 0 < v.card) (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    (∑ s ∈ (range n).powersetCard m, ((v ∩ s).card.log2 : ℝ)) ≤
      ((range n).powersetCard m).card * (2*C*((m : ℝ)/n*v.card)^((1:ℝ)/4)) := by
  let x := (m : ℝ)/n*v.card
  have hm' : 0 < m := by omega
  have hn : 0 < n := by omega
  have hx : 0 < x := by unfold x; positivity
  let F := (range n).powersetCard m
  have h : (∑ s ∈ F, ((v ∩ s).card : ℝ)) = F.card * x := first_moment hv hm hmn
  calc
    _ ≤ ∑ s ∈ F, C * x^((1:ℝ)/4) * (1 + ((v ∩ s).card : ℝ)/x) := by
      refine sum_le_sum fun s _ => (hL _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (root_majorant hx (Nat.cast_nonneg _)) hC
    _ = F.card * (2*C*x^((1:ℝ)/4)) := by
      rw [← mul_sum, sum_add_distrib, sum_const, ← sum_div, h, mul_div_cancel_right₀ _ hx.ne',
        nsmul_eq_mul]
      ring

theorem sample_cost {C : ℝ} (hC : 0 ≤ C) (hL : LogBound C) {n m : ℕ}
    {v : Finset ℕ} (hv : v ⊆ range n) (hvp : 0 < v.card) (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    (∑ s ∈ (range n).powersetCard m, ((v ∩ s).card.log2 : ℝ)) ≤
      ((range n).powersetCard m).card * ψ (2*C) ((m : ℝ)/n*v.card) := by
  rw [ψ, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact le_min (pairs_moment hv hm hmn) (long_moment hC hL hv hvp hm hmn)

end Reversals.Restriction
end
