module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An averaging argument on permutations with no measure-theoretic
hypotheses. A rank near the beginning and an ascent a little farther
to its right give a long journey, even allowing for the first pass. -/
@[expose] public section
namespace PopStack
open Finset
open scoped Classical
abbrev Perms (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def Beats (s : Finset (Fin n)) (π : Perms n) (x : Fin n) : Prop :=
  ∀ i ∈ s, π i < π x

/-- Moving a winner to a marked slot is injective on (input, slot). -/
theorem beats_count (s : Finset (Fin n)) (x : Fin n) :
    s.card * (univ.filter fun π : Perms n => Beats s π x).card ≤
      Fintype.card (Perms n) := by
  let W := univ.filter fun π : Perms n => Beats s π x
  let f : s × W → Perms n := fun a => (Equiv.swap x a.1.val).trans a.2.val
  have win (a : s × W) (j : s) (hj : j ≠ a.1) :
      f a j.val < f a a.1.val := by
    have h := (mem_filter.mp a.2.property).2
    have hne : j.val ≠ x := fun h' => (ne_of_lt (h j.val j.property)) (congrArg a.2.val h')
    change a.2.val (Equiv.swap x a.1.val j.val) <
      a.2.val (Equiv.swap x a.1.val a.1.val)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne (fun h' => hj (Subtype.ext h'))]
    exact h j.val j.property
  have hi : Function.Injective f := by
    intro a b e
    have ha : a.1 = b.1 := by
      by_contra h
      have h₁ := win a b.1 (Ne.symm h)
      rw [e] at h₁
      exact (not_lt_of_ge (win b a.1 h).le) h₁
    apply Prod.ext ha
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := DFunLike.congr_fun e (Equiv.swap x a.1.val i)
    simp only [f, Equiv.trans_apply, ha, Equiv.swap_apply_self] at h
    exact h
  simpa only [Fintype.card_prod, Fintype.card_coe, W] using Fintype.card_le_of_injective f hi

noncomputable def above (s : Finset (Fin n)) (π : Perms n) : ℕ :=
  (univ.filter (Beats s π)).card

theorem above_sum (s : Finset (Fin n)) :
    s.card * ∑ π : Perms n, above s π ≤ n * Fintype.card (Perms n) := by
  simp only [above, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  have h := Finset.sum_le_sum (s := univ) (fun x _ => beats_count s x)
  simpa only [Finset.card_filter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using h

theorem above_witness (s : Finset (Fin n)) (hs : s.Nonempty) (π : Perms n) :
    ∃ i ∈ s, n - (π i).val ≤ above s π + 1 := by
  obtain ⟨i, hi, h⟩ := s.exists_max_image π hs
  refine ⟨i, hi, ?_⟩
  have he : (univ.filter (Beats s π)).card = (Ioi (π i)).card := by
    apply card_bij' (fun j _ => π j) (fun y _ => π.symm y)
    · intro j hj
      exact mem_Ioi.mpr ((mem_filter.mp hj).2 i hi)
    · intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun j hj => ?_⟩
      rw [π.apply_symm_apply]
      exact lt_of_le_of_lt (h j hj) (mem_Ioi.mp hy)
    · simp
    · simp
  rw [Fin.card_Ioi] at he
  unfold above
  omega


/-- It suffices that the entry at i cannot get past the first 2k
positions in the initial pass. The argument is independent of the
choice of the score (for example the number of odd gaps). -/
theorem average_bound (r c : ℕ) (hn : 2 * (c + 1) < n)
    (T V : Perms n → ℕ)
    (step : ∀ π : Perms n, ∀ i k j : Fin n, i < k → k < j → j.val < 2*k.val →
      π k < π j → n ≤ (n - (π i).val) + 2*k.val + 2*r + T π + V π) :
    c * (Fintype.card (Perms n) * n) ≤
      2 * (n * Fintype.card (Perms n)) +
        c * (Fintype.card (Perms n) * (1 + 2*(c+1) + 2*r) +
          (∑ π, T π) + (∑ π, V π)) := by
  let k : Fin n := ⟨c+1, by omega⟩
  let u : Fin n := ⟨2*(c+1), hn⟩
  let s := Iio k
  let t := Ioo k u
  have hsc : s.card = c+1 := Fin.card_Iio k
  have htc : t.card = c := by
    rw [show t = Ioo k u from rfl, Fin.card_Ioo]
    change 2*(c+1) - (c+1) - 1 = c
    omega
  let bad := fun π : Perms n => if Beats t π k then 1 else 0
  have hp (π : Perms n) : n ≤
      above s π + n * bad π + (1 + 2*(c+1) + 2*r + T π + V π) := by
    by_cases h : Beats t π k
    · simp only [bad, ite_eq_left h, mul_one]
      omega
    obtain ⟨i, hi, hh⟩ := above_witness s (card_pos.mp (by omega)) π
    unfold Beats at h
    push Not at h
    obtain ⟨j, hj, hle⟩ := h
    obtain ⟨hkj, hju⟩ := mem_Ioo.mp hj
    have hlt : π k < π j := lt_of_le_of_ne hle (fun e => hkj.ne (π.injective e))
    have hstep := step π i k j (mem_Iio.mp hi) hkj hju hlt
    have : k.val = c+1 := rfl
    omega
  have h₁ := (Nat.mul_le_mul_right (∑ π, above s π)
    (show c ≤ s.card by omega)).trans (above_sum s)
  have h₂ : c * (∑ π, bad π) ≤ Fintype.card (Perms n) := by
    simpa only [htc, card_filter, bad] using beats_count t k
  have h₃ := Nat.mul_le_mul_left c (Finset.sum_le_sum (s := univ) (fun i _ => hp i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h₃
  have h₄ : c * (n * ∑ π, bad π) ≤ n * Fintype.card (Perms n) := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left n h₂
  linarith only [h₃, h₁, h₄]
end PopStack
end
