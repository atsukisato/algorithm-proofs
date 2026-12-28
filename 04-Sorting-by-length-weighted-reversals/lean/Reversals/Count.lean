module

public import Reversals.ProjectDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the code to a lower bound on the number of hard arrangements -/
@[expose] public section
namespace Reversals
open Finset

def Coding : Prop :=
  ∀ y : List ℕ, ∃ decode : List Bool → List ℕ,
    ∀ (x ls : List ℕ), Path y x ls → ∃ bits : List Bool,
      decode bits = x ∧ bits.length ≤ y.length + 13 * (ls.map Nat.log2).sum

namespace Count

def codes : ℕ → Finset (List Bool)
  | 0 => {[]}
  | b + 1 => insert [] (((codes b).image (false :: ·)) ∪ ((codes b).image (true :: ·)))

lemma codes_mem {x : List Bool} {b : ℕ} (h : x.length ≤ b) : x ∈ codes b := by
  induction b generalizing x with
  | zero => simp_all [codes]
  | succ b ih =>
    cases x with
    | nil => simp [codes]
    | cons v xs =>
      have hx := ih (x := xs) (by simpa using h)
      cases v <;> simp [codes, hx]

lemma codes_card (b : ℕ) : (codes b).card < 2^(b+1) := by
  induction b with
  | zero => simp [codes]
  | succ b ih =>
    have aux (s t : Finset (List Bool)) (hs : s.card ≤ (codes b).card)
        (ht : t.card ≤ (codes b).card) :
        (insert [] (s ∪ t)).card < 2^(b+1+1) := by
      have h := card_insert_le ([] : List Bool) (s ∪ t)
      have := card_union_le s t
      rw [pow_succ]
      omega
    exact aux _ _ card_image_le card_image_le

lemma word_card {y : List ℕ} (hy : y.Nodup) :
    (words y).card = y.length.factorial := by
  rw [words, List.toFinset_card_of_nodup (List.nodup_permutations y hy), List.length_permutations]

/-- The last half of the factors in m! suffice. -/
lemma fact {m : ℕ} (hm : 64 ≤ m) :
    2^(m + 13*(m*m.log2/4096) + 2 + m*m.log2/8) ≤ m.factorial := by
  have h6 : 6 ≤ m.log2 := (Nat.le_log2 (by omega)).2 hm
  have hl : 2^(m.log2 - 1) ≤ m/2 := by
    have hb := Nat.log2_self_le (n:=m) (by omega)
    conv at hb => lhs; rhs; rw [show m.log2 = m.log2 - 1 + 1 by omega]
    rw [pow_succ] at hb
    omega
  have hprod : m * 6 ≤ m * m.log2 := Nat.mul_le_mul_left _ h6
  have h2 : m ≤ 2*(m - m/2) := by omega
  have h3 := Nat.mul_le_mul_left (m.log2 - 1) h2
  rw [Nat.sub_mul, one_mul, ← mul_assoc, Nat.sub_mul, one_mul] at h3
  calc
    _ ≤ 2^((m.log2 - 1)*(m - m/2)) := Nat.pow_le_pow_right (by decide) (by
      rw [mul_comm m.log2 m] at h3
      have ht : (m.log2 - 1) * (m - m/2) * 2 = (m.log2*2-2)*(m-m/2) := by
        rw [mul_right_comm, Nat.sub_mul, one_mul]
      omega)
    _ = (2^(m.log2-1))^(m-m/2) := pow_mul _ _ _
    _ ≤ (m/2).factorial * (m/2)^(m-m/2) := by
      simpa using Nat.mul_le_mul (Nat.factorial_pos (m/2)) (Nat.pow_le_pow_left hl (m-m/2))
    _ ≤ _ := Nat.factorial_mul_pow_sub_le_factorial (by omega)

open scoped Classical

noncomputable def bad (y : List ℕ) : Finset (List ℕ) := by
  classical
  exact (words y).filter (fun x => ∃ ls, Path x y ls ∧
    4096 * (ls.map Nat.log2).sum < y.length * y.length.log2)

lemma bad_card (hc : Coding) {y : List ℕ} (hy : y.Nodup) (hm : 64 ≤ y.length) :
    2 * (bad y).card * 2^(y.length*y.length.log2/8) ≤ (words y).card := by
  obtain ⟨dec, hd⟩ := hc y
  let t := y.length + 13*(y.length*y.length.log2/4096)
  have hsub : bad y ⊆ (codes t).image dec := by
    intro x hx
    obtain ⟨_,ls,hp,hs⟩ := mem_filter.mp hx
    obtain ⟨bits,hb,hl⟩ := hd x _ hp.symm
    rw [List.map_reverse, List.sum_reverse] at hl
    exact mem_image.mpr ⟨bits,codes_mem (by unfold t; omega),hb⟩
  have hle := (card_le_card hsub).trans card_image_le
  have hbound := hle.trans (codes_card t).le
  rw [word_card hy]
  refine le_trans ?_ (fact hm)
  rw [pow_add, show y.length + 13*(y.length*y.length.log2/4096) + 2 = t + 1 + 1 by rfl,
    pow_succ (2:ℕ) (t+1), mul_comm _ 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbound)

lemma hard (hc : Coding) : HardHalf (1/4096) := by
  intro m hm ys hy hlen
  subst m
  have hsub : bad ys ⊆ words ys := filter_subset _ _
  refine ⟨words ys \ bad ys, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hsub]
    by_cases h : 64 ≤ ys.length
    · have h1 := bad_card hc hy h
      have h2 := Nat.le_mul_of_pos_right (2*(bad ys).card) (show 0 < 2^(ys.length*ys.length.log2/8) by positivity)
      omega
    · have hsmall : bad ys ⊆ {ys} := by
        intro x hx
        obtain ⟨_,ls,hp,hs⟩ := mem_filter.mp hx
        have hl := Nat.log2_le_self ys.length
        have hs' := Nat.mul_le_mul (show ys.length ≤ 63 by omega) (show ys.length.log2 ≤ 63 by omega)
        have hz : (ls.map Nat.log2).sum = 0 := by omega
        clear hs' hl h hm hy hsub hs
        cases hp with
        | nil => simp
        | cons u v w hv ht =>
          have hm : 1 ≤ v.length.log2 := (Nat.le_log2 (by omega)).2 hv
          simp only [List.map_cons,List.sum_cons] at hz
          omega
      have hm2 := Nat.factorial_le hm
      rw [word_card hy]
      have ht := card_le_card hsmall
      rw [card_singleton] at ht
      change 2 ≤ ys.length.factorial at hm2
      omega
  · intro x hx ls hp
    have hle : ys.length * ys.length.log2 ≤ 4096 * (ls.map Nat.log2).sum := by
      by_contra! h
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,ls,hp,h⟩)
    have hr : (ys.length:ℝ) * ys.length.log2 ≤ 4096 * (((ls.map Nat.log2).sum : ℕ) : ℝ) := by
      exact_mod_cast hle
    linarith
end Count
end Reversals
end
