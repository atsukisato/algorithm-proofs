module

public import Reversals.Project
public import Reversals.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential moment for disjoint restrictions

For a fixed partition, successive restrictions may be relabeled without
changing the orders induced on preceding parts. This is the finite
counting form of independence. All estimates use integer arithmetic.
-/
@[expose] public section
namespace Reversals.Restriction
open Finset
open scoped Classical

/-- A weight unaffected by relabeling a block. -/
def Invariant (s : Finset ℕ) (w : List ℕ → ℕ) : Prop :=
  ∀ f : Equiv.Perm ℕ, (∀ a ∉ s, f a = a) → ∀ x : List ℕ, w (x.map f) = w x

theorem weighted_le {s : Finset ℕ} {y u v : List ℕ} (hy : y.Nodup)
    (hu : u.Perm (keep s y)) (hv : v.Perm (keep s y))
    {w : List ℕ → ℕ} (hw : Invariant s w) :
    (∑ x ∈ fiber y s u, w x) ≤ ∑ x ∈ fiber y s v, w x := by
  obtain ⟨f, hfix, hf⟩ := move_fiber hy hu hv
  apply sum_le_sum_of_injOn (List.map f) (List.map_injective_iff.mpr f.injective).injOn
  · exact image_subset_iff.mpr fun _ hx => hf hx
  · exact fun _ _ => (hw f hfix _).ge
  · exact fun _ _ _ => Nat.zero_le _

theorem weighted_fraction {s : Finset ℕ} {y : List ℕ} (hy : y.Nodup)
    {w : List ℕ → ℕ} (hw : Invariant s w)
    (g : Finset (List ℕ)) (hg : g ⊆ words (keep s y)) :
    (∑ x ∈ words y with keep s x ∈ g, w x) =
       g.card * (∑ x ∈ fiber y s (keep s y), w x) := by
  rw [← sum_fiberwise_eq_sum_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun u hu => ?_
  have hp := mem_words.mp (hg hu)
  exact le_antisymm (weighted_le hy hp (.refl _) hw) (weighted_le hy (.refl _) hp hw)

/-- Exponential multiplier for an easy order on m symbols. -/
def base (m : ℕ) := 2 ^ (2 + m / 64)

theorem base_bad_card (hc : Coding) {y : List ℕ} (hy : y.Nodup) (hm : 2 ≤ y.length) :
    base y.length * (Count.bad y).card ≤ 2 * (words y).card := by
  by_cases h : 64 ≤ y.length
  · have he : y.length / 64 ≤ y.length * y.length.log2 / 8 := by
      have h1 : 1 ≤ y.length.log2 := (Nat.le_log2 (by omega)).mpr hm
      have h2 := Nat.le_mul_of_pos_right y.length h1
      omega
    have hl := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) he
    calc
      _ = 2 * (2 * (Count.bad y).card * 2^(y.length/64)) := by
        rw [base, pow_add]; ring
      _ ≤ 2 * (2 * (Count.bad y).card * 2^(y.length*y.length.log2/8)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
      _ ≤ _ := Nat.mul_le_mul_left _ (Count.bad_card hc hy h)
  · obtain ⟨g, hsub, hhalf, hgood⟩ := Count.hard hc y.length hm y hy rfl
    have hs : Count.bad y ⊆ words y \ g := by
      intro x hx
      obtain ⟨hx, ls, hp, hb⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨hx, fun hxg => ?_⟩
      have hgr := hgood x hxg ls hp
      have hbr : 4096 * (((ls.map Nat.log2).sum : ℕ) : ℝ) <
          (y.length : ℝ) * y.length.log2 := by exact_mod_cast hb
      linarith
    have he := card_le_card hs
    rw [card_sdiff_of_subset hsub] at he
    rw [base, show y.length / 64 = 0 by omega]
    omega

abbrev easy (y : List ℕ) (s : Finset ℕ) (x : List ℕ) : Prop :=
  keep s x ∈ Count.bad (keep s y)

noncomputable def factor (m : ℕ) (y : List ℕ) (s : Finset ℕ) (x : List ℕ) : ℕ :=
  if easy y s x then base m else 1

theorem one_block (hc : Coding) {s : Finset ℕ} {y : List ℕ} (hy : y.Nodup)
    {m : ℕ} (hm : 2 ≤ m) (hlen : (keep s y).length = m)
    {w : List ℕ → ℕ} (hw : Invariant s w) :
    (∑ x ∈ words y, w x * factor m y s x) ≤ 3 * ∑ x ∈ words y, w x := by
  have hfull : (words y).filter (fun x => keep s x ∈ words (keep s y)) = words y := by
    apply filter_true_of_mem
    exact fun _ hx => mem_words.mpr (List.Perm.filter _ (mem_words.mp hx))
  have ht := weighted_fraction hy hw (words (keep s y)) (Subset.refl _)
  rw [hfull] at ht
  have hb := weighted_fraction hy hw (Count.bad (keep s y)) (filter_subset _ _)
  have hh : (∑ x ∈ words y with easy y s x, w x) * base m ≤
      2 * ∑ x ∈ words y, w x := by
    unfold easy
    rw [hb, ht, mul_comm _ (base m), ← mul_assoc, ← mul_assoc, ← hlen]
    exact Nat.mul_le_mul_right _ (base_bad_card hc (hy.filter _) (by omega))
  calc
    _ ≤ ∑ x ∈ words y, (w x + (if easy y s x then w x * base m else 0)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases he : easy y s x <;> simp [factor, he]
    _ = (∑ x ∈ words y, w x) + (∑ x ∈ words y with easy y s x, w x) * base m := by
      rw [sum_add_distrib, ← sum_filter, sum_mul]
    _ ≤ _ := by omega

theorem keep_disjoint {s t : Finset ℕ} (hd : Disjoint t s) {f : Equiv.Perm ℕ}
    (hf : ∀ a ∉ s, f a = a) (x : List ℕ) : keep t (x.map f) = keep t x := by
  have hf' : ∀ a ∈ t, f a = a := fun a ha => hf a (disjoint_left.mp hd ha)
  have he : ∀ a, f a ∈ t ↔ a ∈ t := by
    intro a
    exact ⟨fun h => (f.injective (hf' _ h)) ▸ h, fun h => (hf' _ h).symm ▸ h⟩
  have hp : (fun a => decide (a ∈ t)) ∘ f = (fun a => decide (a ∈ t)) := by
    funext a
    simp [he]
  rw [keep, List.filter_map, hp]
  have h : (keep t x).map f = (keep t x).map id := by
    apply List.map_congr_left
    intro a ha
    exact hf' _ (of_decide_eq_true (List.mem_filter.mp ha).2)
  simpa [keep] using h

/-- Number of easy blocks among the first b blocks. -/
noncomputable def score (y : List ℕ) (A : ℕ → Finset ℕ) (b : ℕ) (x : List ℕ) :=
  ((range b).filter fun i => easy y (A i) x).card

theorem moment_bound (hc : Coding) {y : List ℕ} (hy : y.Nodup) {m : ℕ} (hm : 2 ≤ m)
    (A : ℕ → Finset ℕ) (b : ℕ) (hlen : ∀ i < b, (keep (A i) y).length = m)
    (hd : ∀ i j, i < j → j < b → Disjoint (A i) (A j)) :
    (∑ x ∈ words y, (base m) ^ score y A b x) ≤ 3 ^ b * (words y).card := by
  have hpow (x : List ℕ) : (base m) ^ score y A b x =
      ∏ i ∈ range b, factor m y (A i) x := by
    rw [score, ← prod_const, prod_filter]
    rfl
  simp_rw [hpow]
  clear hpow
  induction b with
  | zero => simp
  | succ b ih =>
    let w := fun x => ∏ i ∈ range b, factor m y (A i) x
    have hw : Invariant (A b) w := by
      intro f hf x
      refine prod_congr rfl fun i hi => ?_
      unfold factor easy
      rw [keep_disjoint (hd i b (mem_range.mp hi) (by omega)) hf]
    simp_rw [prod_range_succ]
    refine (one_block hc hy hm (hlen b (by omega)) hw).trans ?_
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (fun i hi => hlen i (by omega))
      (fun i j hij hj => hd i j hij (by omega)))

end Reversals.Restriction
end
