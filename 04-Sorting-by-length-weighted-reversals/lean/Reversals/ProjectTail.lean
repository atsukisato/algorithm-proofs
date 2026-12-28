module

public import Reversals.ProjectExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Typical inputs at every sampling rate

The exceptional event is defined in terms of the input only. All paths,
and hence all minimizing paths for all real exponents, satisfy the
conclusions on its complement.
-/
@[expose] public section
namespace Reversals
open Finset
open scoped Classical
namespace Restriction

theorem typical_many {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {x : List ℕ} (hx : x ∈ typical n) :
    ((range n).powersetCard m).card <
      8 * (((range n).powersetCard m).filter fun s => ¬ easy (List.range n) s x).card := by
  obtain ⟨hx, hout⟩ := mem_sdiff.mp hx
  have hn : x ∉ exceptional n m := fun hh => hout
    (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm,hmn⟩,hh⟩)
  unfold exceptional at hn
  rw [mem_filter] at hn
  replace hn := not_and.mp hn hx
  have h := card_filter_add_card_filter_not (s := (range n).powersetCard m)
    (fun s => easy (List.range n) s x)
  omega

theorem typical_log {n : ℕ} (hn : 2 ≤ n) {x ls : List ℕ} (hx : x ∈ typical n)
    (hp : Path x (List.range n) ls) :
    (1/32768 : ℝ) * n * n.log2 ≤ (((ls.map Nat.log2).sum : ℕ) : ℝ) := by
  have h := typical_many hn le_rfl hx
  have ht : (range n).powersetCard n = {range n} := by
    simpa using powersetCard_self (range n)
  have hkeep {z : List ℕ} (hz : z.Perm (List.range n)) : keep (range n) z = z :=
    List.filter_eq_self.mpr fun a ha => decide_eq_true
      (mem_range.mpr (List.mem_range.mp (hz.mem_iff.mp ha)))
  have hx' := (mem_sdiff.mp hx).1
  have hbad : x ∉ Count.bad (List.range n) := by
    intro hb
    have he : easy (List.range n) (range n) x := by
      unfold easy
      rw [hkeep (mem_words.mp hx'), hkeep (.refl _)]
      exact hb
    rw [ht] at h
    have hem : (({range n} : Finset (Finset ℕ)).filter
        fun s => ¬ easy (List.range n) s x) = ∅ := by
      apply filter_false_of_mem
      intro s hs
      rw [mem_singleton.mp hs]
      exact not_not.mpr he
    rw [hem, card_empty, card_singleton] at h
    omega
  have hl : n * n.log2 ≤ 4096 * (ls.map Nat.log2).sum := by
    by_contra! hlt
    exact hbad (mem_filter.mpr ⟨hx', ls, hp, by simpa using hlt⟩)
  have hl' : (n : ℝ) * n.log2 ≤ 4096 * (((ls.map Nat.log2).sum : ℕ) : ℝ) := by
    exact_mod_cast hl
  linarith [Nat.cast_nonneg (α := ℝ) (ls.map Nat.log2).sum]

theorem typical_scale (hL : LogBound 8) {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {x ls : List ℕ} (hx : x ∈ typical n) (hp : Path x (List.range n) ls) :
    (1/32768:ℝ)*m*m.log2 ≤ (ls.map fun (l : ℕ) => ψ 16 ((m:ℝ)/n*l)).sum := by
  let T := (range n).powersetCard m
  let G := T.filter fun s => ¬ easy (List.range n) s x
  have hT : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    (powersetCard_nonempty.mpr (by simpa)))
  have hG : (T.card : ℝ) ≤ 8 * G.card := by
    exact_mod_cast (typical_many hm hmn hx).le
  obtain ⟨p, hpath, hcost⟩ := path_samples (by norm_num : (0:ℝ) ≤ 8) hL hm hmn hp (.refl _)
  rw [show (2:ℝ)*8 = 16 by norm_num] at hcost
  apply (mul_le_mul_iff_right₀ hT).mp
  refine le_trans ?_ hcost
  calc
    _ ≤ (8*G.card : ℝ) * (1/32768*m*m.log2) := mul_le_mul_of_nonneg_right hG (by positivity)
    _ = ∑ _s ∈ G, (1/4096 : ℝ)*m*m.log2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ s ∈ G, expense (p s) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨hs, hh⟩ := mem_filter.mp hs
      obtain ⟨hsn, hsm⟩ := mem_powersetCard.mp hs
      have hlen : (keep s (List.range n)).length = m := by
        rw [keep_length _ List.nodup_range, List.toFinset_range, inter_eq_right.mpr hsn, hsm]
      have hl : m * m.log2 ≤ 4096 * ((p s).map Nat.log2).sum := by
        by_contra! hlt
        exact hh (mem_filter.mpr ⟨mem_words.mpr (path_perm (hpath s)), p s, hpath s,
          by rw [hlen]; exact hlt⟩)
      have hl' : (m : ℝ) * m.log2 ≤ 4096 * expense (p s) := by
        unfold expense
        exact_mod_cast hl
      linarith
    _ ≤ ∑ s ∈ T, expense (p s) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)

end Restriction
open Restriction

theorem typical_projection (hc : Coding) (hL : LogBound 8) {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : Finset (List ℕ), G ⊆ words (List.range n) ∧
      (words (List.range n) \ G).card * 2^(n/1920) ≤ 4*n*(words (List.range n)).card ∧
      ∀ x ∈ G, ∀ ls, Path x (List.range n) ls →
        (1/32768:ℝ)*n*n.log2 ≤ (((ls.map Nat.log2).sum : ℕ) : ℝ) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ n →
          (1/32768:ℝ)*m*m.log2 ≤ (ls.map fun (l : ℕ) => ψ 16 ((m:ℝ)/n*l)).sum := by
  refine ⟨typical n, sdiff_subset, typical_tail hc n, ?_⟩
  exact fun _ hx _ hp => ⟨typical_log hn hx hp, fun _ hm hmn => typical_scale hL hm hmn hx hp⟩

theorem typical_projection_large (hc : Coding) (hL : LogBound 8) {n : ℕ} (hn : 122880 ≤ n) :
    ∃ G : Finset (List ℕ), G ⊆ words (List.range n) ∧
      (words (List.range n) \ G).card * 2^(n/3840) ≤ (words (List.range n)).card ∧
      ∀ x ∈ G, ∀ ls, Path x (List.range n) ls →
        (1/32768:ℝ)*n*n.log2 ≤ (((ls.map Nat.log2).sum : ℕ) : ℝ) ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ n →
          (1/32768:ℝ)*m*m.log2 ≤ (ls.map fun (l : ℕ) => ψ 16 ((m:ℝ)/n*l)).sum := by
  refine ⟨typical n, sdiff_subset, typical_tail_large hc hn, ?_⟩
  exact fun _ hx _ hp => ⟨typical_log (by omega) hx hp, fun _ hm hmn =>
    typical_scale hL hm hmn hx hp⟩

end Reversals
end
