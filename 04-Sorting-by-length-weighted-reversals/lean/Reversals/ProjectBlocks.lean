module

public import Reversals.ProjectIndep
import Mathlib.Tactic.Ring

/-! # Uniform marginals of a random partition

Cut a random word into consecutive chunks of m distinct labels, and discard
the remaining labels. Each chunk gives a uniform m-subset, proved by a
relabeling bijection. Independence between chunks is unnecessary here.
-/
@[expose] public section
namespace Reversals.Restriction
open Finset
open scoped Classical

def chunk (m : ℕ) (z : List ℕ) (i : ℕ) : Finset ℕ :=
  ((z.drop (i*m)).take m).toFinset

theorem chunk_mem {n m i : ℕ} (hi : i < n/m) {z : List ℕ}
    (hz : z ∈ words (List.range n)) : chunk m z i ∈ (range n).powersetCard m := by
  have hp := mem_words.mp hz
  have hnd := hp.symm.nodup List.nodup_range
  have he : z.length = n := by simpa using hp.length_eq
  have hb := (Nat.mul_le_mul_right m (show i + 1 ≤ n/m from hi)).trans
    (Nat.div_mul_le_self _ _)
  rw [add_mul, one_mul] at hb
  apply mem_powersetCard.mpr
  constructor
  · intro a ha
    rw [mem_range, ← List.mem_range, ← hp.mem_iff]
    exact List.drop_subset _ _ (List.take_subset _ _ (List.mem_toFinset.mp ha))
  · rw [chunk, List.toFinset_card_of_nodup (hnd.sublist
        ((List.take_sublist _ _).trans (List.drop_sublist _ _))),
      List.length_take, List.length_drop, he, min_eq_left (by omega)]

theorem chunk_disjoint {z : List ℕ} (hz : z.Nodup) (m : ℕ) {i j : ℕ} (hij : i < j) :
    Disjoint (chunk m z i) (chunk m z j) := by
  have hm : m ≤ j*m - i*m := by
    have h := Nat.mul_le_mul_right m (show i+1 ≤ j from hij)
    rw [add_mul, one_mul] at h
    omega
  have h := List.disjoint_take_drop (hz.sublist (List.drop_sublist (i*m) z)) hm
  rw [List.drop_drop, Nat.add_sub_of_le (Nat.mul_le_mul_right m hij.le)] at h
  exact disjoint_left.mpr fun _ ha hb =>
    h (List.mem_toFinset.mp ha) (List.take_subset _ _ (List.mem_toFinset.mp hb))

noncomputable def line (n : ℕ) (s : Finset ℕ) := s.toList ++ (range n \ s).toList

theorem line_perm {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) :
    (line n s).Perm (List.range n) := by
  have hnd : (line n s).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
    intro a ha b hb e
    subst b
    exact (mem_sdiff.mp (mem_toList.mp hb)).2 (mem_toList.mp ha)
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr
  intro a
  simp only [line, List.mem_append, mem_toList, mem_sdiff, List.mem_range, ← mem_range]
  exact ⟨fun h => h.elim (fun ha => hs ha) And.left,
         fun ha => or_iff_not_imp_left.mpr fun hn => ⟨ha, hn⟩⟩

theorem first_line {n m : ℕ} {s : Finset ℕ} (hs : s.card = m) :
    (line n s).take m = s.toList := by
  rw [line, ← hs, ← length_toList s, List.take_left]

theorem chunk_count_le {n m : ℕ} (i : ℕ) {s t : Finset ℕ}
    (hs : s ∈ (range n).powersetCard m) (ht : t ∈ (range n).powersetCard m) :
    ((words (List.range n)).filter fun z => chunk m z i = s).card ≤
      ((words (List.range n)).filter fun z => chunk m z i = t).card := by
  obtain ⟨hs, hsm⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, htm⟩ := mem_powersetCard.mp ht
  have ps := line_perm hs
  have pt := line_perm ht
  obtain ⟨f,hf,_⟩ := relabel (ps.trans pt.symm) (ps.symm.nodup List.nodup_range)
  have hst : s.toList.map f = t.toList := by
    have h := congrArg (List.take m) hf
    rwa [← List.map_take, first_line hsm, first_line htm] at h
  have hmap (l : List ℕ) : (l.map f).toFinset = l.toFinset.image f := by
    ext a
    simp
  have he : s.image f = t := by
    have h := hmap s.toList
    rw [hst, toList_toFinset, toList_toFinset] at h
    exact h.symm
  refine card_le_card_of_injOn (List.map f) ?_ (List.map_injective_iff.mpr f.injective).injOn
  intro z hz
  obtain ⟨hz, hzi⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_words.mpr ?_, ?_⟩
  · have hh := ((mem_words.mp hz).trans ps.symm).map f
    rw [hf] at hh
    exact hh.trans pt
  · unfold chunk at hzi ⊢
    rw [← List.map_drop, ← List.map_take, hmap, hzi, he]

theorem chunk_count {n m : ℕ} (i : ℕ)
    (G : Finset (Finset ℕ)) (hG : G ⊆ (range n).powersetCard m)
    {t : Finset ℕ} (ht : t ∈ (range n).powersetCard m) :
    ((words (List.range n)).filter fun z => chunk m z i ∈ G).card =
      G.card * ((words (List.range n)).filter fun z => chunk m z i = t).card := by
  rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s hs => ?_
  exact le_antisymm (chunk_count_le i (hG hs) ht) (chunk_count_le i ht (hG hs))

/-- Inputs with at least seven eighths of samples easy at size m. -/
noncomputable def exceptional (n m : ℕ) : Finset (List ℕ) :=
  (words (List.range n)).filter fun x =>
    7 * ((range n).powersetCard m).card ≤
      8 * (((range n).powersetCard m).filter fun s => easy (List.range n) s x).card

lemma words_nonempty (y : List ℕ) : (words y).Nonempty :=
  ⟨y, mem_words.mpr (.refl _)⟩

theorem chunk_easy {n m i : ℕ} (hmn : m ≤ n) (hi : i < n/m) {x : List ℕ}
    (hx : x ∈ exceptional n m) :
    7 * (words (List.range n)).card ≤
      8 * ((words (List.range n)).filter fun z => easy (List.range n) (chunk m z i) x).card := by
  let T := (range n).powersetCard m
  let G := T.filter fun s => easy (List.range n) s x
  let W := words (List.range n)
  obtain ⟨t,ht⟩ : T.Nonempty := powersetCard_nonempty.mpr (by simpa)
  have hall : W.filter (fun z => chunk m z i ∈ T) = W :=
    filter_true_of_mem fun _ hz => chunk_mem hi hz
  have hpart : W.filter (fun z => chunk m z i ∈ G) =
      W.filter (fun z => easy (List.range n) (chunk m z i) x) := by
    ext z
    simp only [G, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, chunk_mem hi h.1, h.2⟩⟩
  have htotal := chunk_count i T (Subset.refl _) ht
  have hgood := chunk_count i G (filter_subset _ _) ht
  rw [hall] at htotal
  rw [hpart] at hgood
  rw [htotal, hgood, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (mem_filter.mp hx).2

theorem mean_score {n m : ℕ} (hmn : m ≤ n) {x : List ℕ} (hx : x ∈ exceptional n m) :
    7 * (n/m) * (words (List.range n)).card ≤
      ∑ z ∈ words (List.range n), 8 * score (List.range n) (chunk m z) (n/m) x := by
  let W := words (List.range n)
  calc
    _ = ∑ _i ∈ range (n/m), 7 * W.card := by
      rw [sum_const, card_range, smul_eq_mul]; ring
    _ ≤ ∑ i ∈ range (n/m), 8 * (W.filter fun z => easy (List.range n) (chunk m z i) x).card :=
      sum_le_sum fun _ hi => chunk_easy hmn (mem_range.mp hi) hx
    _ = _ := by
      simp only [score, card_filter, mul_sum]
      rw [sum_comm]

/-- Some partition witnesses at least the average over random partitions
even after summing over the exceptional inputs. -/
theorem witness {n m : ℕ} (hmn : m ≤ n) :
    ∃ z ∈ words (List.range n),
      7 * (n/m) * (exceptional n m).card ≤
        8 * (∑ x ∈ exceptional n m, score (List.range n) (chunk m z) (n/m) x) := by
  let W := words (List.range n)
  let D := exceptional n m
  apply exists_le_of_sum_le (words_nonempty (List.range n))
  calc
    _ = ∑ _x ∈ D, 7 * (n/m) * W.card := by
      rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
    _ ≤ ∑ x ∈ D, ∑ z ∈ W, 8 * score (List.range n) (chunk m z) (n/m) x :=
      sum_le_sum fun _ hx => mean_score hmn hx
    _ = _ := by simp only [mul_sum]; rw [sum_comm]

end Reversals.Restriction
end
