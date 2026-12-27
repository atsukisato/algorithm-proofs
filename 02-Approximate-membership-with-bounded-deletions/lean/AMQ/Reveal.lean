module

public import AMQ.Shuffle
public import AMQ.Restrict
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-!
# Entropy while revealing the unreserved labels

A block W of labels is reserved inside S. The other M labels are exposed
in a fresh uniform order. The chain rule compares the entropy of W before
and after a prefix, and gives an exact sum for the next-label entropies.
-/

namespace AMQ.Law

open Finset Real
open scoped Classical

noncomputable section

private def lists (j : ℕ) {α : Type} (s : Finset α) : Finset (List α) :=
  univ.image (fun e : Fin j ↪ ↥s => List.ofFn (fun i => (e i).val))

private theorem lists_card (j : ℕ) {α : Type} (s : Finset α) :
    (lists j s).card ≤ s.card.descFactorial j := by
  unfold lists
  apply card_image_le.trans
  rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]

variable {Ω α A B : Type} [Fintype Ω] (p : Law Ω) {M N d : ℕ}
  {Y : Ω → Finset α} (hY : ∀ x, (Y x).card = M) (C : Ω → A)

/-- The conditioning data after revealing j entries of the random order. -/
def prefixData (j : ℕ) (z : Shuffled Ω M) := (C z.1,(order hY z).take j)

omit [Fintype Ω] in
private theorem take_mem_lists (z : Shuffled Ω M) (s : Finset α)
    (hs : Y z.1 ⊆ s) (j : ℕ) (hj : j ≤ M) :
    (order hY z).take j ∈ lists j s := by
  let f : Fin j → Fin M := fun i => ⟨i.val,i.isLt.trans_le hj⟩
  let e : Fin j ↪ ↥s :=
    ⟨fun i => ⟨entry hY (f i) z, hs (entry_mem hY (f i) z)⟩,
      fun i k h => Fin.ext (congrArg (fun a : Fin M => a.val)
        (entry_injective hY z (show entry hY (f i) z = entry hY (f k) z from congrArg (fun r : ↥s => r.val) h)))⟩
  refine mem_image.mpr ⟨e,mem_univ _,?_⟩
  apply List.ext_getElem (by simp [min_eq_left hj])
  intro i _ _
  simp only [List.getElem_take, order, List.getElem_ofFn]
  rfl

/-- Upper bound for a prefix when only a superset of the shuffled
alphabet is known. -/
theorem H_take_le (S : Ω → Finset α) (hS : ∀ x, (S x).card = N)
    (hy : ∀ x, Y x ⊆ S x) (j : ℕ) (hj : j ≤ M) :
    (p.shuffle M).H (fun z => (order hY z).take j) (fun z => (C z.1,S z.1)) ≤
      Real.log (N.descFactorial j) := by
  refine (p.shuffle M).H_le_const (fun z => (order hY z).take j)
    (fun z => (C z.1,S z.1)) (fun c => lists j c.2) (K := N.descFactorial j) ?_ ?_
  · intro z
    exact take_mem_lists hY z (S z.1) (hy z.1) j hj
  · intro z
    simpa only [hS] using lists_card j (S z.1)

section

variable [DecidableEq α] (W : Ω → Fin d → α) (S : Ω → Finset α)

/-- Conditioning on the prefix costs at most the difference between
two logarithms of falling factorials. -/
theorem H_reveal (hS : ∀ x, (S x).card = N)
    (hy : ∀ x, Y x = S x \ univ.image (W x)) (j : ℕ) (hj : j ≤ M) :
    p.H W (fun x => (C x,S x)) + log (M.descFactorial j) - log (N.descFactorial j) ≤
      (p.shuffle M).H (fun z => W z.1) (fun z => (prefixData hY C j z,S z.1)) := by
  let P := fun z : Shuffled Ω M => (order hY z).take j
  let D := fun x => (C x,S x)
  let U := fun z : Shuffled Ω M => W z.1
  let V := fun z : Shuffled Ω M => D z.1
  let q := p.shuffle M
  have hex : q.H P (fun z => (V z,U z)) = log (M.descFactorial j) := by
    refine p.H_take hY (fun i => (D i,W i)) ?_ j hj
    intro x y h
    simp only [D, Prod.mk.injEq] at h
    rw [hy x,hy y,h.1.2,h.2]
  have hle : q.H P V ≤ log (N.descFactorial j) :=
    p.H_take_le hY C S hS (fun i => by rw [hy]; exact sdiff_subset) j hj
  have hw : q.H U V = p.H W D := p.H_shuffle M W D
  have he := q.H_swap U P V
  rw [q.chain, q.chain, hex, hw] at he
  have hr : q.H U (fun z => (V z,P z)) =
      q.H U (fun z => (prefixData hY C j z,S z.1)) := by
    refine q.H_congr ?_ (fun _ _ _ => Iff.rfl)
    intro x y
    simp only [P,V,D,prefixData,Prod.mk.injEq]
    tauto
  rw [← hr]
  change p.H W D + _ - _ ≤ _
  linarith

end

/-- Conditioning on a longer prefix can only decrease the entropy
of the next entry. The set itself need not be known from C and W. -/
theorem H_entries_antitone (W : Ω → B) :
    Antitone (fun j : Fin M => (p.shuffle M).H (entry hY j)
      (fun z => (prefixData hY C j.val z,W z.1))) := by
  intro j k hjk
  let X := fun i => (C i,W i)
  let V := fun t (z : Shuffled Ω M) => (X z.1,(order hY z).take t)
  have hr (l : Fin M) : (p.shuffle M).H (entry hY l)
      (fun z => (prefixData hY C l.val z,W z.1)) = (p.shuffle M).H (entry hY l) (V l.val) := by
    refine (p.shuffle M).H_congr ?_ (fun _ _ _ => Iff.rfl)
    intro x y
    simp only [prefixData,X,V,Prod.mk.injEq]
    tauto
  change (p.shuffle M).H (entry hY k) _ ≤ (p.shuffle M).H (entry hY j) _
  rw [hr,hr]
  have he : (p.shuffle M).H (entry hY j) (V j.val) =
      (p.shuffle M).H (entry hY k) (V j.val) := p.H_entry_swap hY X j k le_rfl hjk
  rw [he]
  refine (p.shuffle M).H_refine _ ?_
  intro x y h
  simp only [V, Prod.mk.injEq] at h ⊢
  have hp := congrArg (List.take j.val) h.2
  rw [List.take_take, List.take_take, min_eq_left (show j.val ≤ k.val from hjk)] at hp
  exact ⟨h.1,hp⟩


/-- The sum of the next-label entropies is the entropy of the full list. -/
private theorem H_all_entries (W : Ω → B) :
    (∑ j : Fin M, (p.shuffle M).H (entry hY j)
      (fun z => (prefixData hY C j.val z,W z.1))) =
      (p.shuffle M).H (order hY) (fun z => (C z.1,W z.1)) := by
  let P := fun j (z : Shuffled Ω M) => (order hY z).take j
  let V := fun z : Shuffled Ω M => (C z.1,W z.1)
  let q := p.shuffle M
  let F := fun j => q.H (P j) V
  have hs (j : Fin M) : q.H (entry hY j) (fun z => (prefixData hY C j.val z,W z.1)) =
      F (j.val + 1) - F j.val := by
    have hc : F (j.val+1) = q.H (fun z => (P j.val z, entry hY j z)) V := by
      refine q.H_congr (fun _ _ => Iff.rfl) ?_
      intro x y _
      simp only [P, order_succ hY _ j.val j.isLt, List.append_singleton_inj, Prod.mk.injEq]
    rw [hc, chain, add_sub_cancel_left]
    refine q.H_congr ?_ (fun _ _ _ => Iff.rfl)
    intro x y
    simp only [P,V,prefixData,Prod.mk.injEq]
    tauto
  have h0 : F 0 = 0 := q.H_zero (fun _ _ _ => by simp [P])
  have hM : P M = order hY := by
    funext z
    exact List.take_of_length_le (order_length hY z).le
  calc
    _ = ∑ j : Fin M, (F (j.val+1) - F j.val) := sum_congr rfl fun j _ => hs j
    _ = F M - F 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j),sum_range_sub]
    _ = _ := by rw [h0,sub_zero]; unfold F; rw [hM]

/-- Given the block W, the list reveals exactly the old set S and
the independent ordering of its M remaining labels. -/
theorem H_entries_sum [DecidableEq α] (W : Ω → Fin d → α) (S : Ω → Finset α)
    (hy : ∀ x, Y x = S x \ univ.image (W x)) (hw : ∀ x a, W x a ∈ S x) :
    (∑ j : Fin M, (p.shuffle M).H (entry hY j)
      (fun z => (prefixData hY C j.val z,W z.1))) =
      p.H (fun i => (S i,W i)) C - p.H W C + log M.factorial := by
  let D := fun i => (C i,W i)
  let V := fun z : Shuffled Ω M => D z.1
  let U := fun z : Shuffled Ω M => S z.1
  let q := p.shuffle M
  have hrec (z : Shuffled Ω M) : U z = (order hY z).toFinset ∪ univ.image (W z.1) := by
    have hset : (order hY z).toFinset = Y z.1 := by
      ext a
      rw [List.mem_toFinset, mem_order hY]
    have hsub : univ.image (W z.1) ⊆ S z.1 := by
      intro a ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact hw _ _
    rw [hset,hy,sdiff_union_of_subset hsub]
  have hzero : q.H U (fun z => (V z,order hY z)) = 0 := by
    refine q.H_zero ?_
    intro x y h
    simp only [V,D,Prod.mk.injEq] at h
    rw [hrec x,hrec y,h.1.2,h.2]
  have hex : q.H (order hY) (fun z => (V z,U z)) = log M.factorial := by
    have hx (i k : Ω) (h : (D i,S i) = (D k,S k)) : Y i = Y k := by
      simp only [D,Prod.mk.injEq] at h
      rw [hy i, hy k, h.1.2,h.2]
    have he := p.H_take hY (fun i => (D i,S i)) hx M le_rfl
    have htake (z : Shuffled Ω M) : (order hY z).take M = order hY z :=
      List.take_of_length_le (order_length hY z).le
    simp_rw [htake, Nat.descFactorial_self] at he
    exact he
  have hchain := q.H_swap (order hY) U V
  have hu : q.H U V = p.H S D := p.H_shuffle M S D
  rw [chain, chain, hzero, hex, hu, add_zero] at hchain
  rw [H_all_entries, hchain, p.H_swap S W C, p.chain, add_sub_cancel_left]

end
end AMQ.Law
