module

public import AMQ.Ghosts
public import AMQ.Storage
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-!
# Packing the compressed filter

A code for a compressed state serializes the two block-local multisets
by rank in the chosen covering block. This file uses a decoder and a proof
of representation for every legal history rather than allocating storage
for the unbounded logical state.
-/

namespace AMQ.Ghosts

open Fingerprint

variable {u M n t r d D s : ℕ} {ε : ℝ}

abbrev Code (C : Blocks M t r) (D s : ℕ) :=
  Store M t ⊕ Σ a : Fin (t+1), ↥(C.family a.val) ×
    Store r (t-a.val) × Store r D × Store M s

theorem code_card (C : Blocks M t r) (D s : ℕ) :
    Fintype.card (Code C D s) = coverCodeCount M r t D s C.family := by
  simp only [Code, coverCodeCount, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_coe, card_store]

noncomputable def lookup {P : Finset (Fin M)} (hP : P.card = r) (i : Fin r) :=
  ((Finset.equivFinOfCardEq hP).symm i).val

private theorem lookup_list {P : Finset (Fin M)} (hP : P.card = r)
    (x : Multiset (Fin M)) (hx : ∀ v ∈ x, v ∈ P) :
    ∃ y : Multiset (Fin r), y.map (lookup hP) = x := by
  induction x using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @cons v x ih =>
    obtain ⟨y,hy⟩ := ih (fun w hw => hx w (Multiset.mem_cons_of_mem hw))
    let i := Finset.equivFinOfCardEq hP ⟨v,hx _ (Multiset.mem_cons_self _ _)⟩
    refine ⟨i ::ₘ y,?_⟩
    rw [Multiset.map_cons, hy]
    simp [i, lookup]

private theorem lookup_store {P : Finset (Fin M)} (hP : P.card = r) {k : ℕ}
    (x : Multiset (Fin M)) (hx : ∀ v ∈ x, v ∈ P) (hc : x.card ≤ k) :
    ∃ code : Store r k, (unpad code).map (lookup hP) = x := by
  obtain ⟨y,hy⟩ := lookup_list hP x hx
  have h : y.card ≤ k := by simpa [← hy] using hc
  exact ⟨pad k y, by rw [unpad_pad _ h,hy]⟩

noncomputable def decode (C : Blocks M t r) (D s : ℕ) : Code C D s →
    Multiset (Fin M) ⊕ Packed M
  | .inl raw => .inl (unpad raw)
  | .inr ⟨a,P,x,y,z⟩ =>
    let read := lookup (C.size a.val (Nat.le_of_lt_succ a.isLt) P.val P.property)
    .inr ⟨a.val,P.val,(unpad x).map read,(unpad y).map read,unpad z⟩

theorem decode_packed {C : Blocks M t r} {p : Packed M} {k : ℕ}
    (hfit : Fits C k d p) (hk : k ≤ n) (hd : d ≤ D) (hs : s+t = n+D) :
    ∃ code : Code C D s, decode C D s code = .inr p := by
  have hblock := C.size p.a hfit.support p.block hfit.choice
  have hx : p.extra.card ≤ t - p.a := by have := hfit.duplicates; omega
  have hz : p.fresh.card ≤ s := by have := hfit.later; omega
  obtain ⟨x,hex⟩ := lookup_store hblock p.extra hfit.extra_mem hx
  obtain ⟨y,hey⟩ := lookup_store hblock p.removed hfit.removed_mem (hfit.deletions.trans hd)
  refine ⟨.inr ⟨⟨p.a,Nat.lt_succ_of_le hfit.support⟩,⟨p.block,hfit.choice⟩,x,y,pad s p.fresh⟩,?_⟩
  simp only [decode, hex, hey, unpad_pad _ hz]


/-- Every state needed during a legal execution admits a fixed-length code. -/
theorem feasible (u n D : ℕ) {m : ℕ}
    (C : Blocks M t r) (ht : 0 < t) (hM : 0 < M) (hs : s + t = n + D)
    (hε : ((n : ℝ) + r) / M ≤ ε)
    (hc : coverCodeCount M r t D s C.family ≤ 2 ^ m) :
    Feasible u n D ε m := by
  let _ : Nonempty (Code C D s) := ⟨.inl (blank M t)⟩
  apply (correct C u n D ht hM hε).packVia (decode C D s) _ (by rw [code_card]; exact hc)
  intro w S d hw h
  rcases reachable C ht hw h with ⟨x,hx,hc'⟩ | ⟨p,hp,hfit⟩
  · exact ⟨.inl (pad t x), by rw [hx]; simp only [decode, unpad_pad _ hc']⟩
  · rw [hp]
    exact decode_packed hfit hw.card_le hw.budget_le hs

end AMQ.Ghosts
