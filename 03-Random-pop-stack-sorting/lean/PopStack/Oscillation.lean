module

public import PopStack.RecordsFinite
public import PopStack.ScoreSwap
public import Mathlib.Data.Int.Interval

/-!
# Changing two entries only changes a bounded number of descent bits

Even the first pass can reverse an arbitrarily long run. To avoid a
bounded-run hypothesis on that pass, consider three well separated
discrepancies in a region that is unchanged in the input. The two
outer discrepancies have ancestors at row one. Those ancestors give
two initial ascents enclosing the middle discrepancy, a contradiction.
-/
@[expose] public section

namespace PopStack
open Finset
open scoped Classical

private def OneSide (A : Finset ℤ) (a : ℤ) (w : ℕ) : Prop :=
  (∀ i ∈ A, i + w < a) ∨ (∀ i ∈ A, a + w < i)

private theorem split_at (A : Finset ℤ) (a : ℤ) (w b : ℕ)
    (h : ∀ S ⊆ A, OneSide S a w → S.card ≤ b) : A.card ≤ 2*b + 2*w + 1 := by
  let L := A.filter fun i => i + w < a
  let R := A.filter fun i => a + w < i
  let M := Icc (a-w) (a+w)
  have hl : L.card ≤ b := h _ (filter_subset _ _) (Or.inl (fun _ hi => (mem_filter.mp hi).2))
  have hr : R.card ≤ b := h _ (filter_subset _ _) (Or.inr (fun _ hi => (mem_filter.mp hi).2))
  have hm : M.card = 2*w+1 := by unfold M; rw [Int.card_Icc]; omega
  have hs : A ⊆ L ∪ R ∪ M := by
    intro i hi
    simp only [L, R, M, mem_union, mem_filter, hi, true_and, mem_Icc]
    omega
  have hx := (card_le_card hs).trans (card_union_le _ _)
  have hy := card_union_le L R
  omega

private theorem packed (A : Finset ℤ) (d : ℕ)
    (h : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i + d < j → j + d < k → False) :
    A.card ≤ 2 * (d+1) := by
  by_cases hA : A.Nonempty
  · let l := A.min' hA
    let r := A.max' hA
    have hs : A ⊆ Icc l (l+d) ∪ Icc (r-d) r := by
      intro j hj
      have h₁ : l ≤ j := min'_le _ _ hj
      have h₂ : j ≤ r := le_max' _ _ hj
      rw [mem_union, mem_Icc, mem_Icc]
      by_contra hx
      exact h l (min'_mem _ _) j hj r (max'_mem _ _) (by omega) (by omega)
    have hx := (card_le_card hs).trans (card_union_le _ _)
    rw [Int.card_Icc, Int.card_Icc] at hx
    omega
  · simp [not_nonempty_iff_eq_empty.mp hA]

private theorem ascent_ancestor (xs : List ℕ) (i : ℤ) (r : ℕ) (hr : 1 ≤ r)
    (hd : desc (row xs r) i) :
    ∃ l : ℤ, i - r ≤ l ∧ l ≤ i + r ∧ desc (row xs 1) l ∧ ¬desc xs l := by
  induction r, hr using Nat.le_induction generalizing i with
  | base => exact ⟨i, by omega, by omega, hd, desc_inactive _ _ hd⟩
  | succ t _ ih =>
    rcases desc_neighbor (row xs t) i hd with hd' | hd'
    · obtain ⟨l, _, _, hl, hl'⟩ := ih _ hd'
      exact ⟨l, by omega, by omega, hl, hl'⟩
    · obtain ⟨l, _, _, hl, hl'⟩ := ih _ hd'
      exact ⟨l, by omega, by omega, hl, hl'⟩

private noncomputable def discrepancy (d e : ℤ → Prop) (S : Finset ℤ) : Finset ℤ :=
  S.filter fun i => d i ∧ ¬e i

private theorem discrepancy_bound {n : ℕ}
    (π σ : Equiv.Perm (Fin n)) (a b : Fin n)
    (he : ∀ i : Fin n, i ≠ a → i ≠ b → π i = σ i)
    (r : ℕ) (hr : 1 ≤ r) (S : Finset ℤ) :
    (discrepancy (desc (row (input π) r)) (desc (row (input σ) r)) S).card ≤
      2*(2*(2*(4*r+1)) + 2*(r+1) + 1) + 2*(r+1) + 1 := by
  apply split_at _ (a.val : ℤ) (r+1)
  intro A hA sA
  apply split_at _ (b.val : ℤ) (r+1)
  intro B hB sB
  apply packed B (4*r)
  intro i hi j hj k hk hij hjk
  have hi' := (mem_filter.mp (hA (hB hi))).2.1
  have hj' := (mem_filter.mp (hA (hB hj))).2
  have hk' := (mem_filter.mp (hA (hB hk))).2.1
  obtain ⟨l, hli, hil, hl, hl'⟩ := ascent_ancestor _ _ _ hr hi'
  obtain ⟨u, huk, hku, hu, hu'⟩ := ascent_ancestor _ _ _ hr hk'
  have hlc := desc_mem_cuts hl
  have huc := desc_mem_cuts hu
  rw [row_length, mem_cuts] at hlc huc
  have hs : ∀ p : Fin n, l ≤ (p.val : ℤ) → (p.val : ℤ) ≤ u+1 → π p = σ p := by
    intro p hpl hpu
    apply he
    · intro e
      subst p
      rcases sA with ha | ha
      · have := ha k (hB hk)
        omega
      · have := ha i (hB hi)
        omega
    · intro e
      subst p
      rcases sB with hb | hb
      · have := hb k hk
        omega
      · have := hb i hi
        omega
  exact hj'.2 ((desc_agree π σ l u hs hl' hu' hlc.1 huc.2 r hr j
    (by omega) (by omega)).mp hj'.1)

private theorem pivot_bound (d e : ℤ → Prop) (S : Finset ℤ) :
    (pivotCuts d S).card ≤ (pivotCuts e S).card + 2*(discrepancy d e
      (S ∪ S.image (fun i => i-1))).card := by
  let D := discrepancy d e (S ∪ S.image (fun i => i-1))
  have hs : pivotCuts d S ⊆ pivotCuts e S ∪ (D ∪ D.image (fun i => i+1)) := by
    intro i hi
    obtain ⟨hiS, hd, hd'⟩ := mem_filter.mp hi
    by_cases he : e i
    · by_cases hp : e (i-1)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiS,hp,he⟩)
      apply mem_union_right
      apply mem_union_right
      exact mem_image.mpr ⟨i-1, mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hiS),
        hd,hp⟩, by omega⟩
    · exact mem_union_right _ (mem_union_left _
        (mem_filter.mpr ⟨mem_union_left _ hiS, hd', he⟩))
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _

private theorem hole_bound (d e f g : ℤ → Prop) (S : Finset ℤ) :
    (holeCuts d e S).card ≤ (holeCuts f g S).card +
      ((discrepancy f d S).card + (discrepancy g e S).card) := by
  have hs : holeCuts d e S ⊆ holeCuts f g S ∪ (discrepancy f d S ∪ discrepancy g e S) := by
    intro i hi
    obtain ⟨hiS, hd, he⟩ := mem_filter.mp hi
    by_cases hf : f i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hiS,hf,hd⟩))
    by_cases hg : g i
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hiS,hg,he⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hiS,hf,hg⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

/-- Uniform transposition bound. Each of the two directed discrepancies
has at most 38r+17 cuts at time r. A pivot uses two cuts and a hole uses
one cut from each of two consecutive rows. -/
theorem score_swap (R : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ (n r : ℕ), 1 ≤ r → r ≤ R →
      ∀ (π : Equiv.Perm (Fin n)) (a b : Fin n),
        localCount ((Equiv.swap a b).trans π) r ≤ localCount π r + B := by
  refine ⟨228*R + 216, by omega, ?_⟩
  intro n r hr hr' π a b
  let σ := (Equiv.swap a b).trans π
  have he : ∀ i : Fin n, i ≠ a → i ≠ b → σ i = π i :=
    fun i ha hb => by simp [σ, Equiv.swap_apply_of_ne_of_ne ha hb]
  let S := cuts n
  let T := S ∪ S.image (fun i => i-1)
  let d := desc (row (input σ) r)
  let e := desc (row (input σ) (r+1))
  let f := desc (row (input π) r)
  let g := desc (row (input π) (r+1))
  have h₁ := pivot_bound d f S
  have h₂ := pivot_bound e g S
  have h₃ := hole_bound d e f g S
  have h₄ := discrepancy_bound σ π a b he r hr T
  have h₅ := discrepancy_bound σ π a b he (r+1) (by omega) T
  have he' : ∀ i : Fin n, i ≠ a → i ≠ b → π i = σ i := fun i ha hb => (he i ha hb).symm
  have h₆ := discrepancy_bound π σ a b he' r hr S
  have h₇ := discrepancy_bound π σ a b he' (r+1) (by omega) S
  change (pivotCuts d S).card + (pivotCuts e S).card + (holeCuts d e S).card ≤
    (pivotCuts f S).card + (pivotCuts g S).card + (holeCuts f g S).card + _
  dsimp only [d,e,f,g] at h₁ h₂ h₃ ⊢
  dsimp only [T] at h₄ h₅
  omega

end PopStack
end
