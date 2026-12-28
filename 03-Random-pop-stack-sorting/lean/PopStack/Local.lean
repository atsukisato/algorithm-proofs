module

public import PopStack.Finite

@[expose] public section

/-! # Descent propagation for finite pop-stack passes -/
namespace PopStack

/-- A descent between positions `i` and `i+1`, extended by false off the list. -/
def desc (xs : List ℕ) (i : ℤ) : Prop :=
  0 ≤ i ∧ ∃ a b, xs[i.toNat]? = some a ∧ xs[i.toNat + 1]? = some b ∧ b < a

private theorem desc_tail (u v : List ℕ) (i : ℤ) (hi : (u.length : ℤ) ≤ i) :
    desc (u ++ v) i ↔ desc v (i - u.length) := by
  unfold desc
  rw [List.getElem?_append_right (by omega : u.length ≤ i.toNat),
      List.getElem?_append_right (by omega : u.length ≤ i.toNat + 1),
      show (i - u.length).toNat = i.toNat - u.length by omega,
      show i.toNat + 1 - u.length = i.toNat - u.length + 1 by omega]
  simp only [and_iff_right (by omega : 0 ≤ i), and_iff_right (by omega : 0 ≤ i - u.length)]

private theorem desc_excluded {u : List ℕ} (hs : u.Pairwise (· < ·))
    (i : ℤ) : ¬desc u i := by
  rintro ⟨_, a, b, ha, hb, hba⟩
  obtain ⟨ia, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨ib, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact (List.pairwise_iff_getElem.mp hs _ _ ia ib (by omega)).not_gt hba

private theorem desc_scan (a : ℕ) (z xs : List ℕ) (i : ℤ)
    (hs : (a :: z).Pairwise (· < ·)) (h : desc (scan a z xs) i) :
    ¬desc (z.reverse ++ a :: xs) i ∧
    (desc (z.reverse ++ a :: xs) (i - 1) ∨ desc (z.reverse ++ a :: xs) (i + 1)) := by
  induction xs generalizing a z i with
  | nil =>
    rw [scan] at h
    exact False.elim (desc_excluded hs i h)
  | cons b xs ih =>
    rw [scan] at h
    split at h
    next hb =>
      have hs' : (b :: a :: z).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hz
        · exact hb
        · exact hb.trans ((List.pairwise_cons.mp hs).1 _ hz)
      simpa using ih b (a :: z) i hs' h
    next hb =>
      have hin := h.1
      rcases lt_trichotomy i (z.length : ℤ) with hi | hi | hi
      · -- The just emitted block is increasing.
        exfalso
        apply desc_excluded hs i
        unfold desc at h
        rw [List.getElem?_append_left (by simp; omega : i.toNat < (a :: z).length),
            List.getElem?_append_left (by simp; omega : i.toNat + 1 < (a :: z).length)] at h
        exact h
      · -- A descent at the boundary needs a nonsingleton on at least one side.
        subst i
        constructor
        · rw [desc_tail _ _ _ (by simp)]
          simp [desc, hb]
        cases z with
        | cons c z =>
          left
          have hc := (List.pairwise_cons.mp hs).1 c (by simp)
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          rw [desc_tail _ _ _ (by simp)]
          simpa [desc] using hc
        | nil =>
          right
          cases xs with
          | nil => simp [desc, scan, hb] at h
          | cons c xs =>
            by_cases hc : c < b
            · simp [desc, hc]
            · simp [scan, hc, desc, hb] at h
      · -- Transport both the descent and its parent past the flushed block.
        rw [desc_tail _ _ _ (by simp; omega)] at h
        have aux := ih b [] _ (by simp) h
        simp only [List.reverse_nil, List.nil_append] at aux
        rw [show z.reverse ++ a :: b :: xs = (a :: z).reverse ++ b :: xs by simp]
        constructor
        · rw [desc_tail _ _ _ (by simp; omega), List.length_reverse]
          exact aux.1
        rcases aux.2 with dl | dr
        · left
          have hd := dl.1
          rw [desc_tail _ _ _ (by rw [List.length_reverse]; omega), List.length_reverse,
            show i - 1 - (a :: z).length = i - (a :: z).length - 1 by omega]
          exact dl
        · right
          rw [desc_tail _ _ _ (by simp; omega), List.length_reverse,
            show i + 1 - (a :: z).length = i - (a :: z).length + 1 by omega]
          exact dr

private theorem desc_pop (xs : List ℕ) (i : ℤ) (h : desc (pop xs) i) :
    ¬ desc xs i ∧ (desc xs (i - 1) ∨ desc xs (i + 1)) := by
  cases xs with
  | nil => simp [pop, desc] at h
  | cons a xs => simpa using desc_scan a [] xs i (by simp) h

theorem desc_inactive (xs : List ℕ) (i : ℤ) : desc (pop xs) i → ¬ desc xs i :=
  fun h => (desc_pop xs i h).1

theorem desc_neighbor (xs : List ℕ) (i : ℤ) :
    desc (pop xs) i → desc xs (i - 1) ∨ desc xs (i + 1) :=
  fun h => (desc_pop xs i h).2

theorem desc_short (xs : List ℕ) (i : ℤ) :
    desc (pop xs) i → desc (pop xs) (i+1) → ¬ desc (pop xs) (i+2) := by
  intro d₁ d₂ d₃
  rcases desc_neighbor _ _ d₂ with h | h
  · exact desc_inactive _ _ d₁ (by simpa using h)
  · exact desc_inactive _ _ d₃ (by rw [show i + 2 = i + 1 + 1 by omega]; exact h)

end PopStack
end
