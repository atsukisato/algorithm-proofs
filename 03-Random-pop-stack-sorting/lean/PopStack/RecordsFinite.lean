module

public import PopStack.Records
public import PopStack.Local
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range

/-!
# Finite permutation inequalities

The displacement inequality applies directly to a trajectory of the finite
list operator. The key fact about `scan` is that all the cuts between the
old and new positions of an entry were descents before the pass.
-/
@[expose] public section
namespace PopStack

open Finset
open scoped Classical

private def CrossesDesc (xs ys : List ℕ) : Prop :=
  ∀ x (i : ℤ), ((xs.idxOf x : ℤ) ≤ i ∧ i < ys.idxOf x) ∨
    ((ys.idxOf x : ℤ) ≤ i ∧ i < xs.idxOf x) → desc xs i

private theorem prepend_run {xs ys u : List ℕ} (hu : u.Pairwise (· < ·))
    (h : CrossesDesc xs ys) : CrossesDesc (u.reverse ++ xs) (u ++ ys) := by
  intro x i hi
  by_cases mem : x ∈ u
  · have mem' : x ∈ u.reverse := by simpa using mem
    rw [List.idxOf_append_of_mem mem', List.idxOf_append_of_mem mem] at hi
    have h₁ := List.idxOf_lt_length_iff.mpr mem
    have h₂ := List.idxOf_lt_length_iff.mpr mem'
    have hl := List.length_reverse (as := u)
    have z₁ : i.toNat < u.reverse.length := by omega
    have z₂ : i.toNat + 1 < u.reverse.length := by omega
    have ord : u.reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hu
    unfold desc
    rw [List.getElem?_append_left z₁, List.getElem?_append_left z₂,
        List.getElem?_eq_getElem z₁, List.getElem?_eq_getElem z₂]
    exact ⟨by omega, _, _, rfl, rfl,
      List.pairwise_iff_getElem.mp ord _ _ z₁ z₂ (by omega)⟩
  · have mem' : x ∉ u.reverse := by simpa using mem
    rw [List.idxOf_append_of_notMem mem', List.idxOf_append_of_notMem mem,
        List.length_reverse] at hi
    have ih := h x (i - u.length) (by omega)
    have hz : u.reverse.length ≤ i.toNat := by rw [List.length_reverse]; omega
    unfold desc
    rw [List.getElem?_append_right hz, List.getElem?_append_right (by omega),
        List.length_reverse, show i.toNat - u.length = (i - u.length).toNat by omega,
        show i.toNat + 1 - u.length = (i - u.length).toNat + 1 by omega]
    exact ⟨by omega, ih.2⟩

private theorem scan_crosses (a : ℕ) (z xs : List ℕ)
    (hz : (a :: z).Pairwise (· < ·)) :
    CrossesDesc (z.reverse ++ a :: xs) (scan a z xs) := by
  induction xs generalizing a z with
  | nil =>
    have he : CrossesDesc [] [] := fun _ _ h => by omega
    simpa [scan] using prepend_run hz he
  | cons b xs ih =>
    rw [scan]
    split
    next hb =>
      have hs : (b :: a :: z).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hz⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl | ht
        · exact hb
        · exact hb.trans ((List.pairwise_cons.mp hz).1 _ ht)
      simpa using ih b (a :: z) hs
    next =>
      simpa using prepend_run hz (ih b [] (by simp))

/-- Every cut that a moving entry crosses was a descent in the input row. -/
theorem crossed_desc (xs : List ℕ) (x : ℕ) (i : ℤ)
    (hi : ((xs.idxOf x : ℤ) ≤ i ∧ i < (pop xs).idxOf x) ∨
      (((pop xs).idxOf x : ℤ) ≤ i ∧ i < xs.idxOf x)) : desc xs i := by
  have h : CrossesDesc xs (pop xs) := by
    cases xs with
    | nil => intro _ _ h; simp [pop] at h; omega
    | cons a xs => simpa [pop] using scan_crosses a [] xs (by simp)
  exact h x i hi

theorem step_bound (xs : List ℕ) (r : ℕ) (hr : 1 ≤ r) (x : ℕ) :
    ((row xs r).idxOf x : ℤ) - 2 ≤ (row xs (r + 1)).idxOf x ∧
    ((row xs (r + 1)).idxOf x : ℤ) ≤ (row xs r).idxOf x + (2 : ℤ) := by
  cases r with
  | zero => omega
  | succ s =>
    let u := row xs s
    let v := pop u
    let a : ℤ := v.idxOf x
    let b : ℤ := (pop v).idxOf x
    change a - 2 ≤ b ∧ b ≤ a + 2
    have cross : ∀ i, (a ≤ i ∧ i < b) ∨ (b ≤ i ∧ i < a) → desc (pop u) i :=
      crossed_desc v x
    constructor
    · by_contra h
      exact desc_short u b (cross _ (by omega)) (cross _ (by omega)) (cross _ (by omega))
    · by_contra h
      exact desc_short u a (cross _ (by omega)) (cross _ (by omega)) (cross _ (by omega))

/-- The finite list evolution realizes the abstract local hypotheses. -/
theorem finite_trace (xs : List ℕ) (x r : ℕ) (hr : 1 ≤ r) (t : ℕ) :
    DescentTrace (fun s => desc (row xs (r + s)))
      (fun s => ((row xs (r + s)).idxOf x : ℤ)) t where
  inactive s _ i := desc_inactive (row xs (r + s)) i
  neighbor s _ i := desc_neighbor (row xs (r + s)) i
  speed s _ := step_bound xs (r + s) (by omega) x
  right s _ eq := by
    change ((pop (row xs (r + s))).idxOf x : ℤ) = (row xs (r + s)).idxOf x + (2 : ℤ) at eq
    exact ⟨crossed_desc _ x _ (by omega), crossed_desc _ x _ (by omega)⟩
  left s _ eq := by
    change ((pop (row xs (r + s))).idxOf x : ℤ) = (row xs (r + s)).idxOf x - (2 : ℤ) at eq
    exact ⟨crossed_desc _ x _ (by omega), crossed_desc _ x _ (by omega)⟩

/-- The cuts strictly inside a list of length n, in zero-based indexing. -/
def cuts (n : ℕ) : Finset ℤ := (range (n - 1)).image fun i : ℕ => (i : ℤ)

theorem mem_cuts {n : ℕ} {i : ℤ} : i ∈ cuts n ↔ 0 ≤ i ∧ i + 1 < n := by
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    have hj' := mem_range.mp hj
    omega
  · intro hi
    exact mem_image.mpr ⟨i.toNat, mem_range.mpr (by omega), by omega⟩

theorem cuts_interval (n : ℕ) : CutInterval (cuts n) := by
  intro a ha b hb i hlo hhi
  rw [mem_cuts] at ha hb ⊢
  omega

theorem desc_mem_cuts {xs : List ℕ} {i : ℤ} (h : desc xs i) : i ∈ cuts xs.length := by
  obtain ⟨hi, _, _, _, h', _⟩ := h
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp h'
  rw [mem_cuts]
  omega

variable {n : ℕ}

/-- Number of parity changes in the ordered list of descents in row r. -/
noncomputable def gapCount (π : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  (oddGaps (desc (row (input π) r)) (cuts n)).card

/-- Upper bound on the gap count computed from adjacent descent bits. -/
noncomputable def localCount (π : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  let d := desc (row (input π) r)
  let e := desc (row (input π) (r + 1))
  (pivotCuts d (cuts n)).card + (pivotCuts e (cuts n)).card + (holeCuts d e (cuts n)).card

theorem gapCount_le_local (π : Equiv.Perm (Fin n)) (r : ℕ) :
    gapCount π r ≤ localCount π r :=
  oddGaps_le_local _ _ (cuts_interval n)

/-- After the first pass, displacement over any time interval is bounded by
its length plus the odd-gap count at the beginning of the interval. -/
theorem finite_displacement (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r) (x t : ℕ) :
    (((row (input π) (r + t)).idxOf x : ℤ) - (row (input π) r).idxOf x).natAbs
      ≤ t + gapCount π r := by
  apply displacement_le_oddGaps (finite_trace (input π) x r hr t) (cuts_interval n)
  intro _ _ i h _ _
  simpa using desc_mem_cuts (xs := row (input π) (r + 0)) h

theorem rank_distance_le (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (x : ℕ) (hx : x < n) :
    x - (row (input π) r).idxOf x ≤ passes π + gapCount π r := by
  have h := finite_displacement π r hr x (passes π)
  rw [row_eq_range π _ (by omega)] at h
  have hx' : (List.range n).idxOf x = x := by
    simpa using List.get_idxOf (@List.nodup_range n) ⟨x, by simpa⟩
  rw [hx'] at h
  omega

/-- Shortfall of the largest remaining rightward distance from n−1. -/
noncomputable def slack (π : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  n - 1 - (range n).sup (fun x => x - (row (input π) r).idxOf x)

theorem finite_lower (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r) :
    n - 1 ≤ slack π r + passes π + gapCount π r := by
  have h : (range n).sup (fun x => x - (row (input π) r).idxOf x) ≤
      passes π + gapCount π r :=
    Finset.sup_le fun x hx => rank_distance_le π r hr x (mem_range.mp hx)
  unfold slack
  omega

theorem finite_lower_local (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r) :
    n - 1 ≤ slack π r + passes π + localCount π r :=
  (finite_lower π r hr).trans (Nat.add_le_add_left (gapCount_le_local π r) _)

private theorem initial_position (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (input π).idxOf (π i).val = i.val := by
  have nd := (input_perm π).symm.nodup List.nodup_range
  have h := List.get_idxOf nd ⟨i.val, by simp⟩
  simpa [input] using h

private theorem descent_values {xs : List ℕ} {i : ℕ} (d : desc xs i)
    (hi : i + 1 < xs.length) :
    xs[i + 1] < xs[i] := by
  obtain ⟨_, a, b, h₁, h₂, h⟩ := d
  simp only [Int.toNat_natCast, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < xs.length by omega), Option.some.injEq] at h₁ h₂
  simpa only [h₁, h₂] using h

theorem desc_chain {xs : List ℕ} (k j : ℕ) (h : k < j) (hj : j < xs.length)
    (hd : ∀ p : ℕ, k ≤ p → p < j → desc xs p) :
    xs[j] < xs[k] := by
  induction j, h using Nat.le_induction with
  | base => exact descent_values (hd k le_rfl (by omega)) hj
  | succ j hj' ih =>
    exact lt_trans (descent_values (hd j (by omega) (by omega)) hj)
      (ih (by omega) (fun p h₁ h₂ => hd p h₁ (by omega)))

/-- An increasing pair to the right of an entry bounds how far that entry
can get in its first pass, even before run lengths are bounded by three. -/
theorem first_position_le (π : Equiv.Perm (Fin n)) (i k j : Fin n)
    (hi : i < k) (hkj : k < j) (ha : π k < π j) :
    (row (input π) 1).idxOf (π i).val ≤ j.val := by
  change (pop (input π)).idxOf (π i).val ≤ j.val
  by_contra h
  have hd : ∀ p : ℕ, k.val ≤ p → p < j.val → desc (input π) p := by
    intro p hp hp'
    apply crossed_desc (input π) (π i).val
    rw [initial_position]
    omega
  have bad := desc_chain (xs := input π) k.val j.val hkj (by simp) hd
  have inv : (π j).val < (π k).val := by simpa [input] using bad
  exact (not_lt.mpr ha.le) inv

theorem position_le (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r) (x : ℕ) :
    (row (input π) r).idxOf x ≤ (row (input π) 1).idxOf x + 2 * (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have h := step_bound (input π) r hr x
    omega

/-- An initially large entry in a short prefix gives a deterministic lower
bound in terms of the number of odd gaps in one chosen later row. -/
theorem finite_prefix (π : Equiv.Perm (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (i k j : Fin n) (hi : i < k) (hkj : k < j) (hj : j.val < 2*k.val)
    (ha : π k < π j) :
    n ≤ (n - (π i).val) + 2*k.val + 2*r + passes π + gapCount π r := by
  have h₁ := first_position_le π i k j hi hkj ha
  have h₂ := position_le π r hr (π i).val
  have h₃ := rank_distance_le π r hr (π i).val (π i).isLt
  omega

end PopStack
end
