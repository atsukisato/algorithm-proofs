module
public import Hanoi.Model

/-!
Four-peg stages include both endpoints. Consecutive stages share a disk count.
-/

@[expose] public section
namespace Hanoi

/-- The first disk count of stage j is the triangular number j(j+1)/2. -/
def triangle (j : Nat) : Nat := j * (j + 1) / 2

/-- The paper uses all j+2 offsets from zero through j+1, including both endpoints. -/
noncomputable def fourCount (j r : Nat) : Nat := P 4 (triangle j + r)

noncomputable def fourLeft (j : Nat) : Nat := fourCount j 0

/-- Maximum on the closed interval of offsets 0 through r. -/
def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r+1 => max (maxThrough f r) (f (r+1))

noncomputable def fourMax (j : Nat) : Nat := maxThrough (fourCount j) (j+1)

theorem le_maxThrough (f : Nat → Nat) {r m : Nat} (h : r ≤ m) :
    f r ≤ maxThrough f m := by
  induction h with
  | refl =>
    cases r with
    | zero => exact Nat.le_refl _
    | succ r => exact Nat.le_max_right _ _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

theorem maxThrough_attained (f : Nat → Nat) (m : Nat) :
    ∃ r, r ≤ m ∧ maxThrough f m = f r := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ m ih =>
    rw [maxThrough]
    rcases Nat.le_total (maxThrough f m) (f (m+1)) with h | h
    · exact ⟨m+1, Nat.le_refl _, Nat.max_eq_right h⟩
    · obtain ⟨r,hr,he⟩ := ih
      exact ⟨r, Nat.le_succ_of_le hr, (Nat.max_eq_left h).trans he⟩

theorem fourCount_le_max (j r : Nat) (hr : r ≤ j+1) : fourCount j r ≤ fourMax j :=
  le_maxThrough _ hr

theorem fourMax_attained (j : Nat) : ∃ r, r ≤ j+1 ∧ fourMax j = fourCount j r :=
  maxThrough_attained _ _

theorem triangle_succ (j : Nat) : triangle (j+1) = triangle j + (j+1) := by
  unfold triangle
  rw [show (j+1) * (j+1+1) = j * (j+1) + 2 * (j+1) by grind]
  omega

/-- In the four-peg specialization of the split formula the smaller tower
ranges between consecutive triangular numbers. The other tower has k or k+1 disks. -/
def FourSplit (k n m : Nat) : Prop :=
  triangle (k-1) ≤ m ∧ m ≤ triangle k ∧ (n = m+k ∨ n = m+(k+1))

/-- The admissible offsets in one stage and the admissible disk counts in
the previous stage describe the same splits, including both endpoints. -/
theorem fourSplit_iff (j r m : Nat) :
    FourSplit (j+1) (triangle (j+1) + r) m ↔
      ∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧ m = triangle j + q := by
  unfold FourSplit
  rw [Nat.add_sub_cancel, triangle_succ]
  constructor
  · intro h
    exact ⟨m - triangle j, by omega, by omega, by omega⟩
  · rintro ⟨q,hq,hr,hm⟩
    omega

end Hanoi
end
