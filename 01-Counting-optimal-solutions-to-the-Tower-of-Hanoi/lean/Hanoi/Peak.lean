module
public import Hanoi.FourPeg

/-!
The left endpoint and the largest integer logarithm obey the same upper
recurrence. A Boolean parameter selects the range of offsets to consider.
-/

@[expose] public section
namespace Hanoi

noncomputable def stageLog (p k r : Nat) := Nat.log2 (P p (start p k + r))

/-- Packing three independent paths gives the lower bound. -/
def LowerSteps : Prop :=
  ∀ p, 4 ≤ p → ∀ k i j, i ≤ width (p+1) k → j ≤ width p (k+1) →
    2 * stageLog (p+1) k i + stageLog p (k+1) j ≤ stageLog (p+1) (k+1) (i+j)

/-- Only steps from q to q+1 with q < p enter the upper bound at p. -/
def UpperSteps (p : Nat) : Prop :=
  ∀ q, 4 ≤ q → q < p → ∃ M s : Nat, ∀ k r, r ≤ width (q+1) (k+1) → ∃ i j,
    i ≤ width (q+1) k ∧ j ≤ width q (k+1) ∧ i+j = r ∧
      stageLog (q+1) (k+1) r ≤
        2 * stageLog (q+1) k i + stageLog q (k+1) j + M * (k+1)^s

/-- False selects just the left endpoint, true the entire stage. -/
def span (u : Bool) (p k : Nat) := if u then width p k else 0

noncomputable def peak (u : Bool) (p k : Nat) :=
  maxThrough (stageLog p k) (span u p k)

noncomputable def fourPeak (u : Bool) : Nat → Nat := if u then fourMax else fourLeft

theorem log_le_peak {u : Bool} {p k r : Nat} (hr : r ≤ span u p k) :
    stageLog p k r ≤ peak u p k :=
  le_maxThrough (stageLog p k) hr

/-- Restricting to offset zero forces both child offsets to vanish. For
the full stage it suffices to bound each child by its own maximum. -/
theorem peak_step (u : Bool) {p : Nat} (recurrence : UpperSteps (p+1)) (hp : 4 ≤ p) :
    ∃ M s : Nat, ∀ k, peak u (p+1) (k+1) ≤
      2 * peak u (p+1) k + peak u p (k+1) + M * (k+1)^s := by
  obtain ⟨M, s, step⟩ := recurrence p hp (Nat.lt_succ_self p)
  refine ⟨M, s, fun k => ?_⟩
  obtain ⟨r, hr, he⟩ :=
    maxThrough_attained (stageLog (p+1) (k+1)) (span u (p+1) (k+1))
  have hr' : r ≤ width (p+1) (k+1) := by
    cases u <;> simp only [span, Bool.false_eq_true, ↓reduceIte] at hr <;> omega
  obtain ⟨i, j, hi, hj, hij, hu⟩ := step k r hr'
  have bounds : i ≤ span u (p+1) k ∧ j ≤ span u p (k+1) := by
    cases u
    · simp only [span, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      omega
    · exact ⟨hi, hj⟩
  calc
    peak u (p+1) (k+1) = stageLog (p+1) (k+1) r := he
    _ ≤ 2 * stageLog (p+1) k i + stageLog p (k+1) j + M * (k+1)^s := hu
    _ ≤ 2 * peak u (p+1) k + peak u p (k+1) + M * (k+1)^s :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (log_le_peak bounds.1))
        (log_le_peak bounds.2)) _

/-- Failure of a strict four-peg cut bounds every corresponding stage
maximum after rounding the logarithm down. -/
theorem four_peak_bound {u : Bool} {a b : Nat} (h : ¬constantAbove (fourPeak u) a b)
    (k : Nat) : b * peak u 4 k ≤ a * 2^k * copies 4 k := by
  obtain ⟨r, hr, he⟩ := maxThrough_attained (stageLog 4 k) (span u 4 k)
  have hmax : fourCount k r ≤ fourPeak u k := by
    cases u
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst r
      exact Nat.le_refl _
    · rw [span, width_four] at hr
      exact fourCount_le_max k r hr
  rw [copies_four, Nat.mul_one, peak, he, stageLog, start_four]
  change b * Nat.log2 (fourCount k r) ≤ a * 2^k
  have hn : fourCount k r ≠ 0 := Nat.ne_of_gt (P_pos 4 _ (by decide))
  apply Nat.le_of_not_gt
  intro hgt
  rw [Nat.mul_comm b] at hgt
  apply h
  refine ⟨k, Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt) ?_⟩
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_trans (Nat.log2_self_le hn) hmax) b

end Hanoi
end
