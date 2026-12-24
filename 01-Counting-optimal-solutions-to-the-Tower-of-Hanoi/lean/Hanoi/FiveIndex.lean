module
public import Hanoi.Five

/-! Admissible splits and the recurrence for the five counts. -/
@[expose] public section
namespace Hanoi

open FourTable

theorem triangle_mono {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [triangle_succ]; omega

private theorem phase (n : Nat) :
    triangle (cell n).1 ≤ n ∧ n < triangle ((cell n).1+1) := by
  obtain ⟨eq,le⟩ := cell_spec n
  rw [start_four] at eq
  rw [triangle_succ]
  omega

theorem cell_index {k n : Nat} (hl : triangle k ≤ n) (hu : n < triangle (k+1)) :
    (cell n).1 = k := by
  have h := phase n
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun e => Nat.not_lt_of_ge (Nat.le_trans (triangle_mono e) h.1) hu
  · exact Nat.le_of_not_lt fun e => Nat.not_lt_of_ge (Nat.le_trans (triangle_mono e) hl) h.2

private theorem cap_le {m k : Nat} (hm : 0 < m) (h : m ≤ triangle k) : markCap m ≤ k := by
  unfold markCap
  apply Nat.le_of_not_lt
  intro lt
  have := triangle_mono (show k ≤ (cell (m-1)).1 by omega)
  have := (phase (m-1)).1
  omega

private theorem cap_gt {n k : Nat} (h : triangle k < n) : k < markCap n := by
  unfold markCap
  apply Nat.lt_of_not_ge
  intro le
  have := triangle_mono le
  have := (phase (n-1)).2
  omega

/-- Every recursive call uses a smaller row at or above the seeds. The
child needs at most the length of the insertion word and strictly fewer
marks than the parent, including at a shared stage endpoint. -/
theorem five_index {n : Nat} (hn : 10 ≤ n) :
    let k := (FourTable.cell n).1
    ∀ b, b = k ∨ (n ≠ triangle k ∧ b = k+1) →
      6 ≤ n-b ∧ n-b < n ∧ markCap (n-b) < markCap n ∧ markCap (n-b) ≤ 2^(b-1)-1 := by
  intro k b hb
  obtain ⟨lo,hi⟩ : triangle k ≤ n ∧ n < triangle (k+1) := phase n
  have hk : 4 ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    have := triangle_mono (show k+1 ≤ 4 by omega)
    have : triangle 4 = 10 := by decide
    omega
  have prev : triangle k = triangle (k-1) + k := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using triangle_succ (k-1)
  rw [triangle_succ] at hi
  have seed_bound : 6 ≤ triangle (k-1) :=
    triangle_mono (show 3 ≤ k-1 by omega)
  have lower : 6 ≤ n-b := by omega
  have cap := cap_le (m := n-b) (k := k) (by omega) (by omega)
  refine ⟨lower, by omega, ?_, ?_⟩
  · by_cases eq : n = triangle k
    · exact Nat.lt_of_le_of_lt (cap_le (k := k-1) (by omega) (by omega))
        (cap_gt (by omega))
    · exact Nat.lt_of_le_of_lt cap (cap_gt (by omega))
  · have p : b-2 < 2^(b-2) := Nat.lt_two_pow_self
    rw [show b-1 = b-2+1 by omega, Nat.pow_succ]
    omega

/-- Each admissible split contributes one term to the five counts. -/
def five (n : Nat) : Five :=
  if n ≤ 9 then seed n else
    let k := (cell n).1
    let first := (five (n-k)).part k
    if n = triangle k then first else first.plus ((five (n-(k+1))).part (k+1))
termination_by n
decreasing_by
  all_goals
    have lt := (five_index (n := n) (by omega) _ (.inl rfl)).2.1
    omega

theorem five_init (n : Nat) (hn : n ≤ 9) : five n = seed n := by
  rw [five, ite_eq_left hn]

theorem five_step (n : Nat) (hn : 10 ≤ n) :
    let k := (FourTable.cell n).1
    five n = if n = triangle k then (five (n-k)).part k
      else ((five (n-k)).part k).plus ((five (n-(k+1))).part (k+1)) := by
  intro k
  rw [five, ite_eq_right (by omega)]

end Hanoi
end
