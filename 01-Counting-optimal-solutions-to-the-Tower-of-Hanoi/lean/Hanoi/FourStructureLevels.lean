module
public import Hanoi.FourStructureArrival
public import HanoiBousch

/-! Arithmetic for the fixed-level form of Bousch's distance estimate.
The two terms in the partition bound are charged at level L-1.
All ranks use zero-based indexing. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu FrameLevels IntervalBound

variable {n : Nat}

theorem penalty_step (l : Nat) : penalty (l+1) = penalty l + (l+1)*2^l := by
  cases l with
  | zero => rfl
  | succ l => simp only [penalty,Nat.succ_mul,Nat.pow_succ,
      ← Nat.mul_assoc]; omega

theorem penalty_id (l : Nat) : penalty l + 2^l = l*2^l+1 := by
  cases l with
  | zero => rfl
  | succ l => simp only [penalty,Nat.succ_mul]; omega

theorem cap_weight (l : Nat) {i : Nat} (h : tri l ≤ i) : weight l i = 2^l := by
  have hw := weight_mono l h
  have e := weight_at l l 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.min_self] at e
  rw [e] at hw
  unfold weight at *
  omega

private theorem weight_step (l i : Nat) : weight l i ≤ weight (l+1) i := by
  unfold weight
  rw [Nat.pow_succ]
  omega

theorem pile_level (c : Board n 4) (P : Fin 4) (l t : Nat) :
    pile (l+1) c P t + rankSum (weight l) t ≤
    pile l c P t + rankSum (weight (l+1)) t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have := weight_step l t
    unfold pile at *
    rw [rankSum,rankSum,rankSum,rankSum]
    unfold pegTerm at *
    split <;> try split
    all_goals omega

theorem mass_at_step (l : Nat) :
    rankSum (weight l) (tri (l+1)) = rankSum (weight (l+1)) (tri (l+1)) := by
  rw [show rankSum (weight (l+1)) (tri (l+1)) = penalty (l+1) by
        simpa using mass_tail (l+1) 0,tri_succ]
  simpa [penalty_step,Nat.add_assoc] using mass_tail l (l+1)

theorem pile_low (c : Board n 4) (P : Fin 4) (l t : Nat) (low : t ≤ tri (l+1)) :
    pile (l+1) c P t ≤ pile l c P t := by
  have same : ∀ i j, i ≤ j → rankSum (weight (l+1)) i + rankSum (weight l) j ≤
      rankSum (weight (l+1)) j + rankSum (weight l) i := by
    intro i j h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      have := weight_step l j
      simp only [rankSum]
      omega
  have now := same _ _ low
  rw [mass_at_step] at now
  have := pile_level c P l t
  omega

/-- The charge for the large ranks is absorbed by the three-peg
transfer and the two smaller piles at the crossing. -/
theorem early_price (c : Board n 4) (P : Fin 4) {t l k a b m : Nat}
    (large : tri (l+1) ≤ t) (few : k ≤ l)
    (cost : pile (l+1) c P n ≤ pile (l+1) c P t + (k+2)*2^(l+1))
    (first : pile l c P t ≤ a+penalty l)
    (partition : rankSum (weight l) t + k*2^l ≤ b + 2*penalty l)
    (budget : a+b+2^k+1 ≤ m) : pile (l+1) c P n ≤ m+penalty (l+1) := by
  have move := pile_level c P l t
  obtain ⟨e,eq⟩ := Nat.exists_eq_add_of_le large
  have mass₁ : rankSum (weight l) t = penalty l + (l+1+e)*2^l := by
    rw [eq,tri_succ,show tri l+l+1+e=tri l+(l+1+e) by omega,mass_tail]
  have mass₂ : rankSum (weight (l+1)) t = penalty (l+1) + e*2^(l+1) := by
    rw [eq,mass_tail]
  have comp : k*2^l + 2^l ≤ l*2^l + 2^k := by
    by_cases le : k=l
    · simp [le]
    · have := Nat.mul_le_mul_right (2^l) (show k+1 ≤ l by omega)
      rw [Nat.succ_mul] at this; exact Nat.le_trans this (Nat.le_add_right ..)
  rw [mass₁] at partition move
  rw [mass₂] at move
  have := penalty_id l
  simp only [Nat.pow_succ, Nat.add_mul,Nat.one_mul,← Nat.mul_assoc] at cost move partition
  omega

/-- Price of a late crossing, obtained from the essential-path bound. -/
theorem late_price {l t a : Nat} (large : tri (l+1) ≤ t)
    (price : frameStewart 4 (t+3) ≤ 4*a+5) : 2^(l+1) ≤ a+2 := by
  by_cases h : 2 ≤ l+1
  · have base := start_cost _ h
    have inc := (frameStewart_lengthFormula 4 (by decide)).2.2 (l+1) 3
      (by rw [width_four]; omega)
    rw [start_four] at inc
    have := monotone (Nat.add_le_add_right (show triangle (l+1) ≤ t from large) 3)
    omega
  · rw [show l=0 by omega]
    omega

end Hanoi.FourStructure
end
