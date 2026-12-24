module
public import Hanoi.FiveIndex
public import Hanoi.FivePart
public import Hanoi.Seed

/-! Identification of the five entries with marked transfer counts. -/
@[expose] public section
namespace Hanoi

private theorem entry_plus (v w : Five) (d a i : Nat) :
    (v.plus w).entry d a i = v.entry d a i + w.entry d a i := by
  unfold Five.entry
  split
  · rfl
  · split <;> rfl

/-- Induct simultaneously on all five entries, with arbitrary cycle lengths
at least the cap. A cut may move one letter to the other side. -/
theorem five_good (paths4 : FourDecomposition) (base : SeedChecks)
    (n : Nat) (lo : 6 ≤ n) : Good n (five n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n ≤ 9
    · rw [five_init n small]
      exact seed_good base n lo small
    have hn : 10 ≤ n := by omega
    let k := (FourTable.cell n).1
    have left := five_index hn k (.inl rfl)
    have A := ih (n-k) left.2.1 left.1
    have B (ne : n ≠ triangle k) := five_index hn (k+1) (.inr ⟨ne,rfl⟩)
    have right (ne : n ≠ triangle k) := ih _ (B ne).2.1 (B ne).1
    have step := five_step n hn
    dsimp only at step
    rw [step]
    refine ⟨?_,?_⟩
    · have q : Quad 0 1 2 3 := by unfold Quad; decide
      rw [← observed_empty n 0 1, observation_step paths4 hn q, part_empty A q left.2.2.2]
      by_cases ne : n = triangle k
      · rw [ite_eq_left ne, ite_eq_left ne, Nat.add_zero]
      · rw [ite_eq_right ne, ite_eq_right ne, part_empty (right ne) q (B ne).2.2.2]
        rfl
    intro s d a e q r hr
    have rA := Nat.le_trans (Nat.le_of_lt left.2.2.1) hr
    have rB (ne : n ≠ triangle k) := Nat.le_trans (Nat.le_of_lt (B ne).2.2.1) hr
    constructor
    · rw [observation_step paths4 hn q, part_right A q left.2.2.2 rA]
      by_cases ne : n = triangle k
      · rw [ite_eq_left ne, ite_eq_left ne, Nat.add_zero]
      · rw [ite_eq_right ne, ite_eq_right ne, part_right (right ne) q (B ne).2.2.2 (rB ne)]
        rfl
    intro i j l q' u hu
    rw [observation_step paths4 hn q, part_both A q left.2.2.2 q' rA
      (Nat.lt_of_lt_of_le left.2.2.1 hu)]
    by_cases ne : n = triangle k
    · rw [ite_eq_left ne, ite_eq_left ne, Nat.add_zero]
    · rw [ite_eq_right ne, ite_eq_right ne, entry_plus, part_both (right ne) q (B ne).2.2.2
        q' (rB ne) (Nat.lt_of_lt_of_le (B ne).2.2.1 hu)]

end Hanoi
end
