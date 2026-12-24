module

public import Hanoi

namespace Hanoi

/-- At any fixed time, the full shortest-path count factors through the
possible boards. Each board occurs once in the summation. -/
public theorem optimal_count_by_cut {p n k l : Nat} (hp : 3 ≤ p)
    (h : shortest p n (k + l)) (us : List (State n)) (hd : us.Nodup)
    (hall : ∀ t : State n, (∀ i, t i < p) → t ∈ us) :
    P p n = viaSum p k l (fun _ => 0) us := by
  rw [P_eq_countAt h]
  exact (viaSum_eq p k l (fun _ => 0) us hd (fun _ => by omega) hall).symm

/-- Either spare peg can hold the smaller disk during the central move. -/
public theorem P_four_two : P 4 2 = 2 := by
  have hk : shortest 4 2 3 := by
    constructor
    · decide
    intro j hj
    have hh : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hh with rfl | rfl | rfl <;> decide
  rw [P_eq_countAt hk]
  decide

end Hanoi
