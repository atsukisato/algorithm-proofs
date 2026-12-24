module
public import Hanoi.Bridge
public import Hanoi.Positive

namespace Hanoi

/-- P counts every shortest legal transfer exactly once, independently of how
its moves are grouped. The starting tower on peg 0 is implicit. -/
public theorem P_counts_all_optimal_paths (p n : Nat) (hp : 3 ≤ p) :
    ∃ L : List (List (State n)), L.Nodup ∧ L.length = P p n ∧
      ∀ xs, xs ∈ L ↔ finishes p (fun _ => 0) xs ∧
        ∀ ys : List (State n), finishes p (fun _ => 0) ys → xs.length ≤ ys.length := by
  obtain ⟨k, hk⟩ := shortest_exists_of_solution (countAt_three_peg_length_pos p n hp)
  obtain ⟨L, hd, hlen, enum⟩ := optimal_enumeration hk
  obtain ⟨⟨zs, hz, hfinish⟩, hmin⟩ := (shortest_iff_minimum p n k).mp hk
  refine ⟨L, hd, hlen, ?_⟩
  intro xs
  rw [enum]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨h, fun ys hy => he.symm ▸ hmin ys hy⟩
  · rintro ⟨h, hm⟩
    exact ⟨Nat.le_antisymm (hz ▸ hm zs hfinish) (hmin xs h), h⟩

end Hanoi
