module
public import Hanoi.Model

namespace Hanoi

public theorem shortest_exists_of_solution {p n k : Nat} (hk : 0 < countAt p n k) :
    ∃ l, shortest p n l := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ 0 < countAt p n j
    · obtain ⟨j, hj, hsol⟩ := h
      exact ih j hj hsol
    · refine ⟨k, hk, ?_⟩
      intro j hj
      exact Nat.eq_zero_of_not_pos (fun hsol => h ⟨j, hj, hsol⟩)

public theorem P_pos_iff (p n : Nat) : 0 < P p n ↔ ∃ k, 0 < countAt p n k := by
  constructor
  · intro h
    unfold P at h
    split at h
    · exact ⟨_, h⟩
    · omega
  · rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := shortest_exists_of_solution hk
    rw [P_eq_countAt hl]
    exact hl.1

end Hanoi
