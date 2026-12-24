module
public import Hanoi.RecurrenceLengths

/-! Four-peg stage indices and transfer lengths. -/

@[expose] public section
namespace Hanoi
namespace FourTable

/-- The stage and offset of n. Shared endpoints use the later stage. -/
def cell : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let (k,r) := cell n
    if r = k then (k+1,0) else (k,r+1)

theorem cell_spec (n : Nat) :
    n = start 4 (cell n).1 + (cell n).2 ∧ (cell n).2 ≤ (cell n).1 := by
  induction n with
  | zero => simp [cell, start_zero (p := 4) (by decide)]
  | succ n ih =>
    rw [cell]
    generalize cell n = a at *
    rcases a with ⟨k,r⟩
    simp only at ih ⊢
    split
    · rw [start_succ (by decide : 3 ≤ 4), width_four]
      simp only
      omega
    · simp only
      omega

def steps (n : Nat) : Nat := Propagation.cost 1 (cell n).1 (cell n).2

theorem steps_spec (n : Nat) : steps n = frameStewart 4 n := by
  obtain ⟨eq,h⟩ := cell_spec n
  have bound : (cell n).2 ≤ width 4 (cell n).1 := by rw [width_four]; omega
  exact (frameStewart_cell 1 _ _ bound).symm.trans (congrArg (frameStewart 4) eq.symm)

end FourTable
end Hanoi
end
