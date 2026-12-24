module
public import Hanoi.FiveIndex

/-! Reading the five-entry recurrence on closed triangular stages. -/
@[expose] public section
namespace Hanoi

def zeroFive : Five := ⟨0,0,0,0,0⟩

def stageRow (k r : Nat) : Five := five (triangle k + r)

def initRows : List Five := [seed 6, seed 7, seed 8, seed 9, (seed 6).part 4]

theorem stageRow_init (r : Nat) (h : r ≤ 4) :
    stageRow 3 r = (initRows[r]?).getD zeroFive := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact five_init 6 (by decide)
  · exact five_init 7 (by decide)
  · exact five_init 8 (by decide)
  · exact five_init 9 (by decide)
  · change five 10 = (seed 6).part 4
    have eq : five 10 = (five 6).part 4 := five_step 10 (by decide)
    rw [eq, five_init 6 (by decide)]

private theorem plus_zero (v : Five) : v.plus zeroFive = v := by
  cases v
  rfl

private theorem zero_plus (v : Five) : zeroFive.plus v = v := by
  simp [Five.plus, zeroFive]

/-- Interior entries receive one contribution from each adjacent offset.
The boundary entries receive just one contribution each. -/
theorem stageRow_step {k r : Nat} (hk : 3 ≤ k) (hr : r ≤ k+2) :
    stageRow (k+1) r =
      (if r ≤ k+1 then (stageRow k r).part (k+1) else zeroFive).plus
      (if r = 0 then zeroFive else (stageRow k (r-1)).part (k+2)) := by
  have lo : 10 ≤ triangle (k+1) := triangle_mono (Nat.succ_le_succ hk)
  have he := five_step (triangle (k+1)+r) (by omega)
  dsimp only at he
  have h₁ := triangle_succ k
  unfold stageRow
  rw [he]
  by_cases e : r ≤ k+1
  · have h₂ := triangle_succ (k+1)
    rw [cell_index (k := k+1) (by omega) (by omega), ite_eq_left e,
      show triangle (k+1) + r - (k+1) = triangle k + r by omega]
    by_cases z : r = 0
    · rw [ite_eq_left z, plus_zero, ite_eq_left (by omega)]
    · rw [ite_eq_right z, ite_eq_right (by omega),
        show triangle (k+1) + r - (k+1+1) = triangle k + (r-1) by omega]
  · have endpt : triangle (k+1) + r = triangle (k+2) := by
      rw [show r = k+2 by omega]
      exact (triangle_succ (k+1)).symm
    rw [cell_index (k := k+2) (by omega) (by rw [triangle_succ (k+2)]; omega),
      ite_eq_left endpt, ite_eq_right e, zero_plus, ite_eq_right (by omega),
      show triangle (k+1) + r - (k+2) = triangle k + (r-1) by omega]

end Hanoi
end
