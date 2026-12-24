module
public import Hanoi.SeedWalk

/-! Finite kernel computations. Each test includes the unmarked count,
the one-sided count, the two-sided counts in all six orders, and
equality of the counts at lengths c and c+1 for each endpoint. -/

@[expose] public section
namespace Hanoi.SeedProof

def checkOrder (n t c a b : Nat) : Bool :=
  let run := fun w => walk n t 0 (bitword n 0 1 w)
  let v := seed n
  let both := fun i j k =>
    (run ((cyc 0 i j k c).reverse ++ cyc 1 a b 0 c) == v.entry 1 a i) &&
    (run (cyc 0 i j k (c+1)).reverse == run (cyc 0 i j k c).reverse)
  (run [] == v.p) && (run (cyc 1 a b 0 c) == v.t) &&
    (run (cyc 1 a b 0 (c+1)) == v.t) &&
    both 1 2 3 && both 1 3 2 && both 2 1 3 && both 2 3 1 && both 3 1 2 && both 3 2 1

def check (n t c : Nat) : Bool := checkOrder n t c 2 3 && checkOrder n t c 3 2

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

private theorem check6 : check 6 17 3 = true := by decide +kernel
private theorem check7 : check 7 25 4 = true := by decide +kernel
private theorem check8 : check 8 33 4 = true := by decide +kernel
private theorem check9 : check 9 41 4 = true := by decide +kernel

private theorem base3 : Propagation.base 1 3 = 17 := by
  rw [Propagation.base.eq_3 0 2,Propagation.base.eq_3 0 1,Propagation.base.eq_3 0 0,
    Propagation.base.eq_2,Propagation.base.eq_1,Propagation.base.eq_1,Propagation.base.eq_1]

theorem finite_checks (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 9) :
    check n (FourTable.steps n) (markCap n) = true := by
  have : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · rw [show FourTable.steps 6 = 17 by
      simp [FourTable.steps,FourTable.cell,Propagation.cost,base3], show markCap 6 = 3 by decide]
    exact check6
  · rw [show FourTable.steps 7 = 25 by
      simp [FourTable.steps,FourTable.cell,Propagation.cost,base3], show markCap 7 = 4 by decide]
    exact check7
  · rw [show FourTable.steps 8 = 33 by
      simp [FourTable.steps,FourTable.cell,Propagation.cost,base3], show markCap 8 = 4 by decide]
    exact check8
  · rw [show FourTable.steps 9 = 41 by
      simp [FourTable.steps,FourTable.cell,Propagation.cost,base3], show markCap 9 = 4 by decide]
    exact check9

end Hanoi.SeedProof
end
