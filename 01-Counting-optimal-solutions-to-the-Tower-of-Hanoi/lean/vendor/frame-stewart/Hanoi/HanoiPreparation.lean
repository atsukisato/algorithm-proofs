module

public import HanoiFrameLevels

@[expose] public section

/-! Preparation from an arbitrary five-peg board supported on three pegs,
with the explicit level overhead of (2a). -/
namespace Hanoi.FrameLevels
open IntervalBound

private theorem gather_split (v e : Nat) (room : e ≤ tri (v+2)) :
    ∃ u k, u ≤ tri (v+1) ∧ k ≤ tri (v+2) ∧ tet (v+1)+e=tet v+u+k ∧
      frameFive (tet (v+1)+e)=2*frameFive (tet v+u)+frameFour k := by
  let u := min e (tri (v+1))
  let h := e-u
  have sum : e=u+h := by dsimp [u,h]; omega
  have small : u ≤ tri (v+1) := Nat.min_le_right ..
  have large : h ≤ v+2 := by rw [tri_succ (v+1)] at room; dsimp [h,u]; omega
  refine ⟨u,tri (v+1)+h,small,?_,?_,?_⟩
  · rw [tri_succ (v+1)]; omega
  · rw [tet]; omega
  · rw [five_level (v+1) e room,five_level v u small,four_level (v+1) h large,costFive,
      sum,Nat.mul_add,Nat.mul_add]
    have dbl : 2^(v+1)*u=2*(2^v*u) := by rw [Nat.pow_succ]; ac_rfl
    omega

private theorem overhead_step (v : Nat) :
    8*(v+1)*2^v + 2*((v+1)*2^(v+2)+1) ≤ 8*(v+2)*2^(v+1) := by
  have twice : 2*((v+1)*2^(v+2)) = 8*(v+1)*2^v := by
    rw [Nat.pow_succ 2 (v+1),Nat.pow_succ 2 v]
    change _ = (2*2*2)*(v+1)*2^v
    ac_rfl
  have next : 8*(v+2)*2^(v+1) = 2*(8*(v+1)*2^v)+8*2^(v+1) := by
    rw [show v+2=(v+1)+1 by omega,Nat.mul_add 8,Nat.mul_one,Nat.add_mul,Nat.pow_succ 2 v]
    congr 1; ac_rfl
  rw [next,Nat.mul_add 2 _ 1,twice]
  have := Nat.two_pow_pos (v+1)
  omega

/-- The upper bound F₅(q)+8(w+1)2^w is achieved by a legal path to
any target peg. Both representations of a level endpoint are allowed. -/
theorem prepare_three_pegs (w e : Nat) (room : e ≤ tri (w+1))
    (c : Board (tet w+e) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (frameFive (tet w+e)+8*(w+1)*2^w) := by
  induction w generalizing e target with
  | zero =>
    change e ≤ 1 at room
    have general := frameFive_prepare (tet 0+e) (tet 0+e) c target (fun i hi => by have := i.isLt; omega)
    apply general.weaken
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl <;> simp [tet]
  | succ v ih =>
    obtain ⟨u,k,low,high,size,price⟩ := gather_split v e room
    have small := fun (b : Board (tet v+u) 5) (h : TwoEmpty b) (t : Fin 5) => ih u low b h t
    have gather := split_gather_five _ k _ _ small (frameFive_transfer (tet v+u))
    have cap := frameFour_mono high
    have top : frameFour (tri (v+2)) = (v+1)*2^(v+2)+1 := by
      simpa using (four_level (v+2) 0 (Nat.zero_le _)).trans (by simp [costFour_succ])
    rw [top] at cap
    have bound := overhead_step v
    revert c
    rw [price,size]
    intro c empty
    apply (gather c empty target).weaken
    change _ ≤ 2*frameFive (tet v+u)+frameFour k+8*(v+2)*2^(v+1)
    omega

end Hanoi.FrameLevels
