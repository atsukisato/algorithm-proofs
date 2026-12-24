module
public import Hanoi.Unglue
public import Hanoi.FiveIndex
public import Hanoi.SplitConverse

/-! Splits and their disjointness at the central move. -/
@[expose] public section
namespace Hanoi.Merge
open FourTable

variable {n b : Nat} {s d y z : Fin 4}

def Choice (n b : Nat) : Prop :=
  b = (cell n).1 ∨ (n ≠ triangle (cell n).1 ∧ b = (cell n).1+1)

private theorem stage_four (hn : 10 ≤ n) :
    ∃ k r, (cell n).1 = k+1 ∧ n = start 4 (k+1) + r ∧ r ≤ k+1 ∧ 3 ≤ k := by
  obtain ⟨eq,hr⟩ := cell_spec n
  have h : 4 ≤ (cell n).1 := by
    apply Nat.le_of_not_lt
    intro h
    have := triangle_mono (show (cell n).1+1 ≤ 4 by omega)
    rw [triangle_succ,show triangle 4 = 10 by decide] at this
    rw [start_four] at eq
    omega
  exact ⟨(cell n).1-1,(cell n).2,by omega,by rwa [Nat.sub_add_cancel (by omega)],by omega,by omega⟩

theorem choice_data (hn : 10 ≤ n) (hb : Choice n b) :
    2 ≤ b ∧ 0 < n-b ∧ Split n b := by
  obtain ⟨k,r,hk,eq,hr,lo⟩ := stage_four hn
  have low := (five_index hn b hb).1
  unfold Choice at hb
  rw [hk,← start_four] at hb
  have bounds : 2 ≤ b ∧ b ≤ n ∧ b-(k+1) ≤ 1 ∧ b-(k+1) ≤ r := by omega
  let j := b-(k+1)
  have lj : j ≤ width 3 (k+1) := by rw [three_width]; exact bounds.2.2.1
  have li : r-j ≤ width 4 k := by rw [width_four]; omega
  have F := length_split frameStewart_lengthFormula (by decide : 3 ≤ 3)
    (k:=k) (i:=r-j) (j:=j) li lj
  change frameStewart 4 (start 4 (k+1)+(r-j+j)) = frameStewart 4 (start 4 k+(r-j)) +
    frameStewart 3 (start 3 (k+1)+j) + frameStewart 4 (start 4 k+(r-j)) at F
  have base : start 4 (k+1) = start 4 k + (k+1) := by
    rw [start_succ (by decide : 3 ≤ 4),width_four]
  have small : start 4 k+(r-j) = n-b := by unfold j; omega
  rw [Nat.sub_add_cancel bounds.2.2.2,← eq,small,three_start,
      show k+1+j = b by unfold j; omega] at F
  exact ⟨bounds.1,by omega,by unfold Split; omega⟩

theorem choice_of_split (hn : 10 ≤ n) (hb : b ≤ n) (opt : Split n b) : Choice n b := by
  obtain ⟨k,r,hk,eq,hr,_⟩ := stage_four hn
  have e : n-b+b = start (3+1) (k+1)+r := (Nat.sub_add_cancel hb).trans eq
  have w : r ≤ width (3+1) (k+1) := by rw [width_four]; omega
  have cut := frameStewart_split_converse (by decide : 3 ≤ 3) w e
    (by rw [Nat.sub_add_cancel hb]; exact opt)
  obtain ⟨i,j,_,hj,sum,_,large⟩ := cut
  rw [three_start] at large
  rw [three_width] at hj
  unfold Choice
  rw [hk,← start_four]
  omega

def Group (n b : Nat) (s d y : Fin 4) (ms : List (Move n 4)) : Prop :=
  OptimalTransfer s d ms ∧ ∃ cut : Fin n, 0 < cut.val ∧ n-cut.val = b ∧ Mid cut s y ms

theorem group_unique {e : Nat} {ms : List (Move n 4)} (a : Group n b s d y ms)
    (a' : Group n e s d z ms) : b = e ∧ y = z := by
  obtain ⟨_,i,hi,ri,mi⟩ := a
  obtain ⟨_,j,hj,rj,mj⟩ := a'
  let t : Fin n := ⟨0,by omega⟩
  have same := ((mi t).mpr hi).symm.trans ((mj t).mpr hj)
  subst z
  have le := (mi j).symm.trans (mj j)
  have ge := (mi i).symm.trans (mj i)
  exact ⟨by omega,rfl⟩

end Hanoi.Merge
end
