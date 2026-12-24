module

public import HanoiReplaySupport
public import HanoiFrameLevels
public import HanoiPropagation

@[expose] public section

/-! Five-peg consequences of the two-arm inequality. All implications here
are conditional on QFive, including the exact tower-transfer theorem. -/
namespace Hanoi.Replay
open Essential IntervalBound FrameLevels Propagation

/-- The replay price Q at each level l = t+4. No restriction on the
numbers of replay disks is necessary for this formulation. -/
def QFive : Prop :=
  ∀ t : Nat, PairPrice 5 (2^(t+1)) (2^(t+2)*(tri (t+3)+1) + 1)

def deficit : Nat → Nat
  | 0 => 10
  | t+1 => 2*deficit t + (2^(t+2)*(tri (t+3)+1) + 1) + 1

theorem QFive.support (q : QFive) (t : Nat) : Support 5 (2^(t+1)) (deficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 4 c xs leg all
    change 2*n - 10 ≤ xs.length at h
    change 2*n ≤ xs.length + 10
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,deficit]
    exact ih.double (by decide) (q t)

private theorem twice (l n : Nat) : 2^(l+1)*n = 2*(2^l*n) := by
  rw [Nat.pow_succ]; ac_rfl

/-- The duplicated central letter exactly accounts for the last unit in
the recurrence of the supporting-line deficit. -/
theorem deficit_exact (t : Nat) :
    4*deficit t + costFive (t+3) + 9 = 2^(t+3)*tet (t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 4*deficit (t+1) + costFive (t+3+1) + 9 = 2^(t+3+1)*tet (t+3+1)
    rw [deficit,costFive,costFour_succ,tet,tri_succ (t+3),
      Nat.mul_comm (t+3) (2^(t+3+1))]
    simp only [Nat.mul_add,twice,Nat.mul_one] at ih ⊢
    have pow : 2^(t+3) = 2^(t+2)*2 := Nat.pow_succ 2 (t+2)
    omega

theorem QFive.essential_cell (q : QFive) (t e : Nat) :
    EssentialLowerBound (tet (t+3)+e) 5 ((costFive (t+3) + 2^(t+3)*e + 12)/4) := by
  intro c xs leg all
  have h := q.support t c xs leg all
  have eq := deficit_exact t
  rw [Nat.mul_add] at h
  rw [twice,twice] at eq
  rw [twice,twice]
  omega

theorem startFour (l : Nat) : start 1 l = tri l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,start,ih,tri_succ,Nat.add_assoc]

theorem startFive (l : Nat) : start 2 l = tet l := by
  induction l with
  | zero => rw [start]; rfl
  | succ l ih => rw [start,ih,startFour,tet]

theorem widthFive (l : Nat) : width 2 l = tri (l+1) := by
  have h := next_start 2 l
  rw [startFive,startFive,tet] at h
  exact (Nat.add_left_cancel h).symm

theorem baseFour (l : Nat) : base 1 l = costFour l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,base,ih,costFour]

theorem baseFive (l : Nat) : base 2 l = costFive l := by
  induction l with
  | zero => rw [base]; rfl
  | succ l ih => rw [base,ih,baseFour,costFive]

theorem costFive_eq (l e : Nat) (room : e ≤ width 2 l) :
    cost 2 l e = frameFive (start 2 l+e) := by
  rw [widthFive] at room
  rw [cost,baseFive,startFive,five_level l e room]

private theorem cell (n : Nat) : ∃ l e, n = tet l+e ∧ e < tri (l+1) := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e+1 = tri (l+1)
    · refine ⟨l+1,0,?_,?_⟩
      · rw [tet]; omega
      · rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩

theorem QFive.lower (q : QFive) (l e : Nat) :
    EssentialLowerBound (start 2 (l+2)+e) 5 ((cost 2 (l+2) e + 12)/4) := by
  rw [startFive,cost,baseFive]
  cases l with
  | zero =>
    change EssentialLowerBound (4+e) 5 ((7+4*e+12)/4)
    rw [show (7+4*e+12)/4 = 4+e by omega]
    exact Grosu.disk_count _ _
  | succ t => exact q.essential_cell t e

/-- Exact essential cost from four disks on. The matching upper bound
even changes the peg of every disk and permits any initial hole. -/
theorem QFive.grosu (q : QFive) (n : Nat) (hn : 4 ≤ n) :
    EssentialLowerBound n 5 ((frameFive n + 9)/4) ∧
    ChangingPath n 5 ((frameFive n + 9)/4) ∧ (frameFive n + 9)%4 = 0 := by
  obtain ⟨l,e,eq,room⟩ := cell n
  have hi : 2 ≤ l := by
    by_cases le : l ≤ 1
    · have a := tet_mono le
      have b := tri_mono (show l+1 ≤ 2 by omega)
      change tet l ≤ 1 at a
      change tri (l+1) ≤ 3 at b
      omega
    · omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 t] at eq room
  rw [← startFive] at eq
  subst n
  rw [← widthFive] at room
  have room := Nat.le_of_lt room
  rw [← costFive_eq _ _ room]
  have lower := q.lower t e
  obtain ⟨f,upper,bound⟩ := essential_frame_upper 2 t e room
  have pay := upper.lower_le (⟨0,by decide⟩ : Fin 5) lower
  have eq : (cost 2 (t+2) e + 9)/4 = f := by omega
  have ceil : (cost 2 (t+2) e + 9)/4 = (cost 2 (t+2) e + 12)/4 := by omega
  exact ⟨ceil.symm ▸ lower,eq.symm ▸ upper,by omega⟩

/-- For every number of disks, the minimum legal tower-transfer length
on five pegs equals the Frame–Stewart split-plan cost, assuming QFive. -/
theorem QFive.distance_eq (q : QFive) (n : Nat) :
    distance 2 n = frameFive n := by
  by_cases small : n ≤ tri 4
  · obtain ⟨l,e,h,room,dist⟩ := optimal_through_pairs 2 n small
    exact dist.trans ((costFive_eq _ _ room).trans (congrArg frameFive h.symm))
  obtain ⟨l,e,h,room⟩ := cell n
  cases l with
  | zero =>
    change n = 0+e at h
    change e < 1 at room
    change ¬n ≤ 10 at small
    omega
  | succ t =>
    rw [← startFive] at h
    subst n
    rw [← widthFive] at room
    have room := Nat.le_of_lt room
    rw [← costFive_eq _ _ room]
    exact tower_of_sharp_essential 2 t e _ room (q.lower t e) (by omega)

theorem QFive.frame_stewart (q : QFive) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  ⟨by rw [← q.distance_eq]; exact tower_lower 2 n, frameFive_transfer n⟩

end Hanoi.Replay
