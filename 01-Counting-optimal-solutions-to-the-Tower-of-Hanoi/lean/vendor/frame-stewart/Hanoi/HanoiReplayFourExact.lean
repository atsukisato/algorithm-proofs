module

public import HanoiReplayFour
public import HanoiReplayFive

@[expose] public section

/-! The four-peg tower theorem from unconstrained essential replays.
No hypothesis about distances between non-tower boards is needed. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound Propagation

theorem four_deficit_exact (t : Nat) :
    4*fourDeficit t + costFour (t+3) + 7 = 2^(t+3)*tri (t+3) := by
  have line := four_price_constant t
  rw [tri_succ (t+3)] at line
  rw [costFour_succ, Nat.mul_comm (t+2) (2^(t+3))]
  have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
    rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
    ac_rfl
  rw [mul,mul]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at line ⊢
  omega

theorem four_lower (l e : Nat) :
    EssentialLowerBound (start 1 (l+2)+e) 4 ((cost 1 (l+2) e+10)/4) := by
  rw [startFour,cost,baseFour]
  cases l with
  | zero =>
    change EssentialLowerBound (3+e) 4 ((5+4*e+10)/4)
    rw [show (5+4*e+10)/4 = 3+e by omega]
    exact Grosu.disk_count _ _
  | succ t =>
    intro c xs leg all
    have line := fourLine t c xs leg all
    have eq := four_deficit_exact t
    have mul (n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
      rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
      ac_rfl
    change (costFour (t+3) + 2^(t+3)*e + 10)/4 ≤ xs.length
    change 2^(t+1)*(tri (t+3)+e) ≤ xs.length + fourDeficit t at line
    rw [Nat.mul_add] at line
    rw [mul] at eq ⊢
    omega

theorem widthFour (l : Nat) : width 1 l = l+1 := by
  have h := next_start 1 l
  rw [startFour,startFour,tri_succ,Nat.add_assoc] at h
  exact (Nat.add_left_cancel h).symm

theorem costFour_eq (l e : Nat) (room : e ≤ width 1 l) :
    cost 1 l e = frameFour (start 1 l+e) := by
  rw [widthFour] at room
  rw [cost,baseFour,startFour,four_level l e room]

theorem fourCell (n : Nat) : ∃ l e, n = tri l + e ∧ e < l+1 := by
  induction n with
  | zero => exact ⟨0,0,rfl,by decide⟩
  | succ n ih =>
    obtain ⟨l,e,eq,room⟩ := ih
    by_cases full : e = l
    · refine ⟨l+1,0,?_,by omega⟩
      rw [tri_succ]; omega
    · exact ⟨l,e+1,by omega,by omega⟩

theorem four_grosu (n : Nat) (hn : 3 ≤ n) :
    EssentialLowerBound n 4 ((frameFour n+7)/4) ∧
    ChangingPath n 4 ((frameFour n+7)/4) ∧ (frameFour n+7)%4 = 0 := by
  obtain ⟨l,e,eq,room⟩ := fourCell n
  have hi : 2 ≤ l := by
    by_cases le : l ≤ 1
    · have a := tri_mono le
      change tri l ≤ 1 at a
      omega
    · omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 2 t] at eq room
  rw [← startFour] at eq
  subst n
  rw [← widthFour] at room
  have room := Nat.le_of_lt room
  rw [← costFour_eq _ _ room]
  have lower := four_lower t e
  obtain ⟨f,upper,bound⟩ := essential_frame_upper 1 t e room
  have pay := upper.lower_le (⟨0,by decide⟩ : Fin 4) lower
  have eq : (cost 1 (t+2) e + 7)/4 = f := by omega
  have ceil : (cost 1 (t+2) e + 7)/4 = (cost 1 (t+2) e + 10)/4 := by omega
  exact ⟨ceil.symm ▸ lower,eq.symm ▸ upper,by omega⟩

theorem four_distance (n : Nat) : distance 1 n = frameFour n := by
  obtain ⟨l,e,h,room⟩ := fourCell n
  cases l with
  | zero =>
    change n = 0+e at h
    obtain ⟨j,s,eq,fit,dist⟩ := optimal_through_pairs 1 n
      (by change n ≤ 6; omega)
    exact dist.trans ((costFour_eq _ _ fit).trans (congrArg frameFour eq.symm))
  | succ t =>
    rw [← startFour] at h
    subst n
    rw [← widthFour] at room
    have room := Nat.le_of_lt room
    rw [← costFour_eq _ _ room]
    exact tower_of_sharp_essential 1 t e _ room (four_lower t e) (by omega)

theorem four_tower (n : Nat) : TowerLowerBound n 4 (frameFour n) := by
  rw [← four_distance]; exact tower_lower 1 n

theorem four_frame_stewart (n : Nat) :
    TowerLowerBound n 4 (frameFour n) ∧
    ∀ a b : Fin 4, Reach (n := n) (fun _ => a) (fun _ => b) (frameFour n) :=
  ⟨four_tower n,(frameFour_costs n).transfer⟩

end Hanoi.Replay
