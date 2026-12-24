module

public import HanoiFivePeg
public import HanoiIntervalBound

@[expose] public section

/-! Supporting lines and attaining plans for the Frame–Stewart recurrence.
All equalities here concern split-plan costs. Applying a lower bound to
arbitrary transfers requires a separate smaller-tower induction hypothesis. -/
namespace Hanoi.FrameLevels
open IntervalBound

def tet : Nat → Nat
  | 0 => 0
  | j+1 => tet j + tri (j+1)

theorem twice_tri (j : Nat) : 2*tri j = j*(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tri_succ]
    simp only [Nat.succ_mul,Nat.mul_add,Nat.mul_one] at ih ⊢
    omega

theorem two_level_difference (u : Nat) : tet (u+2)=tet u+(u+2)^2 := by
  have adjacent (i : Nat) : tri i+tri (i+1)=(i+1)^2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [tri_succ (i+1)]
      have prev := tri_succ i
      simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at ih ⊢
      omega
  change tet u+tri (u+1)+tri (u+2)=_
  rw [Nat.add_assoc,adjacent]

theorem tet_formula (j : Nat) : tet j = j*(j+1)*(j+2)/6 := by
  suffices h : 6*tet j = j*(j+1)*(j+2) by omega
  induction j with
  | zero => decide
  | succ j ih =>
    rw [tet,Nat.mul_add]
    have t := twice_tri (j+1)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih t ⊢
    omega

def costFour : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFour j + (2^(j+1)-1)

def costFive : Nat → Nat
  | 0 => 0
  | j+1 => 2*costFive j + costFour (j+1)

private theorem three_base (n : Nat) : n ≤ 2^n-1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega

private theorem double_slope (j n : Nat) : 2^(j+1)*n = 2*(2^j*n) := by
  rw [Nat.pow_succ]; ac_rfl

theorem three_support (j n : Nat) : (2^j-1) + 2^j*n ≤ (2^n-1) + 2^j*j := by
  induction j generalizing n with
  | zero => simpa using three_base n
  | succ j ih =>
    cases n with
    | zero =>
      have h := Nat.mul_le_mul_left (2^(j+1)) (show 1 ≤ j+1 by omega)
      simpa using Nat.le_trans (Nat.sub_le (2^(j+1)) 1) (by simpa using h : 2^(j+1) ≤ 2^(j+1)*(j+1))
    | succ n =>
      have h := ih n
      rw [Nat.mul_succ (2^(j+1)) n,Nat.mul_succ (2^(j+1)) j,double_slope j n,double_slope j j]
      rw [Nat.pow_succ 2 j,Nat.pow_succ 2 n]
      have := Nat.two_pow_pos n; have := Nat.two_pow_pos j; omega

theorem combine_support {j u U k K f F d D : Nat}
    (small : F+2^j*u ≤ f+2^j*U) (large : D+2^(j+1)*k ≤ d+2^(j+1)*K) :
    (2*F+D) + 2^(j+1)*(u+k) ≤ (2*f+d) + 2^(j+1)*(U+K) := by
  simp only [Nat.mul_add,double_slope] at large ⊢
  omega

private theorem four_base {n f : Nat} (plan : FourSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := three_base (v+1); omega

private theorem four_plan_support (j : Nat) {n f : Nat} (plan : FourSplitPlan n f) :
    costFour j + 2^j*n ≤ f + 2^j*tri j := by
  induction j generalizing n f with
  | zero => simpa [tri,costFour] using four_base plan
  | succ j ih =>
    have size : tri (j+1) = tri j+(j+1) := by rw [tri_succ]; omega
    cases plan with
    | empty =>
      simpa only [size,costFour,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.sub_self] using
        combine_support (ih FourSplitPlan.empty) (three_support (j+1) 0)
    | split v small =>
      simpa only [size,costFour] using combine_support (ih small) (three_support (j+1) (v+1))

theorem four_support (j n : Nat) : costFour j + 2^j*n ≤ frameFour n + 2^j*tri j :=
  four_plan_support j (frameFour_spec n).1

private theorem four_attained (j e : Nat) (room : e ≤ j+1) :
    FourSplitPlan (tri j+e) (costFour j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · exact FourSplitPlan.split (u := 0) 0 .empty
  | succ j ih =>
    by_cases fit : e ≤ j+1
    · have plan := FourSplitPlan.split j (ih e fit)
      have sz : tri (j+1)+e = (tri j+e)+(j+1) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope]
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*e) = 2*(costFour j+2^j*e)+(2^(j+1)-1) by omega) ▸ plan
    · have eq : e=j+2 := by omega
      subst e
      have plan := FourSplitPlan.split (j+1) (ih (j+1) (Nat.le_refl _))
      have sz : tri (j+1)+(j+2) = (tri j+(j+1))+(j+2) := by rw [tri_succ]; omega
      rw [sz,costFour,double_slope,Nat.mul_succ (2^j) (j+1)]
      have pow : 2^(j+2) = 2^(j+1)*2 := Nat.pow_succ ..
      have p := Nat.pow_succ 2 j
      have := Nat.two_pow_pos j
      exact (show 2*costFour j + (2^(j+1)-1) + 2*(2^j*(j+1)+2^j) =
        2*(costFour j+2^j*(j+1))+(2^(j+2)-1) by omega) ▸ plan

theorem four_level (j e : Nat) (room : e ≤ j+1) :
    frameFour (tri j+e) = costFour j+2^j*e := by
  have lower := four_support j (tri j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFour_spec _).2 _ (four_attained j e room)) (by omega)

private theorem five_base {n f : Nat} (plan : FiveSplitPlan n f) : n ≤ f := by
  induction plan with
  | empty => exact Nat.le_refl _
  | split v _ ih => have := four_base (frameFour_spec (v+1)).1; omega

theorem five_support (j n : Nat) :
    costFive j + 2^j*n ≤ frameFive n + 2^j*tet j := by
  suffices all : ∀ {m f}, FiveSplitPlan m f → costFive j + 2^j*m ≤ f + 2^j*tet j from
    all (frameFive_spec n).1
  induction j with
  | zero => intro m f plan; simpa [tet,costFive] using five_base plan
  | succ j ih =>
    intro m f plan
    cases plan with
    | empty =>
      have zero : frameFour 0 = 0 := Nat.eq_zero_of_le_zero ((frameFour_spec 0).2 0 .empty)
      simpa only [tet,costFive,zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
        combine_support (ih FiveSplitPlan.empty) (four_support (j+1) 0)
    | split v small =>
      exact combine_support (ih small) (four_support (j+1) (v+1))

private theorem five_attained (j e : Nat) (room : e ≤ tri (j+1)) :
    FiveSplitPlan (tet j+e) (costFive j+2^j*e) := by
  induction j generalizing e with
  | zero =>
    change e ≤ 1 at room
    have h : e=0 ∨ e=1 := by omega
    rcases h with rfl | rfl
    · exact .empty
    · have plan := FiveSplitPlan.split (u := 0) 0 .empty
      have one : frameFour 1 = 1 := four_level 0 1 (by decide)
      simpa [tet,costFive,one] using plan
  | succ j ih =>
    let low := min e (tri (j+1))
    let high := e-low
    have sum : e = low+high := by dsimp [low,high]; omega
    have fits : high ≤ (j+1)+1 := by
      rw [tri_succ (j+1)] at room; dsimp [high,low]; omega
    let big := tri (j+1)+high
    have beq : big-1+1 = big := by dsimp [big]; rw [tri_succ]; omega
    have plan := FiveSplitPlan.split (big-1) (ih low (Nat.min_le_right ..))
    rw [beq] at plan
    have price : frameFour big = costFour (j+1)+2^(j+1)*high := four_level _ _ fits
    rw [price] at plan
    have sz : tet (j+1)+e = tet j+low+big := by simp only [tet,big]; omega
    rw [sz,costFive]
    have cost : 2*costFive j+costFour (j+1)+2^(j+1)*e =
        2*(costFive j+2^j*low)+(costFour (j+1)+2^(j+1)*high) := by
      rw [sum,Nat.mul_add,double_slope j low]; omega
    rw [cost]; exact plan

theorem five_level (j e : Nat) (room : e ≤ tri (j+1)) :
    frameFive (tet j+e) = costFive j+2^j*e := by
  have lower := five_support j (tet j+e)
  rw [Nat.mul_add] at lower
  exact Nat.le_antisymm ((frameFive_spec _).2 _ (five_attained j e room)) (by omega)

theorem costFour_succ (j : Nat) : costFour (j+1) = j*2^(j+1)+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [costFour,ih,Nat.succ_mul j (2^(j+2)),Nat.pow_succ 2 (j+1),←Nat.mul_assoc j]
    have := Nat.two_pow_pos (j+1)
    omega

theorem costFive_succ (j : Nat) : costFive (j+1)+1 = (1+tri j)*2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [costFive,costFour_succ,tri_succ,Nat.pow_succ 2 (j+1)]
    have decomp : 1+(tri j+j+1) = (1+tri j)+(j+1) := by omega
    rw [decomp,Nat.add_mul (1+tri j) (j+1),←Nat.mul_assoc (1+tri j),←ih]
    omega

theorem four_formula (j e : Nat) (room : e ≤ j) : frameFour (tri j+e) = four j e := by
  rw [four_level j e (by omega)]
  cases j with
  | zero => have := Nat.eq_zero_of_le_zero room; subst e; rfl
  | succ j => rw [costFour_succ]; simp [four,Nat.add_mul,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm]

theorem five_slope {j r e y : Nat} (level : r=tet j+e) (room : e ≤ tri (j+1)) (le : y ≤ r) :
    frameFive r ≤ frameFive (r-y) + 2^j*y := by
  have h := five_support j (r-y)
  have sum := congrArg (fun z => 2^j*z) (Nat.sub_add_cancel le)
  simp only [Nat.mul_add] at sum
  rw [level,Nat.mul_add] at sum
  rw [level,five_level j e room]
  rw [level] at h
  omega

theorem tet_mono {i j : Nat} (le : i ≤ j) : tet i ≤ tet j := by
  induction le with | refl => exact Nat.le_refl _ | step _ ih => rw [tet]; omega

theorem tri_mono {i j : Nat} (le : i ≤ j) : tri i ≤ tri j := by
  induction le with | refl => exact Nat.le_refl _ | step _ ih => rw [tri_succ]; omega

private theorem tri_square (j : Nat) : tri j ≤ j^2 := by
  have := Nat.mul_le_mul_left j (show j ≤ j+1 by omega)
  cases j with
  | zero => decide
  | succ j => simp [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega

theorem tet_cube (j : Nat) : tet j ≤ j^3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have bound := tri_square (j+1)
    rw [tet]
    calc
      _ ≤ j^3+(j+1)^2 := Nat.add_le_add ih bound
      _ ≤ (j+1)^3 := by simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add]; omega

private theorem tri_next_square {j : Nat} (hj : 4 ≤ j) : tri (j+1) ≤ j^2 := by
  have h := Nat.mul_le_mul_right j hj
  simp [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega

theorem contact_upper {j : Nat} (positive : 0 < j) : costFive j+1 ≤ j^2*2^j := by
  obtain ⟨w,rfl⟩ : ∃ w, j=w+1 := ⟨j-1,by omega⟩
  rw [costFive_succ]
  apply Nat.mul_le_mul_right
  have h := tri_square w
  simp [Nat.pow_two,Nat.mul_add,Nat.add_mul] at h ⊢; omega

theorem level_sizes {L e : Nat} (large : 4096 ≤ L) (room : e ≤ tri (L+1)) :
    32768 * 2^(L-1) ≤ frameFive (tet L+e) ∧
    frameFive (tet L+e) ≤ 2*(2^L)*L^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, L=j+1 := ⟨L-1,by omega⟩
  have val := costFive_succ j
  have triLow := tri_mono (show 256 ≤ j by omega)
  change 32896 ≤ tri j at triLow
  have low := Nat.mul_le_mul_right (2^(j+1)) (show 32769 ≤ 1+tri j by omega)
  have high := tri_next_square (j := j+1) (by omega)
  have prev : 1+tri j ≤ (j+1)^2 := by
    have h := tri_square j
    simp [Nat.pow_two,Nat.mul_add,Nat.add_mul] at h ⊢; omega
  have coeff : (1+tri j)+e ≤ 2*(j+1)^2 := by omega
  have bound := Nat.mul_le_mul_right (2^(j+1)) coeff
  rw [Nat.add_mul,Nat.mul_comm e (2^(j+1))] at bound
  rw [five_level _ _ room]
  refine ⟨?_,?_⟩
  · simp only [Nat.add_sub_cancel]
    have p := Nat.pow_succ 2 j; have := Nat.two_pow_pos j; omega
  · rw [Nat.mul_right_comm 2 (2^(j+1))]
    omega

theorem pile_values : frameFive 2001 = 924844031 ∧ frameFive 7501 = 15857019256831 :=
  ⟨five_level 21 230 (by decide),five_level 34 361 (by decide)⟩

end Hanoi.FrameLevels
