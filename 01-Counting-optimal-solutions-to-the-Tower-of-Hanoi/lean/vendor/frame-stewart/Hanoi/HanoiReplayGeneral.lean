module

public import HanoiReplayFiveExact

@[expose] public section

/-! Slope induction for any number of pegs. We use i = p - 3 and
t = L - 4. The price at t upgrades the slope 2^(t+1) to 2^(t+2).
Neither the number of replay disks nor the preassigned prefix length
is bounded by the number of original disks. -/
namespace Hanoi.Replay

open Essential Propagation IntervalBound

/-- The replay may be required to lie entirely after a prefix
avoiding a peg. All prefix letters still count towards the price. -/
theorem Support.suffix {p n μ K D : Nat} {U V : Word p} {P : Fin p}
    (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (play : Plays n (U ++ V)) (off : Avoids P U) :
    Score μ V (2*μ*n) (K+D+1+U.length) := by
  obtain ⟨f,sz⟩ := fork_after hp play off
  have suffix : word f.v f.ys <:+ V :=
    suffix_trim f.suf (by rwa [length_word])
  obtain ⟨j,Y,ok,inc,price⟩ := f.rightPrice s q
  rw [List.length_append] at price
  exact ⟨j,Y,ok,inc.trans suffix.sublist,by omega⟩

namespace General

/-- Deficit of the essential supporting line of slope 2^(t+1). -/
def K : Nat → Nat → Nat
  | 0, t => threeDeficit t
  | i+1, 0 => tri (i+3)
  | i+1, t+1 => 2*K (i+1) t + (K i (t+1) + (i+2)) + 1

def charge : Nat → Nat → Nat
  | 0, t => 2*2^(t+1)
  | i+1, t => K i (t+1) + (i+2)

def Price (i t : Nat) := PairPrice (i+3) (2^(t+1)) (charge i t)

def AllPrices (i : Nat) := ∀ t, Price i t

theorem step (i t : Nat) :
    K i (t+1) = 2*K i t + charge i t + 1 := by
  cases i <;> simp only [K,charge,threeDeficit]

theorem seed (i : Nat) : K i 0 = tri (i+2) := by
  cases i with
  | zero => rw [K]; decide
  | succ i => rw [K]

theorem scale (t n : Nat) : 2^(t+3)*n = 4*(2^(t+1)*n) := by
  rw [show t+3=t+1+2 by omega,Nat.pow_add,show 2^2=4 by decide]
  ac_rfl

theorem exact_constant (i t : Nat) :
    4*K i t + base i (t+3) + 2*i+5 = 2^(t+3)*start i (t+3) := by
  induction i generalizing t with
  | zero =>
    rw [K,base,start,scale,show t+3=t+2+1 by omega,Nat.mul_add,Nat.mul_one]
    have h := three_exact t
    have pow : 2^(t+2+1) = 4*2^(t+1) := by simpa using scale t 1
    rw [pow]
    have := Nat.two_pow_pos (t+1)
    omega
  | succ i lower =>
    induction t with
    | zero =>
      have ⟨_,_,_,_,s,b⟩ := early_levels (i+1)
      rw [seed]
      simp only [Nat.zero_add,show (2:Nat)^3=8 by decide]
      omega
    | succ t ih =>
      have h := lower (t+1)
      rw [show t+1+3=t+3+1 by omega] at h ⊢
      rw [step,charge,base,start,Nat.mul_add (2^(t+3+1))]
      have twice : 2^(t+3+1)*start (i+1) (t+3) = 2*(2^(t+3)*start (i+1) (t+3)) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [twice]
      omega

theorem line (i t : Nat) (prices : ∀ j, j < t → Price i j) :
    Support (i+3) (2^(t+1)) (K i t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    rw [seed]
    have count := Grosu.twice_minus_pairs n (i+2) c xs leg all
    change 2*n ≤ xs.length + tri (i+2)
    omega
  | succ t ih =>
    have old : Support (i+3) (2^(t+1)) (K i t) := @ih (fun j hj => prices j (by omega))
    rw [step,Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2]
    intro n c xs leg all
    exact old.double (by omega) (prices t (by omega)) c xs leg all

theorem cell (i t e : Nat) (prices : ∀ j, j < t → Price i j)
    (c : Board (start i (t+3)+e) (i+3)) (xs : List (Move (start i (t+3)+e) (i+3)))
    (leg : LegalPath c xs) (all : ∀ j, Visits xs j) :
    cost i (t+3) e + 2*i+5 ≤ 4*xs.length := by
  have h := line i t prices c xs leg all
  have exactK := exact_constant i t
  rw [Nat.mul_add] at h
  rw [scale] at exactK
  rw [cost,scale]
  omega

theorem essential (i t e : Nat) (room : e ≤ width i (t+3))
    (prices : ∀ j, j < t → Price i j) :
    ∃ f, ChangingPath (start i (t+3)+e) (i+3) f ∧
      4*f = cost i (t+3) e + 2*i+5 ∧
      EssentialLowerBound (start i (t+3)+e) (i+3) f := by
  obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) e room
  have lower : EssentialLowerBound (start i (t+3)+e) (i+3)
      ((cost i (t+3) e + 2*i+8)/4) := by
    intro c xs leg all
    have := cell i t e prices c xs leg all
    omega
  have := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lower
  change 4*f+1 ≤ cost i (t+3) e + 2*(i+3) at up
  have eq : f = (cost i (t+3) e + 2*i+8)/4 := by omega
  exact ⟨f,path,by omega,eq.symm ▸ lower⟩

/-- A finite initial segment of the prices proves the corresponding
tower cell. In particular a failure at this cell needs a strictly
earlier missing price. -/
theorem tower_cell (i t e : Nat) (room : e ≤ width i (t+2))
    (prices : ∀ j, j < t → Price i j) :
    distance i (start i (t+2)+e) = cost i (t+2) e := by
  apply tower_of_sharp_essential i (t+1) e ((cost i (t+3) e+2*i+8)/4) room
  · intro c xs leg all
    have := cell i t e prices c xs leg all
    omega
  · rw [show t+1+2=t+3 by omega]; omega

theorem cell_exists (i n : Nat) (hn : start i 2 ≤ n) :
    ∃ t e, n = start i (t+2)+e ∧ e < width i (t+2) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact ⟨0,0,rfl,width_pos _ _⟩
  | succ k ih =>
    obtain ⟨t,e,eq,room⟩ := ih (by omega)
    rw [← Nat.add_assoc,eq]
    by_cases full : e+1 = width i (t+2)
    · refine ⟨t+1,0,?_,width_pos ..⟩
      rw [show t+1+2=t+2+1 by omega,next_start i (t+2)]
      omega
    · exact ⟨t,e+1,rfl,by omega⟩

/-- Every legal transfer has at least the cost of the cheapest
Frame–Stewart split plan. The proof is conditional only on the
two-arm prices at this same peg count. -/
theorem frame_stewart (i n : Nat) (h : AllPrices i) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
    TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,(fun f plan => (distance_spec i n).2 f plan.transfer),tower_lower i n⟩
  by_cases low : n ≤ tri (i+2)
  · obtain ⟨l,e,rfl,room,paid⟩ := optimal_through_pairs i n low
    rw [paid]
    exact cell_plan i l e room
  · have ⟨_,_,_,_,size,_⟩ := early_levels i
    have next : start i 3 = start i 2 + width i 2 := next_start i 2
    obtain ⟨t,e,rfl,room⟩ := cell_exists i n (by omega)
    rw [tower_cell i t e (Nat.le_of_lt room) (fun j _ => h j)]
    exact cell_plan _ _ _ (Nat.le_of_lt room)

/-- Agreement with the proved three-, four- and five-peg prices. -/
theorem three : AllPrices 0 := by
  intro t
  unfold Price
  rw [charge]
  intro m
  exact pairThree _

theorem four : AllPrices 1 := by
  intro t
  have h := three_exact (t+1)
  rw [show t+1+2 = t+3 by omega, Nat.pow_succ 2 (t+1),Nat.mul_comm _ 2] at h
  have eq : charge 1 t = 2*2^(t+1)*(t+3)+1 := by
    rw [charge,K]; omega
  unfold Price
  rw [eq]
  intro m
  exact pairFour t

theorem five : AllPrices 2 := by
  intro t
  have h := exact_constant 1 (t+1)
  rw [baseFour,startFour] at h
  have fourK := four_deficit_exact (t+1)
  have eqK : K 1 (t+1) = fourDeficit (t+1) := by omega
  have eq : charge 2 t = 2^(t+2)*(tri (t+3)+1)+1 := by
    have line := four_price_constant (t+1)
    rw [show t+1+3=t+3+1 by omega,show t+1+4=t+3+2 by omega,
      tri_succ (t+3+1),tri_succ (t+3),Nat.mul_assoc 2] at line
    rw [charge,eqK]
    rw [show t+1+1=t+2 by omega] at line
    simp only [Nat.mul_add,Nat.mul_one] at line ⊢
    omega
  unfold Price
  rw [eq]
  intro m
  exact qFive t

theorem five_K (t : Nat) : K 2 t = deficit t := by
  have h := exact_constant 2 t
  rw [baseFive,startFive] at h
  have f := deficit_exact t
  omega

/-- The constant in the single-arm estimate. -/
def A (i t : Nat) := K i t + charge i t + 1

theorem adjacent (i l : Nat) :
    base i (l+1) = cost i l (width i l) := by
  have a := (optimal_split_cost i l (width i l) (Nat.le_refl _)).2
  have b := (optimal_split_cost i (l+1) 0 (Nat.zero_le _)).2
  rw [← next_start] at a
  rw [Nat.add_zero] at b
  have h := cell_plan i (l+1) 0 (Nat.zero_le _)
  have g := cell_plan i l (width i l) (Nat.le_refl _)
  rw [Nat.add_zero] at h
  rw [← next_start] at g
  have left := b _ g
  have right := a _ h
  simpa only [cost,Nat.mul_zero,Nat.add_zero] using Nat.le_antisymm left right

theorem free_constant (i t : Nat) : A i t = 2^(t+1)*start i (t+4) := by
  have h := exact_constant i t
  have k := exact_constant i (t+1)
  rw [step,show t+1+3=t+3+1 by omega,adjacent,cost,Nat.pow_succ 2 (t+3)] at k
  have prev : 2^(t+3) * start i (t+3+1) =
      2^(t+3)*start i (t+3) + 2^(t+3)*width i (t+3) := by
    rw [next_start i (t+3),Nat.mul_add]
  rw [Nat.mul_comm (2^(t+3)) 2,Nat.mul_assoc 2] at k
  have coeff : 2^(t+3)*start i (t+3+1) = 4*(2^(t+1)*start i (t+4)) := scale t _
  unfold A
  omega

/-- Two free arms lose precisely the deficit on the common pegs. -/
theorem overlap_constant (i t : Nat) :
    2*A (i+1) t = charge (i+2) t + K i (t+1) := by
  unfold A
  rw [charge,charge,step (i+1),charge]
  omega

end General
end Hanoi.Replay
