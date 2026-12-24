module

public import HanoiReplayGather

@[expose] public section

/-! The remaining single-arm estimate for five pegs. -/
namespace Hanoi.Replay
open Essential

variable {n t a y H : Nat} {c : Board n 5} {xs ys : List (Move n 5)}
  {P Q : Fin 5} {f g : Fin n} {U V : Word 5}

/-- Right-hand price with H letters of preparation to be repaid.
This form uses naturals even at y = 0. -/
def Repay (t y H : Nat) (V : Word 5) : Prop :=
  Score (2^(t+1)) V (2*2^(t+1)*y + H + 1) (towerCharge t + 2*2^(t+1))

theorem Strong.repay (full : Strong t y V) (short : H < 2^(t+2)) : Repay t y H V := by
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm] at short
  exact Score.weaken full (by omega)

theorem balance (left : Score (2^(t+1)) U (2*2^(t+1)*(a+1)) (freeCharge t + (H+1)))
    (right : Repay t y H V) (size : a+y=n) : Paid t n U V := by
  apply pair_of_scores left right
  rw [← size,Nat.mul_add _ a y,Nat.mul_add _ a 1,Nat.mul_one]
  have := charge_sum t
  omega

/-- The gathering cost may be minimized independently of the replay.
All disks outside the shared set remain present in this definition. -/
def GatheringCost (c : Board n 5) (xs ys : List (Move n 5)) (P Q I : Fin 5) (H : Nat) : Prop :=
  (∃ us, Gather (Shared xs ys) c P Q I us ∧ us.length = H) ∧
    ∀ vs, Gather (Shared xs ys) c P Q I vs → H ≤ vs.length

theorem RightData.shortest (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) :
    ∃ H, GatheringCost c xs ys P Q (c f) H ∧ H < 2^(count (Shared xs ys)) := by
  obtain ⟨us,gath,bound⟩ := gather_bound (h.sharedFree small) h.leftOut
  have ex : ∃ k, ∃ vs, Gather (Shared xs ys) c P Q (c f) vs ∧ vs.length = k :=
    ⟨_,us,gath,rfl⟩
  obtain ⟨H,best,least⟩ := least_witness ex
  exact ⟨H,⟨best,fun vs p => least _ ⟨vs,p,rfl⟩⟩,Nat.lt_of_le_of_lt (least _ ⟨us,gath,rfl⟩) bound⟩

theorem OrderedArms.shortest (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) :
    ∃ H, GatheringCost c xs ys P Q (c f) H ∧ H < 2^(count (Shared xs ys)) :=
  h.data.shortest small

theorem OrderedArms.close (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (price : ∀ H, GatheringCost c xs ys P Q (c f) H → H < 2^(count (Shared xs ys)) →
      Repay t (count (fun i => ¬Visits xs i)) H (word c ys)) :
    Paid t n (word c xs) (word c ys) := by
  obtain ⟨H,gath,short⟩ := h.shortest small
  have pr := price H gath short
  obtain ⟨us,path,rfl⟩ := gath.1
  have bound : us.length < 2^(t+2) := Nat.lt_of_lt_of_le short
    (Nat.pow_le_pow_right (by decide) h.sizes.few)
  exact balance (h.bonus us path bound) pr (count_compl (Visits xs))

/-- A right arm may be paid at its full tower price when there is a
large shared disk. Otherwise the smaller price needs only cover a
shortest gathering of the shared disks. -/
def RightPrice : Prop :=
  ∀ {t n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {P Q : Fin 5} {f g : Fin n},
    OrderedArms t c xs ys P Q f g →
    ((∃ i, Shared xs ys i ∧ f < i) →
      Strong t (count (fun i => ¬Visits xs i)) (word c ys)) ∧
    ((∀ i, Shared xs ys i → i < f) →
      ∀ H, GatheringCost c xs ys P Q (c f) H → H < 2^(count (Shared xs ys)) →
        Repay t (count (fun i => ¬Visits xs i)) H (word c ys))

theorem RightPrice.sufficesForQ (proof : RightPrice) : QFive := by
  apply OrderedFive.sufficesForQ
  intro t n c xs ys P Q f g h
  by_cases big : ∃ i, Shared xs ys i ∧ f < i
  · exact .combine (h.toArms.leftFree t) ((proof h).1 big) (Nat.le_of_eq (count_compl _).symm)
  · have small (i) (si : Shared xs ys i) : i < f := by
      have ne : i ≠ f := fun e => h.outerL.1 (e ▸ si.2)
      exact Nat.lt_of_not_ge (fun ge => big ⟨i,si,by omega⟩)
    exact h.close small ((proof h).2 small)

theorem RightPrice.frame_stewart (proof : RightPrice) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  QFive.frame_stewart (sufficesForQ proof) n

end Hanoi.Replay
