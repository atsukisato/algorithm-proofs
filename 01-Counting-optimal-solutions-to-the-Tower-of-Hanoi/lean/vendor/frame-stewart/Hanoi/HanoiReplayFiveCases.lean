module

public import HanoiReplayFourExact

@[expose] public section

/-! Five-peg arms that are already paid for by four-peg estimates.
The remaining implication is explicitly conditional. -/
namespace Hanoi.Replay
open Essential IntervalBound

variable {m a b z t : Nat} {U V : Word 5}

def target (t : Nat) := 2^(t+2)*(tri (t+3)+1)+1

def Paid (t m : Nat) (U V : Word 5) : Prop :=
  ∃ i j, ∃ X Y : Word 5, Plays i X ∧ X.Sublist U ∧ Plays j Y ∧ Y.Sublist V ∧
    2*2^(t+1)*m + X.length + Y.length ≤
      U.length + V.length + 2^(t+1)*(i+j) + target t

theorem Paid.swap (h : Paid t m U V) : Paid t m V U := by
  obtain ⟨i,j,X,Y,px,sx,py,sy,pay⟩ := h
  exact ⟨j,i,Y,X,py,sy,px,sx,by rw [Nat.add_comm j i]; omega⟩

def freeCharge (t : Nat) := 2^(t+1)*tri (t+4)
def towerCharge (t : Nat) := 2^(t+1)*(tri (t+2)+1)+1

theorem charge_sum (t : Nat) : freeCharge t + towerCharge t = target t := by
  unfold freeCharge towerCharge target
  rw [Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,Nat.mul_assoc 2,
    tri_succ (t+3),tri_succ (t+2)]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

theorem charge_gap (t : Nat) :
    freeCharge t + 1 = towerCharge t + 2*2^(t+1)*(t+3) := by
  unfold freeCharge towerCharge
  rw [tri_succ (t+3),tri_succ (t+2),Nat.mul_assoc 2]
  simp only [Nat.mul_add,Nat.mul_one]
  omega

def Free (t a : Nat) (U : Word 5) :=
  Score (2^(t+1)) U (2*2^(t+1)*a) (freeCharge t)

def Strong (t b : Nat) (V : Word 5) :=
  Score (2^(t+1)) V (2*2^(t+1)*b) (towerCharge t)

theorem Paid.combine (left : Free t a U) (right : Strong t b V) (sz : m ≤ a+b) :
    Paid t m U V := by
  apply pair_of_scores left right
  have fit := Nat.mul_le_mul_left (2*2^(t+1)) sz
  rw [Nat.mul_add] at fit
  have := charge_sum t
  omega

/-- At least l−1 shared disks cover the difference between the two prices. -/
theorem Paid.overlap (left : Free t a U) (right : Free t b V) (sz : m+(t+3) ≤ a+b) :
    Paid t m U V := by
  apply pair_of_scores left right
  have fit := Nat.mul_le_mul_left (2*2^(t+1)) sz
  rw [Nat.mul_add _ m _,Nat.mul_add _ a b] at fit
  have gap := charge_gap t
  have sum := charge_sum t
  omega

/-- Keeping all active disks of the second arm suffices if it contains
at most w+z exclusive disks. Its shared disks earn credit too. -/
theorem Paid.keep (left : Free t a U) (right : Plays b V)
    (sz : 2*m ≤ 2*a + b + (tri (t+2)+1)) : Paid t m U V := by
  have cost : Score (2^(t+1)) V (2^(t+1)*b) 0 := right.keep (Nat.le_refl _)
  apply pair_of_scores left cost
  have fit := Nat.mul_le_mul_left (2^(t+1)) sz
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ 2 a,Nat.mul_comm _ 2] at fit
  have sum := charge_sum t
  unfold towerCharge at sum
  omega

theorem Paid.keep_both (left : Plays a U) (right : Plays b V)
    (sz : 2*m ≤ a+b+2*(tri (t+3)+1)) : Paid t m U V := by
  have x : Score (2^(t+1)) U (2^(t+1)*a) 0 := left.keep (Nat.le_refl _)
  have y : Score (2^(t+1)) V (2^(t+1)*b) 0 := right.keep (Nat.le_refl _)
  apply pair_of_scores x y
  have fit := Nat.mul_le_mul_left (2^(t+1)) sz
  rw [Nat.mul_add,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc _ 2 _,Nat.mul_comm _ 2] at fit
  rw [target,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2]
  omega

/-- Necessary conditions for a failure of the two-arm estimate.
Here a and b count active disks on each arm, including shared disks. -/
structure Remaining (t m a b z : Nat) : Prop where
  union : a+b = m+z
  few : z ≤ t+2
  large : 2*(tri (t+3)+1)+z < m
  left : tri (t+2)+1+2*z < a
  right : tri (t+2)+1+2*z < b

theorem remaining {P Q : Fin 5} (left : Plays a U) (right : Plays b V)
    (offL : Avoids P U) (offR : Avoids Q V) (sz : a+b = m+z)
    (fail : ¬Paid t m U V) : Remaining t m a b z := by
  have L : Free t a U := freeFourOff t left offL
  have R : Free t b V := freeFourOff t right offR
  refine ⟨sz,?_,?_,?_,?_⟩
  · exact Nat.le_of_not_gt (fun h => fail (.overlap L R (by omega)))
  · exact Nat.lt_of_not_le (fun h => fail (.keep_both left right (by omega)))
  · exact Nat.lt_of_not_le (fun h => fail (.swap (.keep R left (by omega))))
  · exact Nat.lt_of_not_le (fun h => fail (.keep L right (by omega)))

/-- The outstanding cases of the five-peg inequality. -/
def RemainingFive : Prop :=
  ∀ (t : Nat) {m : Nat} (c : Board m 5) (xs ys : List (Move m 5)) (P Q : Fin 5),
    P ≠ Q → LegalPath c xs → LegalPath c ys → Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    Remaining t m (count (Visits xs)) (count (Visits ys))
      (count (fun i => Visits xs i ∧ Visits ys i)) → Paid t m (word c xs) (word c ys)

theorem RemainingFive.sufficesForQ (h : RemainingFive) : QFive := by
  intro t m c xs ys P Q ne lx ly ax ay seen
  have paid : Paid t m (word c xs) (word c ys) := by
    apply Classical.byContradiction
    intro fail
    exact fail (h t c xs ys P Q ne lx ly ax ay seen
      (remaining (active c xs lx) (active c ys ly) ax ay (count_union seen) fail))
  simpa only [Paid,length_word,target] using paid

end Hanoi.Replay
