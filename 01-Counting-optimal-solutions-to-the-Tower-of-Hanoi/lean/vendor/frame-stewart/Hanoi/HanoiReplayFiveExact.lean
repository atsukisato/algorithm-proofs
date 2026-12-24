module

public import HanoiReplayRoute

@[expose] public section

/-! Five-peg Frame–Stewart optimality and the exact essential cost.
The proof uses the replay inequalities and does not require a finite
search, a numerical cutoff or an external four-peg result. -/
namespace Hanoi.Replay
open Essential Propagation

theorem mixed_price : MixedPrice := observation_price.mixed

theorem right_price : RightPrice := mixed_price.rightPrice

theorem qFive : QFive := right_price.sufficesForQ

/-- Exact five-peg essential cost from four disks on. -/
theorem five_grosu (n : Nat) (hn : 4 ≤ n) :
    EssentialLowerBound n 5 ((frameFive n + 9)/4) ∧
    ChangingPath n 5 ((frameFive n + 9)/4) ∧ (frameFive n + 9)%4 = 0 :=
  qFive.grosu n hn

theorem five_distance (n : Nat) : distance 2 n = frameFive n :=
  qFive.distance_eq n

theorem five_frame_stewart (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  qFive.frame_stewart n

/-- Direct formulation for any pair of distinct pegs. The first
conjunct gives a legal path of precisely the stated length. The
second applies to every legal path with those endpoints. -/
theorem five_exact (n : Nat) (a b : Fin 5) (ab : a ≠ b) :
    (∃ ms : List (Move n 5), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameFive n) ∧
    (∀ ms : List (Move n 5), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameFive n ≤ ms.length) := by
  obtain ⟨lower,upper⟩ := five_frame_stewart n
  obtain ⟨ms,leg,last,len⟩ := upper a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower a b ab ms leg last)⟩,lower a b ab⟩

/-- A path attaining the essential cost and the matching universal
lower bound, with no division or rounding in the statement. -/
theorem five_essential_exact (n : Nat) (hn : 4 ≤ n) :
    (∃ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms ∧
      (∀ i, Visits ms i) ∧ 4*ms.length = frameFive n + 9) ∧
    (∀ (c : Board n 5) (ms : List (Move n 5)), LegalPath c ms →
      (∀ i, Visits ms i) → frameFive n + 9 ≤ 4*ms.length) := by
  obtain ⟨lower,upper,div⟩ := five_grosu n hn
  obtain ⟨c,d,_,diff,ms,leg,last,len⟩ := upper 0
  have all (i) : Visits ms i := by
    apply Classical.byContradiction
    intro no
    have fixed := run_stationary c i ms (fun a ha e => no ⟨a,ha,e⟩)
    rw [last] at fixed
    exact diff _ fixed.symm
  refine ⟨⟨c,ms,leg,all,by have := lower c ms leg all; omega⟩,?_⟩
  intro u xs path moves
  have := lower u xs path moves
  omega

end Hanoi.Replay
