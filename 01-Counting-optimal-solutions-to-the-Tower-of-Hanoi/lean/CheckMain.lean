module
import Hanoi
import Lean

/-!
Audit Theorem 1 independently of the names used for its limit predicates.
Write out the stage indices, strict rational comparisons and closed interval
for the maximum. Check each predicate by definitional
equality before substituting the decimal bounds.
-/
open Hanoi

-- Raise the comparison with a/b to the positive stage width W.
-- This removes the fractional exponent r/W from the denominator.
private def exceeds (p k r a b : Nat) : Prop :=
  let W := binom (k + p - 3) (p - 3)
  let D := binom (k + p - 4) (p - 4)
  let n := binom (k + p - 3) (p - 2) + r
  (a * 2^k * D)^W * 2^r < (b * Nat.log2 (P p n))^W

private def lowerCut (p a b : Nat) : Prop :=
  ∃ c d : Nat, 0 < d ∧ a*d < b*c ∧
    ∃ K, ∀ k, K ≤ k → ∀ r, r ≤ binom (k + p - 3) (p - 3) → exceeds p k r c d

private def upperCut (p a b : Nat) : Prop :=
  ∃ c d : Nat, 0 < d ∧ a*d < b*c ∧
    ∀ K, ∃ k, K ≤ k ∧ ∃ r, r ≤ binom (k + p - 3) (p - 3) ∧ exceeds p k r c d

private def left (a b : Nat) : Prop :=
  ∃ j : Nat, 2^(a * 2^j) < P 4 (j * (j+1) / 2)^b

private def peakCut (a b : Nat) : Prop :=
  ∃ j : Nat, 2^(a * 2^j) < (maxThrough (fun r => P 4 (j * (j+1) / 2 + r)) (j+1))^b

example :
    (∀ p, 4 ≤ p → ∀ a b, 0 < b →
       (lowerCut p a b ↔ left a b) ∧ (upperCut p a b ↔ peakCut a b)) ∧
    (left 948107 1000000 ∧ ¬left 948108 1000000) ∧
    (peakCut 2301503 1000000 ∧ ¬peakCut 2301504 1000000) := by
  rw [show left = constantAbove fourLeft from rfl,
      show peakCut = constantAbove fourMax from rfl,
      show lowerCut = liminfAbove from rfl,
      show upperCut = limsupAbove from rfl]
  exact main_theorem

#check Hanoi.main_theorem
#print axioms Hanoi.main_theorem

open Lean in
run_cmd do
  for name in ← collectAxioms ``Hanoi.main_theorem do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "Unexpected dependency of Hanoi.main_theorem on {name}"
