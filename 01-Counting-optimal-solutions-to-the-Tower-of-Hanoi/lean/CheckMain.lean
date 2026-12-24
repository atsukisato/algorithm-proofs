module
import Hanoi
import Lean

/-! Check the statement of Theorem 1 with both four-peg cuts spelled out. -/
open Hanoi

example :
    (∀ p, 4 ≤ p → ∀ a b, 0 < b →
       (liminfAbove p a b ↔ constantAbove fourLeft a b) ∧
       (limsupAbove p a b ↔ constantAbove fourMax a b)) ∧
    (constantAbove fourLeft 948107 1000000 ∧ ¬constantAbove fourLeft 948108 1000000) ∧
    (constantAbove fourMax 2301503 1000000 ∧ ¬constantAbove fourMax 2301504 1000000) :=
  main_theorem

#check Hanoi.main_theorem
#print axioms Hanoi.main_theorem

open Lean in
run_cmd do
  for name in ← collectAxioms ``Hanoi.main_theorem do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
      throwError "Unexpected dependency of Hanoi.main_theorem on {name}"
