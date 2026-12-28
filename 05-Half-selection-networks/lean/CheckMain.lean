module

import HalfSelection
import Lean

open HalfSelection

-- In the paper's example the first and fifth keys exchange places.
example : Circuit.cmp.run ℕ (fun b => if b then 2 else 4) =
    (fun b => if b then 4 else 2) := by
  funext b
  cases b <;> decide

-- Two disjoint copies of a comparator count as two gates.
example : (Circuit.cmp.copies Bool).cost = 2 := by decide

#check main_theorem
#print axioms main_theorem

open Lean in
run_cmd do
  for decl in [``main_theorem, ``boolean_half, ``Circuit.cost_le, ``Circuit.permutes,
      ``Circuit.selects, ``compaction, ``step_exists, ``exists_block, ``exists_matchings,
      ``union_small, ``exists_shuffle, ``finish] do
    for name in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains name do
        throwError "Unexpected dependency of {decl} on {name}"
