module
public import Hanoi.DigitBounds
public import Hanoi.Assemble
public import Hanoi.Structure
public import Hanoi.SeedProof
public import Hanoi.MergeCombine

/-! The universal constants A and C are represented by strict lower cuts.
A uses the left endpoints and C the maxima of the closed four-peg stages. -/

@[expose] public section
namespace Hanoi

/-- Theorem 1 on the stage scale. The same two cuts occur in the
limit identities and in the four exact comparisons with decimals.
For b > 0, A a b means a/b < A, and likewise for C. -/
theorem main_theorem :
    let A := constantAbove fourLeft
    let C := constantAbove fourMax
    (∀ p, 4 ≤ p → ∀ a b, 0 < b →
      (liminfAbove p a b ↔ A a b) ∧ (limsupAbove p a b ↔ C a b)) ∧
    (A 948107 1000000 ∧ ¬A 948108 1000000) ∧
    (C 2301503 1000000 ∧ ¬C 2301504 1000000) :=
  ⟨sharp_of_interleavings (interleaving_of_cover (cover_of_central centralTower)),
   four_peg_digits Merge.decomposition seed_checks⟩

end Hanoi
end
