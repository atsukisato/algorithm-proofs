module

public import Reversals.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Powerset

/-! # Inputs and weights for the averaging argument -/
@[expose] public section
namespace Reversals

/-- Distinct arrangements of a fixed target. -/
def words (ys : List ℕ) : Finset (List ℕ) := ys.permutations.toFinset

/-- The counting estimate required at each size. -/
def HardHalf (c : ℝ) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ ys : List ℕ, ys.Nodup → ys.length = m →
    ∃ good : Finset (List ℕ), good ⊆ words ys ∧ (words ys).card ≤ 2 * good.card ∧
      ∀ x ∈ good, ∀ ls, Path x ys ls →
        c * m * (m.log2 : ℝ) ≤ (((ls.map Nat.log2).sum : ℕ) : ℝ)

/-- A sublinear majorant of logarithmic cost. -/
def LogBound (C : ℝ) : Prop :=
  ∀ k : ℕ, (k.log2 : ℝ) ≤ C * (k : ℝ) ^ ((1 : ℝ) / 4)

/-- Expected logarithmic cost after restriction, up to constants. -/
noncomputable def ψ (C x : ℝ) : ℝ :=
  min (x ^ 2) (C * x ^ ((1 : ℝ) / 4))

end Reversals
end
