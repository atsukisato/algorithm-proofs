module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.Range
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Standalone statement for Comparator

This module is built in a separate environment. It imports no solution
files. The four placeholders below specify the targets of comparison.
-/
@[expose] public section
namespace Reversals

inductive Path : List ℕ → List ℕ → List ℕ → Prop
  | nil (x : List ℕ) : Path x x []
  | cons (u v w : List ℕ) {y ls : List ℕ} (hv : 2 ≤ v.length)
      (ht : Path (u ++ v.reverse ++ w) y ls) :
      Path (u ++ v ++ w) y (v.length :: ls)

def words (ys : List ℕ) : Finset (List ℕ) := ys.permutations.toFinset

noncomputable section

def cost (a : ℝ) (ls : List ℕ) : ℝ :=
  (ls.map fun l : ℕ => (l : ℝ)^a).sum

def optimal (a : ℝ) (n : ℕ) (x : List ℕ) :=
  sInf {v : ℝ | ∃ ls, Path x (List.range n) ls ∧ cost a ls = v}

def worst (a : ℝ) (n : ℕ) :=
  sSup {v : ℝ | ∃ x ∈ words (List.range n), optimal a n x = v}

def mean (a : ℝ) (n : ℕ) :=
  (∑ x ∈ words (List.range n), optimal a n x) / (words (List.range n)).card

def lg (n : ℕ) : ℝ := Real.log n / Real.log 2

def window (u δ : ℝ) : ℝ := if δ = 0 then u else min u (1 / δ)

def scale (n : ℕ) (a : ℝ) : ℝ :=
  if a ≤ 1 then n * (1 + a * lg n * window (lg n) (1-a))
  else if a ≤ 2 then (n:ℝ)^a * (window (lg n) (a-1))^2
  else (2:ℝ)^a * (n:ℝ)^2

def fixedScale (n : ℕ) (a : ℝ) : ℝ :=
  if a = 0 then n
  else if a < 1 then n * lg n
  else if a = 1 then n * lg n ^ 2
  else if a < 2 then (n:ℝ) ^ a
  else (n:ℝ)^2

theorem optimal_spec {a : ℝ} (ha : 0 ≤ a) {n : ℕ} {x : List ℕ}
    (hx : x ∈ words (List.range n)) :
    IsLeast {v : ℝ | ∃ ls, Path x (List.range n) ls ∧ cost a ls = v} (optimal a n x) := by
  sorry

theorem worst_spec (a : ℝ) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ x ∈ words (List.range n), optimal a n x = v} (worst a n) := by
  sorry

theorem main_theorem :
    (∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 ≤ a →
      scale n a / 10000000000 ≤ mean a n ∧ mean a n ≤ worst a n ∧
      worst a n ≤ 100000 * scale n a) ∧
    (∀ n : ℕ, 122880 ≤ n → ∃ G : Finset (List ℕ), G ⊆ words (List.range n) ∧
      (words (List.range n) \ G).card * 2^(n/3840) ≤ (words (List.range n)).card ∧
      ∀ x ∈ G, ∀ a : ℝ, 0 ≤ a →
        scale n a / 10000000000 ≤ optimal a n x ∧ optimal a n x ≤ 100000 * scale n a) := by
  sorry

theorem fixed_exponent (a : ℝ) (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * fixedScale n a ≤ mean a n ∧ mean a n ≤ worst a n ∧
        worst a n ≤ C * fixedScale n a := by
  sorry

end
end Reversals
end
