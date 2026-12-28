module
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Independent finite specification for Comparator. This module is
excluded from the proof build. The three target statements alone are admitted. -/
@[expose] public section
namespace PopStack
open Filter Topology Finset
open scoped Classical

def scan (a : ℕ) (z : List ℕ) : List ℕ → List ℕ
  | [] => a :: z
  | b :: xs =>
    if b < a then scan b (a :: z) xs else (a :: z) ++ scan b [] xs

def pop : List ℕ → List ℕ
  | [] => []
  | a :: xs => scan a [] xs

def row (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | t + 1 => pop (row xs t)

abbrev Perms (n : ℕ) := Equiv.Perm (Fin n)

def input {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (π i).val

noncomputable def passes {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {t : ℕ | row (input π) t = List.range n}

noncomputable def fastFraction (n : ℕ) (ε : ℝ) : ℝ :=
  ((univ.filter fun π : Equiv.Perm (Fin n) =>
    (passes π : ℝ) ≤ (1-ε)*n).card : ℝ) / Fintype.card (Equiv.Perm (Fin n))

noncomputable def normalizedMean (n : ℕ) : ℝ :=
  (∑ π : Perms n, passes π : ℕ) / ((Fintype.card (Perms n) : ℝ) * n)

theorem finite_bounds :
    (∀ n, ∀ π : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | row (input π) t = List.range n} (passes π) ∧ passes π ≤ n-1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε) := by
  sorry

theorem main_theorem :
    Tendsto normalizedMean atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε ∧
        fastFraction n ε ≤ Real.exp (-c*n)) := by
  sorry

theorem convergence :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((univ.filter fun π : Perms n => ε ≤ |(passes π : ℝ)/n-1|).card : ℝ) /
        Fintype.card (Perms n)) atTop (𝓝 0)) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun n : ℕ =>
      (∑ π : Perms n, |(passes π : ℝ)/n-1| ^ p) / Fintype.card (Perms n)) atTop (𝓝 0)) := by
  sorry

end PopStack
end
