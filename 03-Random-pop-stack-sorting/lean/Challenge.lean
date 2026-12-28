module
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Independent finite specification for Comparator. This module is
excluded from the proof build. The two target statements alone are admitted. -/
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

def desc (xs : List ℕ) (i : ℤ) : Prop :=
  0 ≤ i ∧ ∃ a b, xs[i.toNat]? = some a ∧ xs[i.toNat + 1]? = some b ∧ b < a

def cuts (n : ℕ) : Finset ℤ := (range (n - 1)).image fun i : ℕ => (i : ℤ)

noncomputable def pivotCuts (d : ℤ → Prop) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun b => d (b - 1) ∧ d b

noncomputable def pivotTotal (n r : ℕ) : ℕ :=
  ∑ π : Perms n, (pivotCuts (desc (row (input π) r)) (cuts n)).card

def SparsePivots : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    c * pivotTotal n r ≤ Fintype.card (Perms n) * n

theorem finite_bounds :
    (∀ n, ∀ π : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | row (input π) t = List.range n} (passes π) ∧ passes π ≤ n-1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε) := by
  sorry

theorem pivot_criterion (hp : SparsePivots) :
    Tendsto normalizedMean atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε ∧
        fastFraction n ε ≤ Real.exp (-c*n)) := by
  sorry

end PopStack
end
