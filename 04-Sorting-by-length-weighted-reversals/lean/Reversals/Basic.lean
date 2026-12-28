module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The unsigned reversal model -/
@[expose] public section
namespace Reversals

/-- A legal sequence of nontrivial contiguous reversals, recorded by length. -/
inductive Path : List ℕ → List ℕ → List ℕ → Prop
  | nil (x : List ℕ) : Path x x []
  | cons (u v w : List ℕ) {y ls : List ℕ} (hv : 2 ≤ v.length)
      (ht : Path (u ++ v.reverse ++ w) y ls) :
      Path (u ++ v ++ w) y (v.length :: ls)

/-- Total cost at exponent a. -/
noncomputable def cost (a : ℝ) (ls : List ℕ) : ℝ :=
  (ls.map fun (l : ℕ) => (l : ℝ)^a).sum

theorem Path.trans {x y z ls ks : List ℕ} (h : Path x y ls) (g : Path y z ks) :
    Path x z (ls ++ ks) := by
  induction h with
  | nil => exact g
  | cons u v w hv ht ih => exact .cons _ _ _ hv (ih g)

theorem Path.symm {x y ls : List ℕ} (h : Path x y ls) : Path y x ls.reverse := by
  induction h with
  | nil => exact .nil _
  | cons u v w hv ht ih =>
    rw [List.reverse_cons]
    apply ih.trans
    simpa using Path.cons u v.reverse w (by simpa) (.nil _)

end Reversals
end
