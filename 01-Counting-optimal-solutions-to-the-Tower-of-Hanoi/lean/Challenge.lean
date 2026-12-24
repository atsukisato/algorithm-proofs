module

/-!
# Counting optimal solutions to the Tower of Hanoi

This standalone specification is for Palomar's Comparator. Its only proof
placeholder is deliberate. The proof in Hanoi.Main imports no part of this
file. Comparator checks the statement and every definition it uses.

Fix distinct labeled pegs 0 and 1. For n = start p k + r, divide the
integer part of log₂(P p n) by 2^k · copies p k · 2^(r / width p k).
The two strict rational cuts describe the lower and upper limits of these
ratios. Section 5 of the paper converts this scale to the continuous one.
-/

@[expose] public section
namespace Hanoi

/-- Disk 0 is the smallest. A peg's stack order is forced by disk sizes. -/
abbrev State (n : Nat) := Fin n → Nat

/-- Move disk i to a different peg b. No smaller disk may obstruct either peg. -/
def legal {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Prop :=
  s i ≠ b.val ∧ ∀ j : Fin n, j < i → s j ≠ s i ∧ s j ≠ b.val

instance {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Decidable (legal s i b) := by
  unfold legal
  infer_instance

/-- The new board after moving disk i to peg b. -/
def move {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : State n :=
  fun j => if j = i then b.val else s j

/-- Number of legal sequences of exactly k moves from s to the tower on peg 1.
Each valid pair (disk, destination) determines exactly one possible first move. -/
def ways (p : Nat) {n : Nat} : Nat → State n → Nat
  | 0, s => if ∀ i, s i = 1 then 1 else 0
  | k + 1, s =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then ways p k (move s i b) else 0).sum).sum

/-- Source peg 0 and target peg 1 are distinct in the intended range p ≥ 4. -/
def countAt (p n k : Nat) : Nat := ways p k (n := n) (fun _ => 0)

/-- The first length k for which any transfer exists. -/
def shortest (p n k : Nat) : Prop :=
  0 < countAt p n k ∧ ∀ j, j < k → countAt p n j = 0

/-- Count at the least feasible length, or zero if no such length exists. -/
noncomputable def P (p n : Nat) : Nat := by
  classical
  exact if h : ∃ k, shortest p n k then countAt p n h.choose else 0

/-- The first disk count of stage j is the triangular number j(j+1)/2. -/
def triangle (j : Nat) : Nat := j * (j + 1) / 2

/-- The paper uses all j+2 offsets from zero through j+1, including both endpoints. -/
noncomputable def fourCount (j r : Nat) : Nat := P 4 (triangle j + r)

/-- Count at the left endpoint of stage j. -/
noncomputable def fourLeft (j : Nat) : Nat := fourCount j 0

/-- Maximum on the closed interval of offsets 0 through r. -/
def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r+1 => max (maxThrough f r) (f (r+1))

/-- Largest count over the closed stage from triangle j to triangle (j+1). -/
noncomputable def fourMax (j : Nat) : Nat := maxThrough (fourCount j) (j+1)

/-- Binomial coefficients by Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n r + binom n (r+1)

/-- First disk count in stage k on p pegs. -/
def start (p k : Nat) := binom (k+p-3) (p-2)

/-- Difference between consecutive stage starts. -/
def width (p k : Nat) := binom (k+p-3) (p-3)

/-- Multiplicity factor D in the stage normalization. -/
def copies (p k : Nat) := binom (k+p-4) (p-4)

/-- At offset r, compare the normalized integer logarithm to a/b.
Raise both sides to the positive stage width to eliminate the fractional power. -/
def above (p k r a b : Nat) : Prop :=
  (a * 2^k * copies p k) ^ width p k * 2^r <
    (b * Nat.log2 (P p (start p k + r))) ^ width p k

/-- A rational strictly above a/b eventually bounds all offsets from below. -/
def liminfAbove (p a b : Nat) : Prop :=
  ∃ c d : Nat, 0 < d ∧ a*d < b*c ∧
    ∃ K, ∀ k, K ≤ k → ∀ r, r ≤ width p k → above p k r c d

/-- A rational strictly above a/b is exceeded in arbitrarily late stages. -/
def limsupAbove (p a b : Nat) : Prop :=
  ∃ c d : Nat, 0 < d ∧ a*d < b*c ∧
    ∀ K, ∃ k, K ≤ k ∧ ∃ r, r ≤ width p k ∧ above p k r c d

/-- The supremum of log₂(f j)/2^j over all j is strictly greater than a/b. -/
def constantAbove (f : Nat → Nat) (a b : Nat) : Prop :=
  ∃ j, 2^(a * 2^j) < (f j)^b

/-- Theorem 1 on the stage scale. The same two cuts occur in the
limit identities and in the four exact comparisons with decimals.
For b > 0, A a b means a/b < A, and likewise for C. -/
theorem main_theorem :
    let A := constantAbove fourLeft
    let C := constantAbove fourMax
    (∀ p, 4 ≤ p → ∀ a b, 0 < b →
      (liminfAbove p a b ↔ A a b) ∧ (limsupAbove p a b ↔ C a b)) ∧
    (A 948107 1000000 ∧ ¬A 948108 1000000) ∧
    (C 2301503 1000000 ∧ ¬C 2301504 1000000) := by
  sorry

end Hanoi
end
