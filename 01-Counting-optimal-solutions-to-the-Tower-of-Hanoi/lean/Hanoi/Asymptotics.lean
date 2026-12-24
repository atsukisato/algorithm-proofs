module
public import Hanoi.Stage

/-!
The general theorem on the stage scale as an integer proposition. We use strict
rational cuts so that no library of real numbers is needed. The translation
from the paper's scale to the stage scale is explained in the README.
-/

@[expose] public section
namespace Hanoi

/-- Binomial coefficients by Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n r + binom n (r+1)

def start (p k : Nat) := binom (k+p-3) (p-2)
def width (p k : Nat) := binom (k+p-3) (p-3)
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

/-- Both extremal cuts agree for all fixed peg counts. The threshold and
the witnessing stages can depend on the peg count. -/
def SharpAsymptotics : Prop :=
  ∀ p, 4 ≤ p → ∀ a b, 0 < b →
    (liminfAbove p a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove p a b ↔ constantAbove fourMax a b)

end Hanoi
end
