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

/-- The supremum of log₂(f j)/2^j over j ≥ 42 is strictly greater than a/b. -/
def constantAbove (f : Nat → Nat) (a b : Nat) : Prop :=
  ∃ j, 42 ≤ j ∧ 2^(a * 2^j) < (f j)^b

/-- Full statement on the stage scale. FourPeg proves the case p = 4
assuming optimal split lengths. Main derives both cuts for every fixed
p ≥ 4 from the length formula and the interleaving bound. Neither the eventual threshold nor the witnessing stages are
required to be uniform in p. -/
def SharpAsymptotics : Prop :=
  ∀ p, 4 ≤ p → ∀ a b, 0 < b →
    (liminfAbove p a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove p a b ↔ constantAbove fourMax a b)

theorem liminfAbove_implies_limsupAbove {p a b : Nat} (h : liminfAbove p a b) :
    limsupAbove p a b := by
  obtain ⟨c,d,hd,hc,K,hK⟩ := h
  exact ⟨c,d,hd,hc,fun L => ⟨max L K, Nat.le_max_left _ _, 0, Nat.zero_le _,
    hK _ (Nat.le_max_right _ _) 0 (Nat.zero_le _)⟩⟩

/-- A uniform stage enclosure puts the corresponding cut inside the same
interval. Use one unit of slack in the last place for the strict lower test. -/
theorem bracket_cut {f : Nat → Nat} {scale lo hi : Nat} (hlo : 0 < lo)
    (h : ∀ k, 42 ≤ k → StageEnclosure scale lo hi k (f k)) :
    constantAbove f (lo - 1) scale ∧ ¬constantAbove f hi scale := by
  constructor
  · refine ⟨42, Nat.le_refl _, Nat.lt_of_lt_of_le ?_ (h 42 (Nat.le_refl _)).1⟩
    exact Nat.pow_lt_pow_right (by decide)
      (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide)))
  · rintro ⟨j,hj,hgt⟩
    exact Nat.lt_asymm hgt (h j hj).2

/-- Numeric bounds on the two cuts, conditional on the four-peg recurrence
and the finite bit lengths. No many-peg asymptotic hypothesis is needed. -/
theorem constant_brackets (h : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits 4169821264014 10122118733640) :
    (constantAbove fourLeft 948107585 (10^9) ∧ ¬constantAbove fourLeft 948107665 (10^9)) ∧
    (constantAbove fourMax 2301503338 (10^9) ∧ ¬constantAbove fourMax 2301503418 (10^9)) := by
  have b := four_stage_enclosures h bits
  exact ⟨bracket_cut (lo := 948107586) (by decide) (fun k hk => (b k hk).1),
         bracket_cut (lo := 2301503339) (by decide) (fun k hk => (b k hk).2)⟩

end Hanoi
end
