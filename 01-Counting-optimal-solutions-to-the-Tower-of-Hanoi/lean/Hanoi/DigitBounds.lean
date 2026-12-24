module
public import Hanoi.IntervalRows

/-! A finite interval for the binary exponent gives rational bounds on either limit. -/

@[expose] public section
namespace Hanoi

/-- If 2^l ≤ f k ≤ 2^u, the comparisons on the exponents certify
a/d < L ≤ b/d. No logarithms or large powers need to be evaluated. -/
theorem of_dyadic_digits {f : Nat → Nat} {k l u a b d : Nat}
    (cut : TruncationBound f k) (lo : 2^l ≤ f k) (hi : f k ≤ 2^u) (hd : 0 < d)
    (h₁ : a*2^k < l*d) (h₂ : (u + stageTail k)*d ≤ b*2^k) :
    constantAbove f a d ∧ ¬ constantAbove f b d := by
  constructor
  · apply (cut a d hd).1
    unfold stageAbove
    calc
      2^(a*2^k) < 2^(l*d) := Nat.pow_lt_pow_right (by decide) h₁
      _ = (2^l)^d := Nat.pow_mul ..
      _ ≤ (f k)^d := Nat.pow_le_pow_left lo d
  · intro h
    apply Nat.not_le_of_lt ((cut b d hd).2 h)
    calc
      (f k * 2^stageTail k)^d ≤ (2^u * 2^stageTail k)^d :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hi) d
      _ = 2^((u + stageTail k)*d) := by rw [Nat.pow_mul, Nat.pow_add]
      _ ≤ 2^(b*2^k) := Nat.pow_le_pow_right (by decide) h₂

open IntervalRows

-- The shifts keep the unrounded upper entries below 2^(27+s) at each step.
-- No assumption about the size of any row is needed.
private def leftShift (j : Nat) : Nat :=
  ([0,3,27,28,27,28,27,28,28,27,28,28,
    28,27,27,28,27,28,28,27,28,28,28,26][j]?).getD 0

private def peakShift (j : Nat) : Nat :=
  ([9,27,29,28,29,28,29,27,29,28,28,27,
    29,28,29,28,29,28,29,27,29,27,29,27][j]?).getD 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Starting with the four specified integer rows, certify the two
limits of the arithmetic recurrence. Each stage is rounded both ways. -/
theorem recurrence_digits :
    (constantAbove (rowSeries false) 948107 1000000 ∧
      ¬constantAbove (rowSeries false) 948108 1000000) ∧
    (constantAbove (rowSeries true) 2301503 1000000 ∧
      ¬constantAbove (rowSeries true) 2301504 1000000) := by
  constructor
  · have h := exponent_bounds false leftShift 24 127252818 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact of_dyadic_digits (row_truncation false 27 (by decide)) h.1 h.2
      (by decide) (by decide) (by decide)
  · have h := exponent_bounds true peakShift 24 308902521 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact of_dyadic_digits (row_truncation true 27 (by decide)) h.1 h.2
      (by decide) (by decide) (by decide)

/-- The bounds on A and C for the original count P₄. Only the two
four-peg hypotheses are needed to identify the limits. -/
theorem four_peg_digits (paths4 : FourDecomposition) (base : SeedChecks) :
    (constantAbove fourLeft 948107 1000000 ∧ ¬constantAbove fourLeft 948108 1000000) ∧
    (constantAbove fourMax 2301503 1000000 ∧ ¬constantAbove fourMax 2301504 1000000) := by
  have h := recurrence_digits
  simp only [row_transfer paths4 base, ↓reduceIte, Bool.false_eq_true] at h
  exact h

end Hanoi
end
