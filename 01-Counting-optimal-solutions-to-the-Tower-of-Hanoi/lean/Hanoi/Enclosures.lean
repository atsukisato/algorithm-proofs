module

/-!
Exact arithmetic for the decimal enclosures at stage 42.

The bit lengths and the analytic tail bound are inputs from the paper.
This file checks the endpoint arithmetic and the rounding implications.
It does not compute the counts or establish the hypotheses for the limits.
All comparisons of fractions use cross multiplication in Nat.
-/

@[expose] public section
namespace Hanoi

/-- The numerator of the paper's tail bound with denominator 2^42. -/
def tailNumerator42 : Nat := 4 * (42^3 + 6 * 42^2 + 18 * 42 + 26)

theorem tailNumerator42_eq : tailNumerator42 = 341816 := by decide

/-- Outward rounding to nine decimal places for the reported left endpoint bit length. -/
theorem stage42_A_endpoints :
    948107586 * 2^42 ≤ (4169821264014 - 1) * 10^9 ∧
    (4169821264014 + tailNumerator42) * 10^9 ≤ 948107665 * 2^42 := by
  decide

/-- Outward rounding to nine decimal places for the reported maximum bit length. -/
theorem stage42_C_endpoints :
    2301503339 * 2^42 ≤ (10122118733640 - 1) * 10^9 ∧
    (10122118733640 + tailNumerator42) * 10^9 ≤ 2301503418 * 2^42 := by
  decide

-- Give a direct proof so this arithmetic argument uses no axioms.
private theorem swapFactors (x y z : Nat) : x * y * z = x * z * y := by
  have assoc (n m : Nat) : x * n * m = x * (n * m) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Nat.mul_succ n m, Nat.mul_add, ih]
  exact (assoc y z).trans ((congrArg (x * ·) (Nat.mul_comm y z)).trans (assoc z y).symm)

private theorem enclose {a b d lo hi mid : Nat} (hb : 0 < b)
    (bounds : (d - 1) * b ≤ a * 2^42 ∧ a * 2^42 ≤ (d + tailNumerator42) * b)
    (ends : lo * 2^42 ≤ (d - 1) * 10^9 ∧ (d + tailNumerator42) * 10^9 ≤ hi * 2^42)
    (inside : mid * 1000 - 500 < lo ∧ hi < mid * 1000 + 500) :
    (lo * b ≤ a * 10^9 ∧ a * 10^9 ≤ hi * b) ∧
    ((mid * 1000 - 500) * b < a * 10^9 ∧ a * 10^9 < (mid * 1000 + 500) * b) := by
  have hp : 0 < 2^42 := by decide
  have hl : lo * b ≤ a * 10^9 := by
    refine Nat.le_of_mul_le_mul_right ?_ hp
    calc
      lo * b * 2^42 = lo * 2^42 * b := swapFactors _ _ _
      _ ≤ (d - 1) * 10^9 * b := Nat.mul_le_mul_right _ ends.1
      _ = (d - 1) * b * 10^9 := swapFactors _ _ _
      _ ≤ a * 2^42 * 10^9 := Nat.mul_le_mul_right _ bounds.1
      _ = a * 10^9 * 2^42 := swapFactors _ _ _
  have hu : a * 10^9 ≤ hi * b := by
    refine Nat.le_of_mul_le_mul_right ?_ hp
    calc
      a * 10^9 * 2^42 = a * 2^42 * 10^9 := swapFactors _ _ _
      _ ≤ (d + tailNumerator42) * b * 10^9 := Nat.mul_le_mul_right _ bounds.2
      _ = (d + tailNumerator42) * 10^9 * b := swapFactors _ _ _
      _ ≤ hi * 2^42 * b := Nat.mul_le_mul_right _ ends.2
      _ = hi * b * 2^42 := swapFactors _ _ _
  exact ⟨⟨hl, hu⟩, Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right inside.1 hb) hl,
    Nat.lt_of_le_of_lt hu (Nat.mul_lt_mul_of_pos_right inside.2 hb)⟩

/-- Any rational a/b in the assumed dyadic interval lies in [0.948107586, 0.948107665]
and strictly between the two rounding thresholds for 0.948108. -/
theorem stage42_A_enclosure (a b : Nat) (hb : 0 < b)
    (bounds : (4169821264014 - 1) * b ≤ a * 2^42 ∧
      a * 2^42 ≤ (4169821264014 + tailNumerator42) * b) :
    (948107586 * b ≤ a * 10^9 ∧ a * 10^9 ≤ 948107665 * b) ∧
    ((948108 * 1000 - 500) * b < a * 10^9 ∧ a * 10^9 < (948108 * 1000 + 500) * b) :=
  enclose (mid := 948108) hb bounds stage42_A_endpoints (by decide)

/-- Any rational a/b in the assumed dyadic interval lies in [2.301503339, 2.301503418]
and strictly between the two rounding thresholds for 2.301503. -/
theorem stage42_C_enclosure (a b : Nat) (hb : 0 < b)
    (bounds : (10122118733640 - 1) * b ≤ a * 2^42 ∧
      a * 2^42 ≤ (10122118733640 + tailNumerator42) * b) :
    (2301503339 * b ≤ a * 10^9 ∧ a * 10^9 ≤ 2301503418 * b) ∧
    ((2301503 * 1000 - 500) * b < a * 10^9 ∧ a * 10^9 < (2301503 * 1000 + 500) * b) :=
  enclose (mid := 2301503) hb bounds stage42_C_endpoints (by decide)

end Hanoi
end
