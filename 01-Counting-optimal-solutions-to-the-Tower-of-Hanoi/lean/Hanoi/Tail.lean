module

/-!
Propagate an integer enclosure through all later four-peg stages.

The argument applies separately to the count at the left endpoint and
the maximum count in a stage. In either application the counting recurrence
and the initial bit length are hypotheses. All bounds here are finite
integer inequalities, so no logarithms or limits enter the proof.
-/

@[expose] public section
namespace Hanoi

/-- Numerator of the tail allowance at stage j, with denominator 2^j. -/
def stageTail (j : Nat) : Nat := 4 * (j^3 + 6*j^2 + 18*j + 26)

/-- Doubling the allowance pays for one step and leaves the next allowance. -/
theorem stageTail_step (i : Nat) :
    stageTail (i + 1) + 4 * (i + 1)^3 = 2 * stageTail i := by
  unfold stageTail
  grind

/-- Folding the allowance into each count removes the overhead in the upper bound. -/
theorem stageTail_absorb {i x y : Nat} (h : y ≤ 2^(4 * (i + 1)^3) * x^2) :
    y * 2^stageTail (i + 1) ≤ (x * 2^stageTail i)^2 := by
  calc
    y * 2^stageTail (i + 1)
        ≤ (2^(4 * (i + 1)^3) * x^2) * 2^stageTail (i + 1) :=
            Nat.mul_le_mul_right _ h
    _ = x^2 * (2^stageTail (i + 1) * 2^(4 * (i + 1)^3)) := by
      rw [Nat.mul_comm _ (x^2), Nat.mul_assoc, Nat.mul_comm (2^(4 * (i + 1)^3))]
    _ = (x * 2^stageTail i)^2 := by
      rw [← Nat.pow_add, stageTail_step, Nat.mul_comm 2 (stageTail i),
          Nat.pow_mul, Nat.mul_pow]

private theorem exponent_step (c : Nat) {J i : Nat} (hi : J ≤ i) :
    2^(c * 2^(i+1-J)) = (2^(c * 2^(i-J)))^2 := by
  rw [Nat.succ_sub hi, Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_mul]

/-- At stage k the upper bound still includes the unspent allowance for every
later step. The lower bound uses only repeated squaring. -/
theorem stage_bounds_strong (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧
    f k * 2^stageTail k < 2^((d + stageTail J) * 2^(k-J)) := by
  induction hk with
  | refl =>
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one, Nat.pow_add]
    exact ⟨bits.1, Nat.mul_lt_mul_of_pos_right bits.2 (Nat.pow_pos (by decide))⟩
  | @step i hi ih =>
    rw [exponent_step (d-1) hi, exponent_step (d + stageTail J) hi]
    obtain ⟨hl, hu⟩ := step i hi
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left ih.1 2) hl,
      Nat.lt_of_le_of_lt (stageTail_absorb hu) (Nat.pow_lt_pow_left ih.2 (by decide))⟩

/-- The same normalized enclosure holds at every stage from J onward. -/
theorem stage_bounds (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧ f k < 2^((d + stageTail J) * 2^(k-J)) := by
  obtain ⟨hl, hu⟩ := stage_bounds_strong f J d step bits k hk
  exact ⟨hl, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hu⟩

end Hanoi
end
