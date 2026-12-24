module
public import Hanoi.Asymptotics

/-!
Exact rational comparisons for the four-peg limits.
The proof uses comparisons of integer powers, with no numerical input.
-/

@[expose] public section
namespace Hanoi

/-- Numerator of the tail allowance at stage j, with denominator 2^j. -/
def stageTail (j : Nat) : Nat := 2 * (j + 2)

/-- Doubling the allowance pays for one step and leaves the next allowance. -/
theorem stageTail_step (i : Nat) :
    stageTail (i + 1) + 2 * (i + 1) = 2 * stageTail i := by
  unfold stageTail
  omega

/-- Folding the allowance into each count removes the overhead in the upper bound. -/
theorem stageTail_absorb {i x y : Nat} (h : y ≤ 2^(2 * (i + 1)) * x^2) :
    y * 2^stageTail (i + 1) ≤ (x * 2^stageTail i)^2 := by
  calc
    y * 2^stageTail (i + 1)
        ≤ (2^(2 * (i + 1)) * x^2) * 2^stageTail (i + 1) :=
            Nat.mul_le_mul_right _ h
    _ = x^2 * (2^stageTail (i + 1) * 2^(2 * (i + 1))) := by
      rw [Nat.mul_comm _ (x^2), Nat.mul_assoc, Nat.mul_comm (2^(2 * (i + 1)))]
    _ = (x * 2^stageTail i)^2 := by
      rw [← Nat.pow_add, stageTail_step, Nat.mul_comm 2 (stageTail i),
          Nat.pow_mul, Nat.mul_pow]

/-- An early witness also occurs at every later stage. This allows an
enclosure starting at a chosen stage to control the all-stage supremum. -/
theorem advance_witness {f : Nat → Nat} (mono : ∀ j, f j ^ 2 ≤ f (j+1))
    {a b j k : Nat} (h : 2^(a * 2^j) < (f j)^b) (hk : j ≤ k) :
    2^(a * 2^k) < (f k)^b := by
  induction hk with
  | refl => exact h
  | @step i _ ih =>
    rw [Nat.pow_succ 2 i, ← Nat.mul_assoc, Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left ih (by decide : 2 ≠ 0))
      (by rw [← Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]; exact Nat.pow_le_pow_left (mono i) b)

/-- Compare log₂(f k)/2^k strictly with a/b, for b > 0 and f k > 0. -/
def stageAbove (f : Nat → Nat) (k a b : Nat) : Prop :=
  2^(a * 2^k) < (f k)^b

/-- Write L for the cut constantAbove f and L_J = log₂(f J)/2^J.
These inclusions of strict lower cuts express L_J ≤ L ≤ L_J + E_J,
where E_J = stageTail J / 2^J. No rounding of the logarithms is involved. -/
def TruncationBound (f : Nat → Nat) (J : Nat) : Prop :=
  ∀ a b, 0 < b →
    (stageAbove f J a b → constantAbove f a b) ∧
    (constantAbove f a b → 2^(a * 2^J) < (f J * 2^stageTail J)^b)

/-- The supremum includes early stages, so the lower bound starts at zero.
Only steps starting at J or later need the explicit upper estimate. -/
theorem stage_truncation {f : Nat → Nat} (lower : ∀ i, f i ^ 2 ≤ f (i+1))
    {J : Nat} (upper : ∀ i, J ≤ i → f (i+1) ≤ 2^(2 * (i+1)) * f i ^ 2) :
    TruncationBound f J := by
  intro a b _
  refine ⟨fun h => ⟨J,h⟩, ?_⟩
  rintro ⟨j,h⟩
  apply Nat.lt_of_not_ge
  intro bad
  -- A threshold bounding the corrected count at J bounds all later ones.
  have barrier (k : Nat) (hk : J ≤ k) :
      (f k * 2^stageTail k)^b ≤ 2^(a*2^k) := by
    induction hk with
    | refl => exact bad
    | @step i hi ih =>
      rw [Nat.pow_succ 2 i, ← Nat.mul_assoc, Nat.pow_mul]
      refine Nat.le_trans (Nat.pow_le_pow_left (stageTail_absorb (upper i hi)) b) ?_
      rw [← Nat.pow_mul, Nat.mul_comm 2 b, Nat.pow_mul]
      exact Nat.pow_le_pow_left ih 2
  have later := advance_witness lower h (Nat.le_max_right J j)
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) b)
      (barrier _ (Nat.le_max_left J j))) later

end Hanoi
end
