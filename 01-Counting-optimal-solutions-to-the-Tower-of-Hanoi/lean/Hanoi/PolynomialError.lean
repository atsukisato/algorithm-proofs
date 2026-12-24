module

/-! Absorb the polynomial cost of recording interleavings into a dyadic error bound. -/

@[expose] public section
namespace Hanoi

/-- Divide k into s+1 equal blocks. Use one for the constant and the
remaining s blocks to bound each factor of k. -/
theorem polynomial_error (M s t : Nat) :
    ∃ K, ∀ k, K ≤ k → t * (M * k^s) ≤ 2^k := by
  let B := t * M * (s+1)^s
  refine ⟨B * (s+1), fun k hk => ?_⟩
  let q := k / (s+1)
  have hq : B ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hk
  have hB : B ≤ 2^q := Nat.le_trans hq (Nat.le_of_lt Nat.lt_two_pow_self)
  have hk' : k ≤ (s+1) * 2^q :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ k (Nat.succ_pos s)))
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  calc
    t * (M * k^s) = t * M * k^s := (Nat.mul_assoc ..).symm
    _ ≤ t * M * ((s+1) * 2^q)^s :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' s)
    _ = B * (2^q)^s := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ 2^q * (2^q)^s := Nat.mul_le_mul_right _ hB
    _ = 2^((s+1)*q) := by rw [Nat.mul_comm (s+1), Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le k (s+1))

end Hanoi
end
