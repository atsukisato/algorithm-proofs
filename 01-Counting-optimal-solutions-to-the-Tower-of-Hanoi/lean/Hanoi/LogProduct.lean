module

/-! Bound the integer logarithm of a product of three path counts. -/

@[expose] public section
namespace Hanoi

/-- The two outer copies and the middle path contribute their integer logarithms. -/
theorem split_log_lower {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (h : x^2*y ≤ z) :
    2 * Nat.log2 x + Nat.log2 y ≤ Nat.log2 z := by
  have hz := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos hx) hy) h
  apply (Nat.le_log2 (Nat.ne_of_gt hz)).mpr
  rw [Nat.pow_add, Nat.mul_comm 2 (Nat.log2 x), Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt hx)) 2)
    (Nat.log2_self_le (Nat.ne_of_gt hy))) h

/-- Three extra bits cover the rounding of the three logarithms. -/
theorem split_log_upper {x y z M k s : Nat} (hk : 0 < k) (hz : 0 < z)
    (h : z ≤ 2^(M*k^s) * (x^2*y)) :
    Nat.log2 z ≤ 2 * Nat.log2 x + Nat.log2 y + (M+3)*k^s := by
  have bound : Nat.log2 z < M*k^s + ((Nat.log2 x + 1)*2 + (Nat.log2 y + 1)) := by
    apply (Nat.log2_lt (Nat.ne_of_gt hz)).mpr
    rw [Nat.pow_add, Nat.pow_add 2 ((Nat.log2 x + 1)*2), Nat.pow_mul 2 (Nat.log2 x + 1)]
    refine Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide)))
    calc
      x^2 * y ≤ (2^(Nat.log2 x + 1))^2 * y :=
        Nat.mul_le_mul_right y (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) 2)
      _ < _ := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hs : 0 < k^s := Nat.pow_pos hk
  rw [Nat.add_mul]
  omega

end Hanoi
end
