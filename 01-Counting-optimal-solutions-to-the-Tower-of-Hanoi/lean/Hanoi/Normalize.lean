module
public import Hanoi.StageSize
public import Hanoi.FourLimits

/-!
Converting lower bounds for integer logarithms to the strict stage cut.
Near the left endpoint each factor of two costs only a fixed number of
powers. Over a whole stage one extra factor of two suffices.
-/

@[expose] public section
namespace Hanoi

private theorem stage_scaled_above {u v c d F W r x : Nat} (hd : 0 < d) (hF : 0 < F)
    (hs : (u*d)^W * 2^r < (v*c)^W) (hx : c * F ≤ d * x) :
    (u*F)^W * 2^r < (v*x)^W := by
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (n := W) hd)).mp
  calc
    (u*F)^W * 2^r * d^W = (u*d)^W * 2^r * F^W := by
      rw [Nat.mul_right_comm _ (2^r), ← Nat.mul_pow, Nat.mul_right_comm u F d,
          Nat.mul_pow (u*d), Nat.mul_right_comm]
    _ < (v*c)^W * F^W := Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos hF)
    _ ≤ (v*x)^W * d^W := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_assoc v c, Nat.mul_assoc v x, Nat.mul_comm x d]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left v hx) _

/-- Use r blocks of length L to absorb 2^r. The nonempty remainder
gives strict inequality even when r is zero. -/
private theorem slack_blocks {a b L r W : Nat} (h : a < b)
    (hL : a^L * 2 < b^L) (hw : L*r < W) : a^W * 2^r < b^W := by
  have hblocks : a^(L*r) * 2^r ≤ b^(L*r) := by
    rw [Nat.pow_mul, Nat.pow_mul b, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hL) r
  have hrest : a^(W-L*r) < b^(W-L*r) := Nat.pow_lt_pow_left h (by omega)
  calc
    a^W * 2^r = a^(L*r) * 2^r * a^(W-L*r) := by
      rw [Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hw)]
    _ ≤ b^(L*r) * a^(W-L*r) := Nat.mul_le_mul_right _ hblocks
    _ < b^(L*r) * b^(W-L*r) := Nat.mul_lt_mul_of_pos_left hrest (Nat.pow_pos (by omega))
    _ = b^W := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hw)]

/-- For fixed i, the first i offsets per copy occupy a vanishing
fraction of the stage. Any strict rational margin eventually suffices. -/
theorem near_left {p u v c d i : Nat} (hp : 4 ≤ p) (hd : 0 < d) (h : u*d < v*c) :
    ∃ K, ∀ k, K ≤ k → ∀ r, r ≤ i * copies p k →
      c * 2^k * copies p k ≤ d * Nat.log2 (P p (start p k + r)) → above p k r u v := by
  obtain ⟨M, hM⟩ := root_slack h 1
  let L := M+1
  have hL : (u*d)^L * 2 < (v*c)^L := by
    simpa only [Nat.pow_one] using hM M (Nat.le_refl _)
  obtain ⟨K, hK⟩ := width_large hp (L*i+1)
  refine ⟨K, ?_⟩
  intro k hk r hr hl
  have hw : L*r < width p k := by
    have hs := hK k hk
    rw [Nat.succ_mul, Nat.mul_assoc] at hs
    have hd' := copies_pos hp k
    have hr' := Nat.mul_le_mul_left L hr
    omega
  unfold above
  rw [Nat.mul_assoc u]
  rw [Nat.mul_assoc c] at hl
  exact stage_scaled_above hd (Nat.mul_pos (Nat.pow_pos (by decide)) (copies_pos hp k))
    (slack_blocks h hL hw) hl

/-- A margin of a factor of two suffices for every offset, including
the right endpoint shared with the next stage. -/
theorem within_stage {p k r u v c d : Nat} (hp : 4 ≤ p) (hd : 0 < d)
    (h : 2*u*d < v*c) (hr : r ≤ width p k)
    (hl : c * 2^k * copies p k ≤ d * Nat.log2 (P p (start p k + r))) :
    above p k r u v := by
  have hw : 0 < width p k := by
    have ht : 0 < (k+p-3) * copies p k := Nat.mul_pos (by omega) (copies_pos hp k)
    rw [← width_mul hp] at ht
    exact Nat.pos_of_mul_pos_left ht
  have hs : (u*d)^(width p k) * 2^r < (v*c)^(width p k) := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
    rw [← Nat.mul_pow, Nat.mul_comm (u*d), ← Nat.mul_assoc]
    exact Nat.pow_lt_pow_left h (Nat.ne_of_gt hw)
  unfold above
  rw [Nat.mul_assoc u]
  rw [Nat.mul_assoc c] at hl
  exact stage_scaled_above hd (Nat.mul_pos (Nat.pow_pos (by decide)) (copies_pos hp k)) hs hl

end Hanoi
end
