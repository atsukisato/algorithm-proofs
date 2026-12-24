module
public import Hanoi.Asymptotics
public import Hanoi.Interior
public import Hanoi.FrameStewartBridge

/-! Four-peg witnesses and rational margins used for propagation to all peg counts. -/

@[expose] public section
namespace Hanoi

private theorem binom_one (k : Nat) : binom k 1 = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [binom, binom, ih, Nat.add_comm]

theorem start_four (k : Nat) : start 4 k = triangle k := by
  change binom (k+1) 2 = triangle k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binom, binom_one, ih]
    unfold triangle
    rw [show (k+1) * (k+1+1) = k * (k+1) + 2 * (k+1) by grind]
    omega

theorem width_four (k : Nat) : width 4 k = k+1 :=
  binom_one (k+1)

theorem copies_four (k : Nat) : copies 4 k = 1 := by
  change binom k 0 = 1
  rw [binom]

/-- The linear term in the expansion of (a+1)^(k+1) suffices. -/
private theorem linear_term (a k : Nat) : (k+1) * a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.pow_succ a k, ← Nat.mul_assoc,
        Nat.pow_succ (a+1) (k+1), Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right a ih) (Nat.pow_le_pow_left (Nat.le_succ a) (k+1))

/-- For a < b, the power gap eventually absorbs any fixed factor 2^r. -/
theorem root_slack {a b : Nat} (hab : a < b) (r : Nat) :
    ∃ K, ∀ k, K ≤ k → a^(k+1) * 2^r < b^(k+1) := by
  refine ⟨a * 2^r, fun k hk => ?_⟩
  by_cases ha : a = 0
  · subst a
    rw [Nat.zero_pow (Nat.succ_pos k), Nat.zero_mul]
    exact Nat.pow_pos hab
  calc
    a^(k+1) * 2^r = (a * 2^r) * a^k := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (a^k)]
    _ < (k+1) * a^k := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hk)
      (Nat.pow_pos (Nat.pos_of_ne_zero ha))
    _ ≤ (a+1)^(k+1) := linear_term a k
    _ ≤ b^(k+1) := Nat.pow_le_pow_left hab _

/-- One bit of slack before amplification absorbs rounding down the log. -/
private theorem log_after_power {x y b c s : Nat} (hb : 0 < b) (hs : b ≤ s)
    (h : 2^(c+1) ≤ x^b) (hp : x^s ≤ y) : c*s ≤ b * Nat.log2 y := by
  have bounds : 2^((c+1)*s) < 2^((Nat.log2 y+1)*b) := by
    calc
      2^((c+1)*s) = (2^(c+1))^s := Nat.pow_mul _ _ _
      _ ≤ (x^b)^s := Nat.pow_le_pow_left h _
      _ = (x^s)^b := by rw [← Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]
      _ ≤ y^b := Nat.pow_le_pow_left hp _
      _ < (2^(Nat.log2 y+1))^b := Nat.pow_lt_pow_left Nat.lt_log2_self (Nat.ne_of_gt hb)
      _ = 2^((Nat.log2 y+1)*b) := (Nat.pow_mul _ _ _).symm
  have exponents := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bounds
  rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm (Nat.log2 y)] at exponents
  omega

/-- Propagate a strict cut with a uniform rational margin, even after
replacing the real logarithm by its integer part. -/
theorem four_margin {j i a b : Nat} (step : ∀ m, FourLower m)
    (hi : i ≤ j+1) (hb : 0 < b)
    (h : 2^(a*2^j) < (fourCount j i)^b) :
    ∃ c d K : Nat, 0 < d ∧ a*d < b*c ∧
      ∀ k, K ≤ k → ∀ r, i ≤ r → r ≤ i+k-j →
        c * 2^k ≤ d * Nat.log2 (fourCount k r) := by
  obtain ⟨M, hM⟩ := root_slack h 2
  let t := M+1
  let c := a*2^j*t+1
  let d := b*t
  have hd : 0 < d := Nat.mul_pos hb (Nat.succ_pos M)
  have bound : 2^(c+1) ≤ (fourCount j i)^d := by
    dsimp [c, d]
    rw [Nat.add_assoc, Nat.pow_add, Nat.pow_mul 2 (a*2^j) t, Nat.pow_mul (fourCount j i)]
    exact Nat.le_of_lt (hM M (Nat.le_refl _))
  refine ⟨c, d*2^j, j+d, Nat.mul_pos hd (Nat.pow_pos (by decide)), ?_, ?_⟩
  · calc
      a * (d * 2^j) = b * (a*2^j*t) := by
        unfold d
        ac_rfl
      _ < b * c := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hb
  intro k hk r hl hr
  have hjk : j ≤ k := by omega
  have hs : d ≤ 2^(k-j) :=
    Nat.le_trans (by omega : d ≤ k-j) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hp := fourCount_propagates (fun m _ => step m) (Nat.zero_le j) hjk hi hl hr
  calc
    c * 2^k = 2^j * (c * 2^(k-j)) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le hjk]
    _ ≤ 2^j * (d * Nat.log2 (fourCount k r)) :=
      Nat.mul_le_mul_left _ (log_after_power hd hs bound hp)
    _ = d * 2^j * Nat.log2 (fourCount k r) := by ac_rfl

/-- Choose a rational strictly above a/b, below c/d, and below e/(2f).
The common denominator leaves space for both endpoint estimates. -/
theorem common_margin {a b c d e f : Nat} (hb : 0 < b)
    (left : a*d < b*c) (right : 2*a*f < b*e) :
    ∃ u v : Nat, 0 < v ∧ a*v < b*u ∧ u*d < v*c ∧ 2*u*f < v*e := by
  let t := d + 2*f + 1
  have hdt : d < t := by unfold t; omega
  have hft : 2*f < t := by unfold t; omega
  have h₁ := Nat.mul_le_mul_right t left
  have h₂ := Nat.mul_le_mul_right t right
  refine ⟨a*t+1, b*t, Nat.mul_pos hb (by omega), ?_, ?_, ?_⟩ <;> grind

/-- The right endpoint is the next left endpoint. Squaring there doubles
the tested threshold on the current stage scale. -/
theorem right_endpoint_witness {j a b : Nat} (step : ∀ m, FourLower m)
    (hleft : 2^(a*2^j) < fourLeft j ^ b) :
    2^((2*a)*2^j) < fourCount j (j+1)^b := by
  have hs : fourLeft j ^ 2 ≤ fourLeft (j+1) :=
    step j 0 (Nat.zero_le _) 0 (Nat.zero_le _) (Or.inl rfl)
  have he : fourCount j (j+1) = fourLeft (j+1) := by
    simp only [fourLeft, fourCount, triangle_succ, Nat.add_zero]
  rw [he, Nat.mul_assoc, Nat.mul_comm 2 (a * 2^j), Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hleft (by decide : 2 ≠ 0))
    (by rw [← Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]; exact Nat.pow_le_pow_left hs _)

end Hanoi
end
