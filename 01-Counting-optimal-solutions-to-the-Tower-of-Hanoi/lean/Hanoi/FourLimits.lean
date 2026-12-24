module
public import Hanoi.Asymptotics
public import Hanoi.Interior
public import Hanoi.Overhead

/-!
The two four-peg cut identities on the stage scale. The upper directions
follow from the endpoint and maximum alone. The converse directions use
the lower part of the recurrence to propagate witnesses to later stages.
-/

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

theorem above_four (k r a b : Nat) : above 4 k r a b ↔
    (a * 2^k) ^ (k+1) * 2^r < (b * Nat.log2 (fourCount k r)) ^ (k+1) := by
  unfold above fourCount
  rw [start_four, width_four, copies_four, Nat.mul_one]

/-- Dropping the factor 2^r and replacing the integer logarithm by the
count gives a strict lower bound for the count at the same offset. -/
private theorem fourCount_exceeds {k r a b c d : Nat} (hb : 0 < b)
    (hc : a*d < b*c) (h : above 4 k r c d) :
    2^(a * 2^k) < fourCount k r ^ b := by
  have hlog : c * 2^k < d * Nat.log2 (fourCount k r) := by
    apply Nat.lt_of_not_ge
    intro hle
    exact Nat.not_le_of_lt ((above_four k r c d).mp h)
      (Nat.le_trans (Nat.pow_le_pow_left hle (k+1))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
  have hn : fourCount k r ≠ 0 := by
    intro hz
    rw [hz, Nat.log2_zero, Nat.mul_zero] at hlog
    exact Nat.not_lt_zero _ hlog
  have hexp : a * 2^k < Nat.log2 (fourCount k r) * b := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      a * 2^k * d = a * d * 2^k := Nat.mul_right_comm _ _ _
      _ < b * c * 2^k := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide))
      _ = b * (c * 2^k) := Nat.mul_assoc _ _ _
      _ < b * (d * Nat.log2 (fourCount k r)) := Nat.mul_lt_mul_of_pos_left hlog hb
      _ = Nat.log2 (fourCount k r) * b * d := by
        rw [← Nat.mul_assoc, Nat.mul_comm (b*d), Nat.mul_assoc]
  apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hexp)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le hn) b

/-- A lower bound that eventually holds at every offset holds at offset zero. -/
theorem four_liminf_upper {a b : Nat} (hb : 0 < b) (h : liminfAbove 4 a b) :
    constantAbove fourLeft a b := by
  obtain ⟨c, d, _, hc, K, hK⟩ := h
  exact ⟨max 42 K, Nat.le_max_left _ _, fourCount_exceeds hb hc
    (hK _ (Nat.le_max_right _ _) 0 (Nat.zero_le _))⟩

/-- A lower bound exceeded in arbitrarily late stages is exceeded by a stage maximum. -/
theorem four_limsup_upper {a b : Nat} (hb : 0 < b) (h : limsupAbove 4 a b) :
    constantAbove fourMax a b := by
  obtain ⟨c, d, _, hc, hw⟩ := h
  obtain ⟨k, hk, r, hr, hkr⟩ := hw 42
  rw [width_four] at hr
  exact ⟨k, hk, Nat.lt_of_lt_of_le (fourCount_exceeds hb hc hkr)
    (Nat.pow_le_pow_left (fourCount_le_max k r hr) b)⟩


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

/-- Transfer a lower bound c/d on x/2^k to the strict cut a/b after
accounting for the offset factor 2^(r/(k+1)). -/
theorem scaled_above {a b c d k r x : Nat} (hd : 0 < d)
    (hs : (a*d)^(k+1) * 2^r < (b*c)^(k+1)) (hx : c * 2^k ≤ d * x) :
    (a*2^k)^(k+1) * 2^r < (b*x)^(k+1) := by
  apply (Nat.mul_lt_mul_right (Nat.pow_pos (n := k+1) hd)).mp
  calc
    (a*2^k)^(k+1) * 2^r * d^(k+1) = (a*d)^(k+1) * 2^r * (2^k)^(k+1) := by
      rw [Nat.mul_right_comm _ (2^r), ← Nat.mul_pow, Nat.mul_right_comm a (2^k) d,
          Nat.mul_pow (a*d), Nat.mul_right_comm]
    _ < (b*c)^(k+1) * (2^k)^(k+1) :=
      Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ ≤ (b*x)^(k+1) * d^(k+1) := by
      rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_assoc b c, Nat.mul_assoc b x, Nat.mul_comm x d]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left b hx) _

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
theorem four_margin {j i a b : Nat} (step : ∀ m, 42 ≤ m → FourLower m)
    (hj : 42 ≤ j) (hi : i ≤ j+1) (hb : 0 < b)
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
  have hp := fourCount_propagates step hj hjk hi hl hr
  calc
    c * 2^k = 2^j * (c * 2^(k-j)) := by
      rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le hjk]
    _ ≤ 2^j * (d * Nat.log2 (fourCount k r)) :=
      Nat.mul_le_mul_left _ (log_after_power hd hs bound hp)
    _ = d * 2^j * Nat.log2 (fourCount k r) := by ac_rfl

/-- Choose a rational strictly above a/b, below c/d, and below e/(2f).
The common denominator leaves space for both endpoint estimates. -/
private theorem common_margin {a b c d e f : Nat} (hb : 0 < b)
    (left : a*d < b*c) (right : 2*a*f < b*e) :
    ∃ u v : Nat, 0 < v ∧ a*v < b*u ∧ u*d < v*c ∧ 2*u*f < v*e := by
  let t := d + 2*f + 1
  have hdt : d < t := by unfold t; omega
  have hft : 2*f < t := by unfold t; omega
  have h₁ := Nat.mul_le_mul_right t left
  have h₂ := Nat.mul_le_mul_right t right
  refine ⟨a*t+1, b*t, Nat.mul_pos hb (by omega), ?_, ?_, ?_⟩ <;> grind

/-- Propagate a witness for the stage maximum at a fixed offset.
Its normalization approaches the normalization at offset zero. -/
theorem four_limsup_lower (step : ∀ m, 42 ≤ m → FourLower m)
    {a b : Nat} (hb : 0 < b) (h : constantAbove fourMax a b) :
    limsupAbove 4 a b := by
  obtain ⟨j, hj, hmax⟩ := h
  obtain ⟨i, hi, he⟩ := fourMax_attained j
  rw [he] at hmax
  obtain ⟨c, d, K, hd, hc, bound⟩ := four_margin step hj hi hb hmax
  have hmid : (a+c)*d < (b+d)*c := by grind
  obtain ⟨J, hJ⟩ := root_slack hmid i
  refine ⟨a+c, b+d, by omega, by grind, ?_⟩
  intro N
  let k := N + K + J + j
  have hk : N ≤ k ∧ K ≤ k ∧ J ≤ k ∧ j ≤ k := by unfold k; omega
  refine ⟨k, hk.1, i, by rw [width_four]; omega, (above_four ..).mpr ?_⟩
  exact scaled_above hd (hJ k (by omega)) (bound k (by omega) i (by omega) (by omega))

/-- Near the left endpoint propagate its own witness. On the rest of the
stage propagate the previous right endpoint, which carries twice the
logarithm after normalization. This covers the factor 2^(r/(k+1)). -/
theorem four_liminf_lower (step : ∀ m, 42 ≤ m → FourLower m)
    {a b : Nat} (hb : 0 < b) (h : constantAbove fourLeft a b) :
    liminfAbove 4 a b := by
  obtain ⟨j, hj, hleft⟩ := h
  have hrgt : 2^((2*a)*2^j) < fourCount j (j+1)^b := by
    have hs : fourLeft j ^ 2 ≤ fourLeft (j+1) :=
      step j hj 0 (Nat.zero_le _) 0 (Nat.zero_le _) (Or.inl rfl)
    have he : fourCount j (j+1) = fourLeft (j+1) := by
      simp only [fourLeft, fourCount, triangle_succ, Nat.add_zero]
    rw [he, Nat.mul_assoc, Nat.mul_comm 2 (a * 2^j), Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hleft (by decide : 2 ≠ 0))
      (by rw [← Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]; exact Nat.pow_le_pow_left hs _)
  obtain ⟨c, d, K, hd, hc, lower⟩ := four_margin (i := 0) step hj (by omega) hb hleft
  obtain ⟨e, f, L, hf, he, upper⟩ := four_margin step hj (Nat.le_refl _) hb hrgt
  obtain ⟨u, v, hv, hu, hu₁, hu₂⟩ := common_margin hb hc he
  obtain ⟨J, hJ⟩ := root_slack hu₁ (j+1)
  refine ⟨u, v, hv, hu, J + K + L + 2*j + 1, ?_⟩
  intro k hk r hr
  rw [width_four] at hr
  apply (above_four ..).mpr
  by_cases hrs : r ≤ j+1
  · apply scaled_above hd _ (lower k (by omega) r (by omega) (by omega))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hrs))
      (hJ k (by omega))
  · apply scaled_above hf _ (upper k (by omega) r (by omega) (by omega))
    have hmul : u*f*2 < v*e := by grind
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
      (by rw [← Nat.mul_pow]; exact Nat.pow_lt_pow_left hmul (by omega))

/-- The two rational cuts in SharpAsymptotics for four pegs. Only the
lower bound from concatenation is assumed. The numerical bit lengths are unnecessary. -/
theorem four_sharp_asymptotics (step : ∀ m, 42 ≤ m → FourLower m)
    (a b : Nat) (hb : 0 < b) :
    (liminfAbove 4 a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove 4 a b ↔ constantAbove fourMax a b) :=
  ⟨⟨four_liminf_upper hb, four_liminf_lower step hb⟩,
   ⟨four_limsup_upper hb, four_limsup_lower step hb⟩⟩

end Hanoi
end
