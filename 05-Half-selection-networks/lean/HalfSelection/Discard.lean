module

public import HalfSelection.Schedule

/-!
# Cost of the wires set aside

A stage on `m` wires leaves one incomplete block and `b` wires from each
complete block. The estimate includes the cost paid on those wires before
the stage. The factor `t * (t + 1)` makes this cost summable over stages.
-/

@[expose] public section
namespace HalfSelection

variable {N m t j b : ℕ}

private theorem tail_pow (hj : 2 * t ≤ j) :
    11 ^ j * 2 ^ t ≤ 2 ^ (4*j) := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_mul, pow_add, pow_add, pow_mul, pow_mul, mul_right_comm, ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

set_option exponentiation.threshold 1024 in
private theorem seven_pow (ht : 1024 ≤ t) : 2 ^ 27 * t ^ 7 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    change 2 ^ 27 * ((2 : ℕ) ^ 10) ^ 7 ≤ 2 ^ 1024
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ i hi ih =>
    have h : (i+1) ^ 7 ≤ 2 * i ^ 7 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10 ^ 7)
      calc
        _ = (10 * (i+1)) ^ 7 := (mul_pow ..).symm
        _ ≤ (11 * i) ^ 7 := Nat.pow_le_pow_left (by omega) _
        _ = 11 ^ 7 * i ^ 7 := mul_pow ..
        _ ≤ 10 ^ 7 * (2 * i ^ 7) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
    calc
      _ ≤ 2 ^ 27 * (2 * i ^ 7) := Nat.mul_le_mul_left _ h
      _ = 2 ^ 27 * i ^ 7 * 2 := by ring
      _ ≤ 2 ^ i * 2 := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (i+1) := (pow_succ ..).symm

private theorem discard_factor (hs : Step t j) :
    (4*j+3) * (level t+j+1) * (t*(t+1)) ≤ 2 ^ t := by
  have ht := hs.large
  have hj := hs.range.2
  have h₂ : t ≤ t ^ 2 := by nlinarith
  have h₃ : t ^ 2 ≤ t ^ 3 := by nlinarith
  have ha : 4*j+3 ≤ 2 ^ 14 * t ^ 2 := by omega
  have hb : level t+j+1 ≤ 2 ^ 12 * t ^ 3 := by unfold level; omega
  have hc : t*(t+1) ≤ 2 * t ^ 2 := by nlinarith
  refine (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans ?_
  exact le_trans (le_of_eq (by ring)) (seven_pow ht)

private theorem discard_size (hs : Step t j) (hn : 2 ^ (level t) ≤ N)
    (hm : m ≤ N) (hb : b * 2 ^ t ≤ 11 ^ j * 2 ^ t + 2 ^ (4*j) * (4*j+1)) :
    (m - (m / 2 ^ (4*j)) * (2 ^ (4*j)-b)) * 2 ^ t ≤ N * (4*j+3) := by
  have ht := hs.large
  obtain ⟨hl, hu⟩ := hs.range
  have h₂ : t ≤ t ^ 2 := by nlinarith
  have h₃ : 4*j + t ≤ level t := by
    unfold level
    nlinarith [Nat.mul_le_mul_right (t^2) ht]
  let B := 2 ^ (4*j)
  let P := m / B
  have hB : B * 2 ^ t ≤ N := by
    unfold B
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) h₃).trans hn
  have hP : P * B ≤ N := (Nat.div_mul_le_self m B).trans hm
  have htail : b * 2 ^ t ≤ B * (4*j+2) := by
    refine hb.trans ((Nat.add_le_add_right (tail_pow (by omega : 2*t ≤ j)) _).trans_eq ?_)
    unfold B
    ring
  have hrem : m - P * (B-b) ≤ B + P*b := by
    have hr := Nat.mod_lt m (show 0 < B from Nat.two_pow_pos _)
    have hdiv : m % B + P * B = m := by rw [Nat.mul_comm P]; exact Nat.mod_add_div m B
    rw [Nat.mul_sub]
    omega
  calc
    _ ≤ (B + P * b) * 2 ^ t := Nat.mul_le_mul_right _ hrem
    _ = B * 2 ^ t + P * (b * 2 ^ t) := by ring
    _ ≤ N + P * (B * (4*j+2)) := Nat.add_le_add hB (Nat.mul_le_mul_left _ htail)
    _ = N + P * B * (4*j+2) := by ring
    _ ≤ N + N * (4*j+2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hP) _
    _ = N * (4*j+3) := by ring

/-- The loss from a step pays for the earlier work on the wires being set
aside as well as for the step itself. -/
theorem discard_bound {N m t j b : ℕ} (hs : Step t j) (hn : 2^(level t) ≤ N)
    (hm : m ≤ N) (hb : b * 2^t ≤ 11^j*2^t + 2^(4*j) * (4*j+1)) :
    (m - (m / 2^(4*j)) * (2^(4*j)-b)) * (level t+j+1) * (t*(t+1)) ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos t)
  let loss := m - (m / 2^(4*j)) * (2^(4*j)-b)
  calc
    _ = loss * 2^t * (level t+j+1) * (t*(t+1)) := by unfold loss; ring
    _ ≤ N * (4*j+3) * (level t+j+1) * (t*(t+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (discard_size hs hn hm hb))
    _ = N * ((4*j+3) * (level t+j+1) * (t*(t+1))) := by ring
    _ ≤ N * 2^t := Nat.mul_le_mul_left _ (discard_factor hs)

end HalfSelection
