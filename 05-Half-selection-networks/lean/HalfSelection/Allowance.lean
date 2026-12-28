module

public import HalfSelection.Schedule

/-! The allowances are slightly below the pure power-of-two thresholds.
The factors t/(t+1) telescope, so allowing for the loss in expansion
never costs an extra stage. -/
@[expose] public section
namespace HalfSelection
variable {t j N P D : ℕ}

lemma cap_le (N t x : ℕ) : cap N t x * 2^x ≤ N := by
  have h := Nat.div_mul_le_self (N*t) ((t+1)*2^x)
  apply Nat.le_of_mul_le_mul_right (c := t+1) _ (by omega)
  unfold cap
  rw [mul_assoc, mul_comm (2^x)]
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

lemma cap_end {x : ℕ} (hlt : N < 2^x) : cap N t x = 0 := by
  have h := cap_le N t x
  by_contra! hn
  have h1 := Nat.mul_le_mul_right (2^x) (show 1 ≤ cap N t x by omega)
  rw [one_mul] at h1
  omega

lemma cap_gap (N t x j : ℕ) :
    cap N t x * (t+1)^2 ≤
      (cap N (t+1) (x+j) + 1) * 2^j * (t*(t+2)) := by
  have ha : cap N t x * ((t+1)*2^x) ≤ N*t := Nat.div_mul_le_self _ _
  have hb : N*(t+1) < (t+1+1)*2^(x+j) * (cap N (t+1) (x+j)+1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  rw [pow_add] at hb
  apply Nat.le_of_mul_le_mul_right (c := 2^x) _ (by positivity)
  calc
    _ = cap N t x * ((t+1)*2^x) * (t+1) := by ring
    _ ≤ N*t*(t+1) := Nat.mul_le_mul_right _ ha
    _ = N*(t+1)*t := by ring
    _ ≤ _ := (Nat.mul_le_mul_right t hb.le).trans (le_of_eq (by ring))

lemma packet_sparse (ht : 1024 ≤ t) (hm : N ≤ 2*(P*D))
    (hd : D ≤ 2^(8192*t^2)) : cap N t (level t) * 2^(32*t^3) ≤ P := by
  apply Nat.le_of_mul_le_mul_right (c := 2^(1+8192*t^2)) _ (by positivity)
  calc
    _ = cap N t (level t) * 2^(32*t^3 + (1+8192*t^2)) := by rw [mul_assoc, ← pow_add]
    _ ≤ cap N t (level t) * 2^(level t) := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      unfold level
      nlinarith [Nat.mul_le_mul_right (t^2) ht]
    _ ≤ N := cap_le _ _ _
    _ ≤ 2*(P*D) := hm
    _ ≤ _ := by rw [pow_add, pow_one]; nlinarith [Nat.mul_le_mul_left P hd]

end HalfSelection
