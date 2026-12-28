module

public import HalfSelection.Allowance

/-! Cost accounting. At time t charge each active wire for all levels already
passed. The extra allowance N/t pays for those that are later set aside. -/
@[expose] public section
namespace HalfSelection

def Wide (N t m : ℕ) := N*(t+2) ≤ 2*m*t

variable {N t m a j x k s : ℕ}

lemma Wide.half (hw : Wide N t m) (ht : 0 < t) : N ≤ 2*m := by
  exact Nat.le_of_mul_le_mul_right (le_trans (Nat.mul_le_mul_left N (show t ≤ t+2 by omega)) hw) ht

lemma Wide.start (N : ℕ) (ht : 2 ≤ t) : Wide N t N := by
  unfold Wide
  nlinarith

lemma Wide.next (hw : Wide N t m) (ht : 0 < t) (ha : a ≤ m)
    (hr : (m-a)*(x+j+1)*(t*(t+1)) ≤ N) : Wide N (t+1) a := by
  have h' : (m-a)*(t*(t+1)) ≤ N :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))) hr
  apply Nat.le_of_mul_le_mul_right (c := t) _ ht
  unfold Wide at *
  have e : (m-a)*(t*(t+1)) + a*(t*(t+1)) = m*(t*(t+1)) := by
    rw [← add_mul, Nat.sub_add_cancel ha]
  nlinarith only [h', e, Nat.mul_le_mul_right (t+1) hw]

lemma pay_drop (ht : 0 < t) (hr : (m-a)*(x+j+1)*(t*(t+1)) ≤ N) :
    (m-a)*(x+j) + N/(t+1) ≤ N/t := by
  apply (Nat.le_div_iff_mul_le ht).mpr
  apply Nat.le_of_mul_le_mul_right (c := t+1) _ (by omega)
  have hx := Nat.mul_le_mul_right (t*(t+1)) (Nat.mul_le_mul_left (m-a)
    (show x+j ≤ x+j+1 by omega))
  nlinarith only [hx.trans hr, Nat.mul_le_mul_right t (Nat.div_mul_le_self N (t+1))]

lemma pay_step {K : ℕ} (ht : 0 < t) (ha : a ≤ m)
    (hr : (m-a)*(x+j+1)*(t*(t+1)) ≤ N)
    (hp : s + a*(x+j) ≤ k*K + N/(t+1)) :
    m*j + s + m*x ≤ k*K + N/t := by
  have e : (m-a)*(x+j) + a*(x+j) = m*(x+j) := by
    rw [← add_mul, Nat.sub_add_cancel ha]
  linarith only [pay_drop ht hr, hp, e]

end HalfSelection
