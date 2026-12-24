module
public import Hanoi.StageSize

/-!
The stage increments of the minimum length determine the cost of every
Pascal split. The argument includes splits using three pegs in the middle.
-/

@[expose] public section
namespace Hanoi

/-- The explicit length formula in terms of constant increments on each stage. -/
def LengthFormula (T : Nat → Nat → Nat) : Prop :=
  ∀ p, 3 ≤ p → T p 0 = 0 ∧ T p 1 = 1 ∧ ∀ k r, r ≤ width p k →
    T p (start p k + r) = T p (start p k) + r*2^k

private theorem binom_above {n r : Nat} (h : n < r) : binom n r = 0 := by
  induction n generalizing r with
  | zero => cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [binom, ih (by omega), ih (by omega)]

private theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom_above (Nat.lt_succ_self _), Nat.add_zero]

theorem start_zero {p : Nat} (hp : 3 ≤ p) : start p 0 = 0 :=
  binom_above (by omega)

theorem start_one {p : Nat} (hp : 3 ≤ p) : start p 1 = 1 := by
  unfold start
  rw [show 1+p-3 = p-2 by omega, binom_diag]

theorem start_succ {p : Nat} (hp : 3 ≤ p) (k : Nat) :
    start p (k+1) = start p k + width p k := by
  unfold start width
  rw [show k+1+p-3 = (k+p-3)+1 by omega, show p-2 = (p-3)+1 by omega,
    binom, Nat.add_comm]

theorem start_add {p : Nat} (hp : 3 ≤ p) (k : Nat) :
    start (p+1) (k+1) = start (p+1) k + start p (k+1) := by
  rw [start_succ (Nat.le_succ_of_le hp)]
  unfold width start
  rw [show k+(p+1)-3 = k+1+p-3 by omega, show p+1-3 = p-2 by omega]

/-- Given the split at the left endpoints, each offset unit on either side
adds the same cost. A unit in the earlier stage is counted twice. -/
private theorem length_shift {T : Nat → Nat → Nat} (formula : LengthFormula T)
    {p k i j : Nat} (hp : 3 ≤ p) (hi : i ≤ width (p+1) k) (hj : j ≤ width p (k+1))
    (base : T (p+1) (start (p+1) (k+1)) =
      T (p+1) (start (p+1) k) + T p (start p (k+1)) + T (p+1) (start (p+1) k)) :
    T (p+1) (start (p+1) (k+1) + (i+j)) =
      T (p+1) (start (p+1) k + i) + T p (start p (k+1) + j) +
        T (p+1) (start (p+1) k + i) := by
  have hr : i+j ≤ width (p+1) (k+1) := by
    rw [width_add hp]
    exact Nat.add_le_add hi hj
  have inc := (formula (p+1) (Nat.le_succ_of_le hp)).2.2
  rw [inc _ _ hr, inc _ _ hi, (formula p hp).2.2 _ _ hj, base,
    Nat.add_mul i j, Nat.pow_succ, ← Nat.mul_assoc i]
  omega

/-- The right endpoint of a split at stage k supplies the next left endpoint. -/
theorem length_split {T : Nat → Nat → Nat} (formula : LengthFormula T) {p k i j : Nat}
    (hp : 3 ≤ p) (hi : i ≤ width (p+1) k) (hj : j ≤ width p (k+1)) :
    T (p+1) (start (p+1) (k+1) + (i+j)) =
      T (p+1) (start (p+1) k + i) + T p (start p (k+1) + j) +
        T (p+1) (start (p+1) k + i) := by
  have hp' := Nat.le_succ_of_le hp
  induction k generalizing i j with
  | zero =>
    apply length_shift formula hp hi hj
    rw [start_one hp', start_zero hp', start_one hp, (formula _ hp').1,
      (formula _ hp').2.1, (formula _ hp).2.1]
  | succ k ih =>
    apply length_shift formula hp hi hj
    have endpoint := ih (Nat.le_refl (width (p+1) k)) (Nat.le_refl (width p (k+1)))
    rw [← width_add hp, ← start_succ hp', ← start_succ hp', ← start_succ hp] at endpoint
    exact endpoint

end Hanoi
end
