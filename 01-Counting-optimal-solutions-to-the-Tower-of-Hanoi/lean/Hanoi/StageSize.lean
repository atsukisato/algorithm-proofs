module
public import Hanoi.Asymptotics

/-!
The number of four-peg arrays in a stage and their total capacity.
Pascal's identity gives both recurrences. Counting a distinguished element
of a subset gives the exact ratio of width to number of copies.
-/

@[expose] public section
namespace Hanoi

private theorem size_add {p d : Nat} (hp : d ≤ p) (k : Nat) :
    binom (k+1+(p+1)-d) (p+1-d) =
      binom (k+(p+1)-d) (p+1-d) + binom (k+1+p-d) (p-d) := by
  rw [show k+1+(p+1)-d = (k+(p+1)-d)+1 by omega,
      show p+1-d = (p-d)+1 by omega, show k+1+p-d = k+(p+1)-d by omega,
      binom, Nat.add_comm]

theorem copies_add {p : Nat} (hp : 4 ≤ p) (k : Nat) :
    copies (p+1) (k+1) = copies (p+1) k + copies p (k+1) :=
  size_add hp k

theorem width_add {p : Nat} (hp : 3 ≤ p) (k : Nat) :
    width (p+1) (k+1) = width (p+1) k + width p (k+1) :=
  size_add hp k

private theorem binom_pos (k d : Nat) : 0 < binom (k+d) d := by
  induction d with
  | zero => simp [binom]
  | succ d ih =>
    rw [← Nat.add_assoc, binom]
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

theorem copies_pos {p : Nat} (hp : 4 ≤ p) (k : Nat) : 0 < copies p k := by
  unfold copies
  rw [show k+p-4 = k+(p-4) by omega]
  exact binom_pos _ _

/-- Above four pegs the number of copies grows at least linearly. -/
theorem copies_large {p : Nat} (hp : 4 ≤ p) (k : Nat) : k+1 ≤ copies (p+1) k := by
  induction k with
  | zero => exact copies_pos (by omega) 0
  | succ k ih =>
    rw [copies_add hp]
    exact Nat.add_le_add ih (copies_pos hp (k+1))

private theorem binom_marked (n r : Nat) :
    (r+1) * binom (n+1) (r+1) = (n+1) * binom n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [binom]
  | succ n ih =>
    cases r with
    | zero =>
      have h := ih 0
      simp only [binom, Nat.mul_one] at h ⊢
      omega
    | succ r =>
      rw [binom, Nat.mul_add, Nat.succ_mul (r+1) (binom (n+1) (r+1)),
        ih, ih, binom]
      grind

theorem width_mul {p : Nat} (hp : 4 ≤ p) (k : Nat) :
    (p-3) * width p k = (k+p-3) * copies p k := by
  unfold width copies
  rw [show p-3 = (p-4)+1 by omega, show k+p-3 = (k+p-4)+1 by omega]
  exact binom_marked _ _

/-- The average capacity eventually dominates each fixed integer. -/
theorem width_large {p : Nat} (hp : 4 ≤ p) (m : Nat) :
    ∃ K, ∀ k, K ≤ k → m * copies p k ≤ width p k := by
  refine ⟨(p-3)*m, ?_⟩
  intro k hk
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p-3)
  rw [width_mul hp, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Hanoi
end
