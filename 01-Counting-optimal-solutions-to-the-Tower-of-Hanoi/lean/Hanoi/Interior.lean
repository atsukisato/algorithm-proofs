module
public import Hanoi.Stage

/-!
Propagation of four-peg counts from any starting stage to every reachable offset.
-/

@[expose] public section
namespace Hanoi

/-- Concatenating three shortest transfers gives a lower bound for each
allowed predecessor. No upper bound on interleavings is required. -/
def FourLower (j : Nat) : Prop :=
  ∀ r, r ≤ j+2 → ∀ q, q ≤ j+1 → (r = q ∨ r = q+1) →
    fourCount j q ^ 2 ≤ fourCount (j+1) r

/-- In each step an offset can stay fixed or increase by one. Every reachable
offset inherits at least the square of its predecessor's count. -/
theorem fourCount_propagates {J : Nat} (step : ∀ m, J ≤ m → FourLower m)
    {j k i r : Nat} (hj : J ≤ j) (hjk : j ≤ k) (hi : i ≤ j+1)
    (hl : i ≤ r) (hr : r ≤ i + k - j) :
    fourCount j i ^ (2^(k-j)) ≤ fourCount k r := by
  induction hjk generalizing r with
  | refl =>
    have he : r = i := by omega
    rw [he, Nat.sub_self, Nat.pow_zero, Nat.pow_one]
    exact Nat.le_refl _
  | @step m hjm ih =>
    have pred : ∃ q, i ≤ q ∧ q ≤ i + m - j ∧ (r = q ∨ r = q+1) := by
      by_cases he : r = i
      · exact ⟨i, Nat.le_refl _, Nat.le_sub_of_add_le (Nat.add_le_add_left hjm i), Or.inl he⟩
      · exact ⟨r-1, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨q, hq, hq', he⟩ := pred
    have sq := step m (Nat.le_trans hj hjm) r (by omega) q (by omega) he
    rw [Nat.succ_sub hjm, Nat.pow_succ, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (ih hq hq') 2) sq

end Hanoi
end
