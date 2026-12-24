module
public import Hanoi.Embedding
public import Hanoi.FourLimits

/-!
The four-peg lower bound uses the optimality of each allowed split.
The lower estimate applies from the very first stage.
-/

@[expose] public section
namespace Hanoi

/-- The relevant part of the Frame–Stewart length formula in Section 1.
For each allowed split the sum of the three minimum lengths is optimal. -/
def FourOptimalLengths : Prop :=
  ∀ k, 1 ≤ k → ∀ n m, FourSplit k n m → ∃ i j,
    shortest 4 m i ∧ shortest 3 (n-m) j ∧ shortest 4 n (i+j+i)

theorem split_lower_of_lengths (lengths : FourOptimalLengths) {k n m : Nat}
    (hk : 1 ≤ k) (hm : FourSplit k n m) :
    P 4 m ^ 2 * P 3 (n-m) ≤ P 4 n := by
  obtain ⟨i,j,hi,hj,h⟩ := lengths k hk n m hm
  have hmn : m ≤ n := by rcases hm.2.2 with h₁ | h₂ <;> omega
  have he := Nat.add_sub_of_le hmn
  have h' : shortest 4 (m+(n-m)) (i+j+i) := he.symm ▸ h
  simpa only [he] using four_ge_split hi hj h'

theorem fourLower_of_lengths (lengths : FourOptimalLengths)
    (j : Nat) : FourLower j := by
  intro r _ q hq he
  have hm := (fourSplit_iff j r (triangle j + q)).mpr ⟨q,hq,he,rfl⟩
  have hl := split_lower_of_lengths lengths (by omega) hm
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (P_pos 3 _ (by decide))) hl

end Hanoi
end
