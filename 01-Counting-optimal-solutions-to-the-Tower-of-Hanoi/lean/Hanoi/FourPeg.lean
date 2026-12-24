module
public import Hanoi.Embedding
public import Hanoi.FourLimits

/-!
The four-peg stage limits from optimal lengths. The only external input for
the two cut identities is that the indicated splits attain the minimum length.
The numerical enclosures additionally need an upper bound and the finite data.
-/

@[expose] public section
namespace Hanoi

/-- The relevant part of the Frame–Stewart length formula in Section 1.
For each allowed split the sum of the three minimum lengths is optimal. -/
def FourOptimalLengths : Prop :=
  ∀ k, 43 ≤ k → ∀ n m, FourSplit k n m → ∃ i j,
    shortest 4 m i ∧ shortest 3 (n-m) j ∧ shortest 4 n (i+j+i)

theorem split_lower_of_lengths (lengths : FourOptimalLengths) {k n m : Nat}
    (hk : 43 ≤ k) (hm : FourSplit k n m) :
    P 4 m ^ 2 * P 3 (n-m) ≤ P 4 n := by
  obtain ⟨i,j,hi,hj,h⟩ := lengths k hk n m hm
  have hmn : m ≤ n := by rcases hm.2.2 with h₁ | h₂ <;> omega
  have he := Nat.add_sub_of_le hmn
  have h' : shortest 4 (m+(n-m)) (i+j+i) := he.symm ▸ h
  simpa only [he] using four_ge_split hi hj h'

theorem fourLower_of_lengths (lengths : FourOptimalLengths)
    (j : Nat) (hj : 42 ≤ j) : FourLower j := by
  intro r _ q hq he
  have hm := (fourSplit_iff j r (triangle j + q)).mpr ⟨q,hq,he,rfl⟩
  have hl := split_lower_of_lengths lengths (by omega) hm
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (P_pos 3 _ (by decide))) hl

/-- Stage-scale liminf and limsup for p = 4. No count estimate or numerical
bit length is assumed. Both constants are given by their strict rational cuts. -/
theorem four_limits_of_lengths (lengths : FourOptimalLengths)
    (a b : Nat) (hb : 0 < b) :
    (liminfAbove 4 a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove 4 a b ↔ constantAbove fourMax a b) :=
  four_sharp_asymptotics (fourLower_of_lengths lengths) a b hb

/-- The upper estimate on the number of interleavings, Section 5. -/
def FourUpper (T : Nat → Nat) : Prop :=
  ∀ k, 43 ≤ k → ∀ n, triangle k ≤ n → n ≤ triangle (k+1) →
    ∃ m, FourSplit k n m ∧ P 4 n ≤ 4 * (P 4 m * (T m+1)^m)^2

theorem fourStep_of_lengths {T : Nat → Nat} (lengths : FourOptimalLengths)
    (park : ParkBound T) (upper : FourUpper T) (j : Nat) (hj : 42 ≤ j) :
    FourStep j := by
  apply fourStep_of_splitBounds park (by omega)
  intro n hl hh
  exact ⟨fun _ hm => split_lower_of_lengths lengths (by omega) hm,
    upper _ (by omega) n hl hh⟩

/-- Compare the two limiting cuts to explicit rational endpoints. The
strict lower tests reserve one unit in the ninth decimal place. -/
theorem four_limit_brackets {T : Nat → Nat} (lengths : FourOptimalLengths)
    (park : ParkBound T) (upper : FourUpper T)
    (bits : FourBits 4169821264014 10122118733640) :
    (liminfAbove 4 948107585 (10^9) ∧ ¬liminfAbove 4 948107665 (10^9)) ∧
    (limsupAbove 4 2301503338 (10^9) ∧ ¬limsupAbove 4 2301503418 (10^9)) := by
  have cuts := fun a => four_limits_of_lengths lengths a (10^9) (by decide)
  rw [(cuts _).1, (cuts _).1, (cuts _).2, (cuts _).2]
  exact constant_brackets (fourStep_of_lengths lengths park upper) bits

end Hanoi
end
