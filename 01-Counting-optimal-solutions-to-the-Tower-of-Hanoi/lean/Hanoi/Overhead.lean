module
public import Hanoi.Stage
public import Hanoi.Positive

/-!
From the four-peg split bounds to the uniform cubic error.

The counting estimates remain conditional. The proofs below remove the split
index conversion, the tower-length bound, and the integer overhead estimate
from the assumptions needed for the stage and constant enclosures.
-/

@[expose] public section
namespace Hanoi

theorem triangle_succ (j : Nat) : triangle (j+1) = triangle j + (j+1) := by
  unfold triangle
  rw [show (j+1) * (j+1+1) = j * (j+1) + 2 * (j+1) by grind]
  omega

/-- T is zero for the empty tower and bounded by every plan that parks u disks,
uses three pegs to move b further disks, and restores the parked tower. -/
def ParkBound (T : Nat → Nat) : Prop :=
  T 0 = 0 ∧ ∀ u b, 0 < b → T (u+b) + 1 ≤ 2 * T u + 2^b

/-- A feasible split already suffices. This bound does not require a lower bound
on the optimal move count or the classification of all minimizing splits. -/
theorem parkBound_length {T : Nat → Nat} (h : ParkBound T) {k : Nat} (hk : 1 ≤ k)
    {m : Nat} (hm : m ≤ triangle k) : T m + 1 ≤ k * 2^k := by
  induction hk generalizing m with
  | refl =>
    have hm1 : m ≤ 1 := hm
    rcases Nat.le_or_eq_of_le_succ hm1 with h0 | h1
    · rw [show m = 0 by omega, h.1]
      decide
    · rw [h1]
      simpa [h.1] using h.2 0 1 (by decide)
  | @step i hi ih =>
    rw [triangle_succ] at hm
    by_cases hmi : m ≤ triangle i
    · exact Nat.le_trans (ih hmi)
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    · let b := m - triangle i
      have hb : 0 < b := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hmi)
      have hb' : b ≤ i+1 := by unfold b; omega
      have ht := h.2 (triangle i) b hb
      rw [show triangle i + b = m by unfold b; omega] at ht
      have hu : T (triangle i) ≤ i * 2^i := Nat.le_trans (Nat.le_succ _) (ih (Nat.le_refl _))
      calc
        T m + 1 ≤ 2 * T (triangle i) + 2^b := ht
        _ ≤ 2 * (i * 2^i) + 2^(i+1) := Nat.add_le_add (Nat.mul_le_mul_left _ hu)
          (Nat.pow_le_pow_right (by decide) hb')
        _ = (i+1) * 2^(i+1) := by rw [Nat.pow_succ]; grind

/-- The exponent 2+4km fits in 4k³ over the full range of split sizes. -/
theorem interleaving_exponent {k m : Nat} (hk : 4 ≤ k) (hm : m ≤ triangle k) :
    2 + 4*k*m ≤ 4*k^3 := by
  have hm2 : 2*m ≤ k * (k+1) := by unfold triangle at hm; omega
  have hmul := Nat.mul_le_mul_left (2*k) hm2
  have hpoly : 4*k*m ≤ 2*k^3 + 2*k^2 := by
    calc
      4*k*m = (2*k) * (2*m) := by grind
      _ ≤ (2*k) * (k*(k+1)) := hmul
      _ = 2*k^3 + 2*k^2 := by grind
  have hk2 : 16 ≤ k^2 := by simpa [Nat.pow_succ] using Nat.mul_le_mul hk hk
  have hk3 : 4*k^2 ≤ k^3 := by
    rw [Nat.pow_succ k 2, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ hk
  omega

private theorem stage_two_pow (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    omega

/-- Four choices of split and parking peg, with two independent insertion
records of length m, contribute at most 4k³ bits. -/
theorem interleaving_overhead {k m t : Nat} (hk : 4 ≤ k) (hm : m ≤ triangle k)
    (ht : t + 1 ≤ k * 2^k) (x : Nat) :
    4 * (x * (t+1)^m)^2 ≤ 2^(4*k^3) * x^2 := by
  have h : t+1 ≤ 2^(2*k) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.le_trans ht (Nat.mul_le_mul_right _ (stage_two_pow k))
  calc
    4 * (x * (t+1)^m)^2 ≤ 4 * (x * (2^(2*k))^m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h m)) 2)
    _ = 2^(2 + 4*k*m) * x^2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul 2 (2*k) m, ← Nat.pow_mul 2 (2*k*m) 2,
          Nat.pow_add 2 2, show 2^2 = 4 by decide, show 2*k*m*2 = 4*k*m by grind,
          Nat.mul_comm (x^2), ← Nat.mul_assoc]
    _ ≤ 2^(4*k^3) * x^2 := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (interleaving_exponent hk hm))

/-- In the four-peg specialization of the split formula the smaller tower
ranges between consecutive triangular numbers. The other tower has k or k+1 disks. -/
def FourSplit (k n m : Nat) : Prop :=
  triangle (k-1) ≤ m ∧ m ≤ triangle k ∧ (n = m+k ∨ n = m+(k+1))

/-- The admissible offsets in one stage and the admissible disk counts in
the previous stage describe the same splits, including both endpoints. -/
theorem fourSplit_iff (j r m : Nat) :
    FourSplit (j+1) (triangle (j+1) + r) m ↔
      ∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧ m = triangle j + q := by
  unfold FourSplit
  rw [Nat.add_sub_cancel, triangle_succ]
  constructor
  · intro h
    exact ⟨m - triangle j, by omega, by omega, by omega⟩
  · rintro ⟨q,hq,hr,hm⟩
    omega

/-- Remaining counting inputs for one stage k. The lower bound uses
concatenation for every split. The upper bound uses the largest of the
interleaving bounds, expressed by an attaining split. -/
def FourSplitBounds (T : Nat → Nat) (k : Nat) : Prop :=
  ∀ n, triangle k ≤ n → n ≤ triangle (k+1) →
    (∀ m, FourSplit k n m → P 4 m ^ 2 * P 3 (n-m) ≤ P 4 n) ∧
    (∃ m, FourSplit k n m ∧ P 4 n ≤ 4 * (P 4 m * (T m+1)^m)^2)

theorem fourStep_of_splitBounds {T : Nat → Nat} (ht : ParkBound T) {j : Nat}
    (hj : 4 ≤ j+1) (hs : FourSplitBounds T (j+1)) : FourStep j := by
  intro r hr
  have hstage : triangle (j+1) + r ≤ triangle (j+1+1) := by
    rw [triangle_succ (j+1)]
    omega
  obtain ⟨hl, m, hsplit, hu⟩ := hs _ (Nat.le_add_right _ _) hstage
  constructor
  · intro q hq hqr
    have ha := hl (triangle j + q) ((fourSplit_iff j r _).mpr ⟨q,hq,hqr,rfl⟩)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (P_pos 3 _ (by decide))) ha
  · obtain ⟨q,hq,hqr,he⟩ := (fourSplit_iff j r m).mp hsplit
    have hm := hsplit.2.1
    have hlen := parkBound_length ht (k := j+1) (by omega) hm
    refine ⟨q,hq,hqr,?_⟩
    have bound := Nat.le_trans hu (interleaving_overhead hj hm hlen (P 4 m))
    rw [he] at bound
    exact bound

theorem four_stage_enclosures_of_splits {T : Nat → Nat} (ht : ParkBound T)
    (hs : ∀ k, 43 ≤ k → FourSplitBounds T k)
    (bits : FourBits 4169821264014 10122118733640) (k : Nat) (hk : 42 ≤ k) :
    StageEnclosure (10^9) 948107586 948107665 k (fourLeft k) ∧
    StageEnclosure (10^9) 2301503339 2301503418 k (fourMax k) :=
  four_stage_enclosures
    (fun j hj => fourStep_of_splitBounds ht (by omega) (hs (j+1) (by omega))) bits k hk

end Hanoi
end
