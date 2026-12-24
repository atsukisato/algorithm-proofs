module
public import Hanoi.Stage

/-!
Propagation from a four-peg stage to every reachable offset of a later stage.
Only the predecessor lower bounds in FourStep are needed for propagation.
The decimal enclosure also assumes the reported bit lengths at stage 42.
-/

@[expose] public section
namespace Hanoi

/-- Concatenating three shortest transfers gives a lower bound for each
allowed predecessor. No upper bound on interleavings is required. -/
def FourLower (j : Nat) : Prop :=
  ∀ r, r ≤ j+2 → ∀ q, q ≤ j+1 → (r = q ∨ r = q+1) →
    fourCount j q ^ 2 ≤ fourCount (j+1) r

theorem FourStep.lower {j : Nat} (h : FourStep j) : FourLower j :=
  fun r hr => (h r hr).1

/-- In each step an offset can stay fixed or increase by one. Every reachable
offset inherits at least the square of its predecessor's count. -/
theorem fourCount_propagates (step : ∀ m, 42 ≤ m → FourLower m)
    {j k i r : Nat} (hj : 42 ≤ j) (hjk : j ≤ k) (hi : i ≤ j+1)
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

/-- If both endpoint distances are at least j+1, the count inherits the
maximum of stage j regardless of where that maximum occurs. -/
theorem fourMax_interior (step : ∀ m, 42 ≤ m → FourStep m)
    {j k r : Nat} (hj : 42 ≤ j) (hjk : j ≤ k)
    (hl : j+1 ≤ r) (hr : j+1 ≤ k+1-r) :
    fourMax j ^ (2^(k-j)) ≤ fourCount k r := by
  obtain ⟨i, hi, he⟩ := fourMax_attained j
  rw [he]
  exact fourCount_propagates (fun m hm => (step m hm).lower) hj hjk hi (Nat.le_trans hi hl) (by omega)

private theorem scaled_lower {x k d lo scale : Nat} (hk : 42 ≤ k)
    (lower : (2^(d-1))^(2^(k-42)) ≤ x)
    (ends : lo * 2^42 ≤ (d-1) * scale) :
    2^(lo * 2^k) ≤ x^scale := by
  calc
    2^(lo * 2^k) = 2^(lo * 2^42 * 2^(k-42)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
    _ ≤ 2^((d-1) * scale * 2^(k-42)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends)
    _ = ((2^(d-1))^(2^(k-42)))^scale := by
      rw [Nat.mul_right_comm (d-1), Nat.pow_mul 2 _ scale, Nat.pow_mul]
    _ ≤ x^scale := Nat.pow_le_pow_left lower scale

/-- The reported lower bound at offset 22 of stage 42 propagates to all
offsets with left distance at least 22 and right distance at least 21.
The stage maximum gives the matching upper enclosure. -/
theorem four_interior_enclosure (step : ∀ m, 42 ≤ m → FourStep m)
    (bits : FourBits 4169821264014 10122118733640)
    {k r : Nat} (hl : 22 ≤ r) (hr : 21 ≤ k+1-r) :
    StageEnclosure (10^9) 2301503339 2301503418 k (fourCount k r) := by
  have hk : 42 ≤ k := by omega
  have hrk : r ≤ k+1 := by omega
  have prop := fourCount_propagates (fun m hm => (step m hm).lower)
    (Nat.le_refl 42) hk (by decide : 22 ≤ 42+1) hl (by omega)
  have lower := Nat.le_trans (Nat.pow_le_pow_left bits.2.1 _) prop
  have upper := (four_stage_enclosures step bits k hk).2.2
  have first := scaled_lower hk lower stage42_C_endpoints.1
  have second := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (fourCount_le_max k r hrk) (10^9)) upper
  exact ⟨first, second⟩

end Hanoi
end
