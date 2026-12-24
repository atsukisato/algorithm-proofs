module
public import Hanoi.Model
public import Hanoi.Tail
public import Hanoi.Enclosures

/-! Four-peg stage counts and conditional bounds from stage 42 onward.
The recurrence for individual offsets and the stage-42 bit lengths are inputs.
The integer conclusions do not require a real logarithm or an analytic limit. -/

@[expose] public section
namespace Hanoi

/-- The first disk count of stage j is the triangular number j(j+1)/2. -/
def triangle (j : Nat) : Nat := j * (j + 1) / 2

/-- The paper uses all j+2 offsets from zero through j+1, including both endpoints. -/
noncomputable def fourCount (j r : Nat) : Nat := P 4 (triangle j + r)

noncomputable def fourLeft (j : Nat) : Nat := fourCount j 0

/-- Maximum on the closed interval of offsets 0 through r. -/
def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r+1 => max (maxThrough f r) (f (r+1))

noncomputable def fourMax (j : Nat) : Nat := maxThrough (fourCount j) (j+1)

private theorem le_maxThrough (f : Nat → Nat) {r m : Nat} (h : r ≤ m) :
    f r ≤ maxThrough f m := by
  induction h with
  | refl =>
    cases r with
    | zero => exact Nat.le_refl _
    | succ r => exact Nat.le_max_right _ _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

private theorem maxThrough_attained (f : Nat → Nat) (m : Nat) :
    ∃ r, r ≤ m ∧ maxThrough f m = f r := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ m ih =>
    rw [maxThrough]
    rcases Nat.le_total (maxThrough f m) (f (m+1)) with h | h
    · exact ⟨m+1, Nat.le_refl _, Nat.max_eq_right h⟩
    · obtain ⟨r,hr,he⟩ := ih
      exact ⟨r, Nat.le_succ_of_le hr, (Nat.max_eq_left h).trans he⟩

theorem fourCount_le_max (j r : Nat) (hr : r ≤ j+1) : fourCount j r ≤ fourMax j :=
  le_maxThrough _ hr

theorem fourMax_attained (j : Nat) : ∃ r, r ≤ j+1 ∧ fourMax j = fourCount j r :=
  maxThrough_attained _ _

/-- One step of the four-peg counting estimate, derived from split bounds in Overhead.
Each available predecessor contributes its square as a lower bound.
One predecessor suffices for the upper bound with interleaving overhead. -/
def FourStep (j : Nat) : Prop :=
  ∀ r, r ≤ j+2 →
    (∀ q, q ≤ j+1 → (r = q ∨ r = q+1) → fourCount j q ^ 2 ≤ fourCount (j+1) r) ∧
    (∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧
      fourCount (j+1) r ≤ 2^(4 * (j+1)^3) * fourCount j q ^ 2)

theorem fourLeft_step (j : Nat) (h : FourStep j) :
    fourLeft j ^ 2 ≤ fourLeft (j+1) ∧
    fourLeft (j+1) ≤ 2^(4 * (j+1)^3) * fourLeft j ^ 2 := by
  obtain ⟨hl, q, _, hq, hu⟩ := h 0 (Nat.zero_le _)
  have he : q = 0 := by omega
  subst q
  exact ⟨hl 0 (Nat.zero_le _) (Or.inl rfl), hu⟩

theorem fourMax_step (j : Nat) (h : FourStep j) :
    fourMax j ^ 2 ≤ fourMax (j+1) ∧
    fourMax (j+1) ≤ 2^(4 * (j+1)^3) * fourMax j ^ 2 := by
  constructor
  · obtain ⟨r, hr, he⟩ := fourMax_attained j
    rw [he]
    have hr' := Nat.le_succ_of_le hr
    exact Nat.le_trans ((h r hr').1 r hr (Or.inl rfl)) (fourCount_le_max _ _ hr')
  · obtain ⟨r, hr, he⟩ := fourMax_attained (j+1)
    obtain ⟨q, hq, _, hu⟩ := (h r hr).2
    rw [he]
    exact Nat.le_trans hu
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fourCount_le_max _ _ hq) 2))

/-- The reported peak bit length is reached at offset 22, with an upper
bound on every offset. This does not require a unique maximizer. -/
def FourBits (dA dC : Nat) : Prop :=
  (2^(dA-1) ≤ fourCount 42 0 ∧ fourCount 42 0 < 2^dA) ∧
  2^(dC-1) ≤ fourCount 42 22 ∧ (∀ r, r ≤ 43 → fourCount 42 r < 2^dC)

theorem four_stage_bounds {dA dC : Nat} (step : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits dA dC) (k : Nat) (hk : 42 ≤ k) :
    (2^((dA-1) * 2^(k-42)) ≤ fourLeft k ∧
      fourLeft k < 2^((dA + stageTail 42) * 2^(k-42))) ∧
    (2^((dC-1) * 2^(k-42)) ≤ fourMax k ∧
      fourMax k < 2^((dC + stageTail 42) * 2^(k-42))) := by
  have hm : 2^(dC-1) ≤ fourMax 42 ∧ fourMax 42 < 2^dC := by
    refine ⟨Nat.le_trans bits.2.1 (fourCount_le_max 42 22 (by decide)), ?_⟩
    obtain ⟨r,hr,he⟩ := fourMax_attained 42
    rw [he]
    exact bits.2.2 r hr
  exact ⟨stage_bounds fourLeft 42 dA (fun j hj => fourLeft_step j (step j hj)) bits.1 k hk,
    stage_bounds fourMax 42 dC (fun j hj => fourMax_step j (step j hj)) hm k hk⟩

/-- Exact integer form of lo/scale ≤ log₂(x)/2^k < hi/scale for a positive count and scale. -/
def StageEnclosure (scale lo hi k x : Nat) : Prop :=
  2^(lo * 2^k) ≤ x^scale ∧ x^scale < 2^(hi * 2^k)

private theorem decimal_stage {scale lo hi d k x : Nat} (hs : scale ≠ 0) (hk : 42 ≤ k)
    (ends : lo * 2^42 ≤ (d-1) * scale ∧ (d + tailNumerator42) * scale ≤ hi * 2^42)
    (h : 2^((d-1) * 2^(k-42)) ≤ x ∧ x < 2^((d + stageTail 42) * 2^(k-42))) :
    StageEnclosure scale lo hi k x := by
  have splitPower (a : Nat) : a * 2^k = a * 2^42 * 2^(k-42) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
  constructor
  · calc
      2^(lo * 2^k) = 2^(lo * 2^42 * 2^(k-42)) := by rw [splitPower]
      _ ≤ 2^((d-1) * scale * 2^(k-42)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends.1)
      _ = (2^((d-1) * 2^(k-42)))^scale := by
        rw [Nat.mul_right_comm (d-1), Nat.pow_mul 2 _ scale]
      _ ≤ x^scale := Nat.pow_le_pow_left h.1 scale
  · calc
      x^scale < (2^((d + stageTail 42) * 2^(k-42)))^scale :=
        Nat.pow_lt_pow_left h.2 hs
      _ = 2^((d + tailNumerator42) * scale * 2^(k-42)) := by
        rw [← Nat.pow_mul, Nat.mul_right_comm (d + stageTail 42)]
        rfl
      _ ≤ 2^(hi * 2^42 * 2^(k-42)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends.2)
      _ = 2^(hi * 2^k) := by rw [splitPower hi]

/-- Uniform finite bounds on the two normalized counts at every stage k ≥ 42.
Both the split estimates and the bit lengths are explicit assumptions. -/
theorem four_stage_enclosures (step : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits 4169821264014 10122118733640) (k : Nat) (hk : 42 ≤ k) :
    StageEnclosure (10^9) 948107586 948107665 k (fourLeft k) ∧
    StageEnclosure (10^9) 2301503339 2301503418 k (fourMax k) := by
  obtain ⟨ha, hc⟩ := four_stage_bounds step bits k hk
  exact ⟨decimal_stage (by decide) hk stage42_A_endpoints ha,
    decimal_stage (by decide) hk stage42_C_endpoints hc⟩

end Hanoi
end
