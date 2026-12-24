module
public import Hanoi.LengthFormula
public import Hanoi.LogProduct
public import Hanoi.Sharp

/-!
From transfer lengths and the cost of encoding interleavings to the
two sharp limits. The input inequalities refer only to finite puzzles.
-/

@[expose] public section
namespace Hanoi

/-- The length result cited in Section 1. -/
def OptimalLengths (T : Nat → Nat → Nat) : Prop :=
  LengthFormula T ∧ ∀ p, 3 ≤ p → ∀ n, shortest p n (T p n)

/-- The upper bound of Section 3 before taking logarithms. For any fixed
number of pegs at least five, a polynomial number of bits suffices to
encode a path in addition to its three projected paths. -/
def InterleavingBound : Prop :=
  ∀ p, 4 ≤ p → ∃ M s : Nat, ∀ k r, r ≤ width (p+1) (k+1) → ∃ i j,
    i ≤ width (p+1) k ∧ j ≤ width p (k+1) ∧ i+j = r ∧
    P (p+1) (start (p+1) (k+1) + r) ≤ 2^(M*(k+1)^s) *
      (P (p+1) (start (p+1) k + i)^2 * P p (start p (k+1) + j))

theorem split_optimal {T : Nat → Nat → Nat} (ht : OptimalLengths T)
    {p k i j : Nat} (hp : 3 ≤ p) (hi : i ≤ width (p+1) k) (hj : j ≤ width p (k+1)) :
    shortest (p+1) (start (p+1) (k+1) + (i+j))
      (T (p+1) (start (p+1) k + i) + T p (start p (k+1) + j) +
       T (p+1) (start (p+1) k + i)) := by
  rw [← length_split ht.1 hp hi hj]
  exact ht.2 _ (Nat.le_succ_of_le hp) _

private theorem three_start (k : Nat) : start 3 k = k := by
  cases k with
  | zero => rfl
  | succ i =>
    have he := start_add (by decide : 3 ≤ 3) i
    change start 4 (i+1) = start 4 i + start 3 (i+1) at he
    rw [start_four, start_four, triangle_succ] at he
    omega

private theorem three_width (k : Nat) : width 3 k = 1 := by
  change binom (k+3-3) 0 = 1
  rw [binom]

theorem four_lengths {T : Nat → Nat → Nat} (ht : OptimalLengths T) : FourOptimalLengths := by
  rintro (_|k) hk n m hm
  · omega
  obtain ⟨hl,hu,he⟩ := hm
  rw [Nat.add_sub_cancel] at hl
  rw [triangle_succ] at hu
  let i := m - triangle k
  let j := (n-m) - (k+1)
  have hi : i ≤ width 4 k := by rw [width_four]; unfold i; omega
  have hj : j ≤ width 3 (k+1) := by rw [three_width]; unfold j; omega
  have h := split_optimal ht (by decide : 3 ≤ 3) hi hj
  have em : start 4 k + i = m := by rw [start_four]; unfold i; omega
  have eb : start 3 (k+1) + j = n-m := by rw [three_start]; unfold j; omega
  have en : start 4 (k+1) + (i+j) = n := by
    rw [start_four, triangle_succ]
    unfold i j
    omega
  rw [em, eb, en] at h
  exact ⟨_,_,ht.2 4 (by decide) m, ht.2 3 (by decide) (n-m), h⟩

theorem lower_of_lengths {T : Nat → Nat → Nat} (ht : OptimalLengths T)
    {p k i j : Nat} (hp : 3 ≤ p) (hi : i ≤ width (p+1) k) (hj : j ≤ width p (k+1)) :
    2 * stageLog (p+1) k i + stageLog p (k+1) j ≤ stageLog (p+1) (k+1) (i+j) := by
  have h := split_optimal ht hp hi hj
  have eq : start (p+1) (k+1) + (i+j) =
      (start (p+1) k + i) + (start p (k+1) + j) := by rw [start_add hp]; omega
  rw [eq] at h
  unfold stageLog
  rw [eq]
  exact split_log_lower (P_pos _ _ (Nat.le_succ_of_le hp)) (P_pos _ _ hp)
    (many_ge_split hp (ht.2 _ (Nat.le_succ_of_le hp) _) (ht.2 _ hp _) h)

theorem recurrence_of_interleavings {T : Nat → Nat → Nat} (ht : OptimalLengths T)
    (upper : InterleavingBound) : CountingRecurrence := by
  intro p hp
  obtain ⟨M,s,H⟩ := upper p hp
  have hp' : 3 ≤ p := by omega
  refine ⟨M+3,s,fun k => ⟨fun _ _ => lower_of_lengths ht hp', ?_⟩⟩
  intro r hr
  obtain ⟨i,j,hi,hj,he,hu⟩ := H k r hr
  exact ⟨i,j,hi,hj,he,split_log_upper (Nat.succ_pos _) (P_pos _ _ (Nat.le_succ_of_le hp')) hu⟩

/-- The stage-scale theorem for all peg counts follows from the optimal
length formula and the upper encoding cost alone. -/
theorem sharp_of_interleavings {T : Nat → Nat → Nat} (ht : OptimalLengths T)
    (upper : InterleavingBound) : SharpAsymptotics :=
  sharp_of_recurrence (four_lengths ht) (recurrence_of_interleavings ht upper)

theorem park_of_lengths {T : Nat → Nat → Nat} (ht : OptimalLengths T) : ParkBound (T 4) := by
  have three (b : Nat) : T 3 b + 1 = 2^b := by
    induction b with
    | zero => rw [(ht.1 3 (by decide)).1]
    | succ b ih =>
      have hs := (ht.1 3 (by decide)).2.2 b 1 (by simp [three_width])
      rw [three_start, Nat.one_mul] at hs
      rw [hs, Nat.pow_succ]
      omega
  refine ⟨(ht.1 4 (by decide)).1,fun u b _ => ?_⟩
  let i := T 4 u
  let j := T 3 b
  have hi : 0 < countAt 4 u i := (ht.2 4 (by decide) u).1
  have hj : 0 < countAt 3 b j := (ht.2 3 (by decide) b).1
  obtain ⟨h₁,h₃⟩ := lift_small u b i
  have h₂ := lift_large u b j
  have hp : 0 < countAt 4 (u+b) (i+j+i) := by
    have first := Nat.lt_of_lt_of_le
      (Nat.mul_pos (Nat.lt_of_lt_of_le hi h₁) (Nat.lt_of_lt_of_le hj h₂))
      (segment_mul_le 4 i j (fun _ => 0) (parked u b 3 0) (parked u b 3 1))
    exact Nat.lt_of_lt_of_le (Nat.mul_pos first (Nat.lt_of_lt_of_le hi h₃))
      (ways_through 4 (i+j) i (fun _ => 0) (parked u b 3 1))
  have hl : T 4 (u+b) ≤ i+j+i := Nat.le_of_not_lt
    (fun ht' => Nat.ne_of_gt hp ((ht.2 4 (by decide) (u+b)).2 _ ht'))
  unfold i j at hl
  rw [← three b]
  omega

/-- On the stage scale, identify both universal cuts and locate each
one strictly inside its six-decimal rounding interval. The two upper
bounds are the encoding estimates in Sections 3 and 5. The last input
consists of the bit-length bounds checked by the Python programs. -/
theorem universal_brackets {T : Nat → Nat → Nat} (ht : OptimalLengths T)
    (upper : InterleavingBound) (four : FourUpper (T 4))
    (bits : FourBits 4169821264014 10122118733640) :
    SharpAsymptotics ∧ ∀ p, 4 ≤ p →
      (liminfAbove p 948107585 (10^9) ∧ ¬liminfAbove p 948107665 (10^9)) ∧
      (limsupAbove p 2301503338 (10^9) ∧ ¬limsupAbove p 2301503418 (10^9)) := by
  have limits := sharp_of_interleavings ht upper
  refine ⟨limits,fun p hp => ?_⟩
  have cuts := fun a => limits p hp a (10^9) (by decide)
  rw [(cuts _).1, (cuts _).1, (cuts _).2, (cuts _).2]
  exact constant_brackets
    (fourStep_of_lengths (four_lengths ht) (park_of_lengths ht) four) bits

end Hanoi
end
