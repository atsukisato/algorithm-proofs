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

/-- The upper bound of Section 5 before taking logarithms. For any fixed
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

theorem three_start (k : Nat) : start 3 k = k := by
  cases k with
  | zero => rfl
  | succ i =>
    have he := start_add (by decide : 3 ≤ 3) i
    change start 4 (i+1) = start 4 i + start 3 (i+1) at he
    rw [start_four, start_four, triangle_succ] at he
    omega

theorem three_width (k : Nat) : width 3 k = 1 := by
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

theorem upper_of_interleavings (upper : InterleavingBound) (q : Nat) : UpperSteps q := by
  intro p hp _
  obtain ⟨M,s,H⟩ := upper p hp
  refine ⟨M+3,s,fun k r hr => ?_⟩
  obtain ⟨i,j,hi,hj,he,hu⟩ := H k r hr
  exact ⟨i,j,hi,hj,he,split_log_upper (Nat.succ_pos _) (P_pos _ _ (by omega)) hu⟩

end Hanoi
end
