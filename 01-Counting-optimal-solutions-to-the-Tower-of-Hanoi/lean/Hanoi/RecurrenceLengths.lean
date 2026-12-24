module
public import HanoiAllExact
public import Hanoi.Splits

/-!
# Stage lengths for the optimal Frame–Stewart plans

The upstream Pascal arrays use the number i of pegs beyond three.
Matching them with the binomial arrays for p = i+3 transfers the optimal
cell cost, including both endpoints, to the increments of Section 1.
-/

@[expose] public section
namespace Hanoi

theorem start_eq_propagation (i k : Nat) :
    start (i+3) k = Propagation.start i k := by
  induction i generalizing k with
  | zero => rw [three_start, Propagation.start]
  | succ i lower =>
    change start (i+3+1) k = _
    induction k with
    | zero => rw [start_zero (by omega), Propagation.start]
    | succ k previous =>
      rw [start_add (by omega : 3 ≤ i+3), previous, lower]
      exact (Propagation.start.eq_3 i k).symm

private theorem width_zero_aux {p : Nat} (hp : 3 ≤ p) : width p 0 = 1 := by
  have h := start_succ hp 0
  rw [start_one hp, start_zero hp, Nat.zero_add] at h
  exact h.symm

private theorem width_eq_propagation (i k : Nat) :
    width (i+3) k = Propagation.width i k := by
  induction i generalizing k with
  | zero => rw [three_width, Propagation.width]
  | succ i lower =>
    change width (i+3+1) k = _
    induction k with
    | zero => rw [width_zero_aux (by omega), Propagation.width]
    | succ k previous =>
      rw [width_add (by omega : 3 ≤ i+3), previous, lower]
      exact (Propagation.width.eq_3 i k).symm

theorem frameStewart_cell (i k r : Nat) (hr : r ≤ width (i+3) k) :
    frameStewart (i+3) (start (i+3) k + r) = Propagation.cost i k r := by
  rw [start_eq_propagation]
  rw [width_eq_propagation] at hr
  have opt := Propagation.optimal_split_cost i k r hr
  have fs := frameStewart_spec i (Propagation.start i k + r)
  exact Nat.le_antisymm (fs.2 _ opt.1) (opt.2 _ fs.1)

/-- The minimum lengths in the upstream proof satisfy Equation (2). -/
theorem frameStewart_lengthFormula : LengthFormula frameStewart := by
  intro p hp
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
  have base (r : Nat) (hr : r ≤ 1) : frameStewart (i+3) r = r := by
    have h := frameStewart_cell i 0 r (by rwa [width_zero_aux hp])
    cases i <;> simpa [start_zero hp, Propagation.cost, Propagation.base] using h
  refine ⟨base 0 (by decide), base 1 (by decide), ?_⟩
  intro k r hr
  have left := frameStewart_cell i k 0 (Nat.zero_le _)
  simp only [Nat.add_zero] at left
  rw [frameStewart_cell i k r hr, left]
  simp [Propagation.cost, Nat.mul_comm]

/-- Discharge both parts of the length input in the counting argument. -/
theorem optimal_lengths : OptimalLengths frameStewart :=
  ⟨frameStewart_lengthFormula, fun p hp n => frameStewart_shortest p n hp⟩

/-- Both lower bounds hold for every peg count without path structure. -/
theorem lower_limits {p a b : Nat} (hp : 4 ≤ p) (hb : 0 < b) :
    (constantAbove fourLeft a b → liminfAbove p a b) ∧
    (constantAbove fourMax a b → limsupAbove p a b) := by
  have lower : LowerSteps := fun _ _ _ _ _ => lower_of_lengths optimal_lengths (by omega)
  exact ⟨general_liminf_lower lower (four_lengths optimal_lengths) hp hb,
    general_limsup_lower lower (four_lengths optimal_lengths) hp hb⟩

private theorem limits_at {p a b : Nat} (upper : UpperSteps p) (hp : 4 ≤ p) (hb : 0 < b) :
    (liminfAbove p a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove p a b ↔ constantAbove fourMax a b) :=
  ⟨⟨general_liminf_upper upper hp hb, (lower_limits hp hb).1⟩,
    ⟨general_limsup_upper upper hp hb, (lower_limits hp hb).2⟩⟩

/-- Four pegs need no encoding bound or finite initial values. -/
theorem four_peg_limits {a b : Nat} (hb : 0 < b) :
    (liminfAbove 4 a b ↔ constantAbove fourLeft a b) ∧
    (limsupAbove 4 a b ↔ constantAbove fourMax a b) :=
  limits_at (by intro q hq h; omega) (by decide) hb

theorem sharp_of_interleavings (upper : InterleavingBound) : SharpAsymptotics := by
  intro p hp a b hb
  by_cases h : p = 4
  · subst p; exact four_peg_limits hb
  · exact limits_at (upper_of_interleavings upper p) hp hb

end Hanoi
end
