module
public import Hanoi.FiveCount
public import Hanoi.RowGrowth
public import Hanoi.StageError

/-! Truncation for the numerical recurrence and transfer to the four-peg counts. -/
@[expose] public section
namespace Hanoi

/-- Use unit counts before stage 3 so the first three logarithms are zero. -/
def rowSeries (peak : Bool) (k : Nat) : Nat :=
  if k < 3 then 1 else rowValue peak k

private theorem row_lower (peak : Bool) (k : Nat) :
    rowSeries peak k ^ 2 ≤ rowSeries peak (k+1) := by
  by_cases hk : k < 3
  · by_cases sm : k+1 < 3
    · simp [rowSeries,hk,sm]
    have e : k = 2 := by omega
    subst k
    rw [rowSeries, ite_eq_left hk, rowSeries, ite_eq_right sm]
    have lo : 1 ≤ (stageRow 3 0).p := by
      rw [stageRow_init 0 (by decide)]
      decide
    cases peak
    · exact lo
    · exact Nat.le_trans lo (le_maxThrough (fun i => (stageRow 3 i).p) (Nat.zero_le 4))
  rw [rowSeries, rowSeries, ite_eq_right hk, ite_eq_right (by omega)]
  exact row_squaring peak k (by omega)

theorem row_truncation (peak : Bool) (k : Nat) (hk : 3 ≤ k) :
    TruncationBound (rowSeries peak) k := by
  apply stage_truncation (row_lower peak)
  intro j hj
  rw [rowSeries, rowSeries, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact row_upper peak j (Nat.le_trans hk hj)

private theorem squaring :
    (∀ j, fourLeft j ^ 2 ≤ fourLeft (j+1)) ∧
    (∀ j, fourMax j ^ 2 ≤ fourMax (j+1)) := by
  have lower := fourLower_of_lengths (four_lengths optimal_lengths)
  refine ⟨fun j => lower j 0 (Nat.zero_le _) 0 (Nat.zero_le _) (Or.inl rfl), ?_⟩
  intro j
  obtain ⟨i,hi,he⟩ := fourMax_attained j
  rw [he]
  have hi' := Nat.le_succ_of_le hi
  exact Nat.le_trans (lower j i hi' i hi (Or.inl rfl)) (fourCount_le_max _ _ hi')

/-- On every stage from the initial rows onward, the recurrence and the path counts agree
if the path decomposition and seed checks hold. -/
private theorem rowValue_eq (paths4 : FourDecomposition) (base : SeedChecks) (peak : Bool)
    (k : Nat) (hk : 3 ≤ k) :
    rowValue peak k = (if peak then fourMax else fourLeft) k := by
  have values (r : Nat) : (stageRow k r).p = fourCount k r :=
    (five_good paths4 base (triangle k + r)
      (Nat.le_trans (triangle_mono hk) (Nat.le_add_right ..))).1.symm
  cases peak
  · exact values 0
  · exact congrArg (fun f => maxThrough f (k+1)) (funext values)

/-- Discarding finitely many early stages does not alter either cut. -/
theorem row_transfer (paths4 : FourDecomposition) (base : SeedChecks) (peak : Bool) (a b : Nat) :
    constantAbove (rowSeries peak) a b ↔
      constantAbove (if peak then fourMax else fourLeft) a b := by
  let f := if peak then fourMax else fourLeft
  change constantAbove (rowSeries peak) a b ↔ constantAbove f a b
  have lower (j : Nat) : f j ^ 2 ≤ f (j+1) := by
    obtain ⟨left,top⟩ := squaring
    unfold f
    cases peak
    · exact left j
    · exact top j
  have same (j : Nat) (h : 3 ≤ j) : rowSeries peak j = f j := by
    rw [rowSeries, ite_eq_right (by omega)]
    exact rowValue_eq paths4 base peak j h
  constructor
  · rintro ⟨j,h⟩
    refine ⟨max j 3, ?_⟩
    rw [← same _ (Nat.le_max_right j 3)]
    exact advance_witness (row_lower peak) h (Nat.le_max_left j 3)
  · rintro ⟨j,h⟩
    refine ⟨max j 3, ?_⟩
    rw [same _ (Nat.le_max_right j 3)]
    exact advance_witness lower h (Nat.le_max_left j 3)

end Hanoi
end
