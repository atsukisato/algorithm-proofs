module
public import Hanoi.StageRow
public import Hanoi.FiveUpper

/-! Growth bounds for the recurrence, independent of any path counts. -/
@[expose] public section
namespace Hanoi

def rowValue (peak : Bool) (k : Nat) :=
  if peak then maxThrough (fun i => (stageRow k i).p) (k+1) else (stageRow k 0).p

private def OrderedRow (v : Five) : Prop :=
  v.p ≤ v.t ∧ v.t ≤ v.x ∧ v.t ≤ v.y ∧ v.t ≤ v.z

private theorem ordered_plus {u v : Five} (hu : OrderedRow u) (hv : OrderedRow v) :
    OrderedRow (u.plus v) :=
  ⟨Nat.add_le_add hu.1 hv.1, Nat.add_le_add hu.2.1 hv.2.1,
    Nat.add_le_add hu.2.2.1 hv.2.2.1, Nat.add_le_add hu.2.2.2 hv.2.2.2⟩

private theorem ordered_part {v : Five} (h : OrderedRow v) (b : Nat) :
    OrderedRow (v.part b) := by
  let y := if b%2 = 0 then v.y else v.z
  let z := if b%2 = 0 then v.z else v.y
  obtain ⟨_,hx,hy',hz'⟩ := h
  have hy : v.t ≤ y := by unfold y; split <;> assumption
  have hz : v.t ≤ z := by unfold z; split <;> assumption
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2*v.t^2 ≤ v.t*(v.x+z)
    rw [Nat.pow_two, Nat.two_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hz)
  · change v.t*(v.x+z) ≤ 2*y*(v.x+z)
    exact Nat.mul_le_mul_right _ (by omega)
  · change v.t*(v.x+z) ≤ v.x^2+z^2
    rw [Nat.mul_add, Nat.pow_two, Nat.pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hz)
  · change v.t*(v.x+z) ≤ 2*v.x*z
    rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add (by rw [Nat.mul_comm v.x z]; exact Nat.mul_le_mul_right _ hz)
      (Nat.mul_le_mul_right _ hx)

private theorem stage_ordered {k : Nat} (hk : 3 ≤ k) (r : Nat) (hr : r ≤ k+1) :
    OrderedRow (stageRow k r) := by
  induction hk generalizing r with
  | refl =>
    rw [stageRow_init r hr]
    have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> unfold OrderedRow <;> decide
  | @step k hk ih =>
    rw [stageRow_step hk hr]
    apply ordered_plus
    · split
      · exact ordered_part (ih _ (by omega)) _
      · unfold OrderedRow; decide
    · split
      · unfold OrderedRow; decide
      · exact ordered_part (ih _ (by omega)) _

/-- Each old offset contributes 2t² ≥ p² at the same offset of the next stage. -/
theorem row_squaring (peak : Bool) (k : Nat) (hk : 3 ≤ k) :
    rowValue peak k ^ 2 ≤ rowValue peak (k+1) := by
  have step (i : Nat) (hi : i ≤ k+1) : (stageRow k i).p ^ 2 ≤ (stageRow (k+1) i).p := by
    rw [stageRow_step hk (Nat.le_succ_of_le hi), ite_eq_left hi]
    apply Nat.le_trans (Nat.pow_le_pow_left (stage_ordered hk i hi).1 2)
    simp only [Five.plus, Five.part]
    omega
  cases peak with
  | false => exact step 0 (Nat.zero_le _)
  | true =>
    obtain ⟨i,hi,e⟩ := maxThrough_attained (fun r => (stageRow k r).p) (k+1)
    change (maxThrough (fun r => (stageRow k r).p) (k+1))^2 ≤
      maxThrough (fun r => (stageRow (k+1) r).p) (k+2)
    rw [e]
    exact Nat.le_trans (step i hi)
      (le_maxThrough (fun r => (stageRow (k+1) r).p) (Nat.le_succ_of_le hi))

/-- The same argument covers the left endpoint and the maximum by
restricting the range of admissible offsets to zero for the former. -/
theorem row_upper (peak : Bool) (k : Nat) (hk : 3 ≤ k) :
    rowValue peak (k+1) ≤ 2^(2*(k+1)) * rowValue peak k ^ 2 := by
  have eq (j : Nat) : rowValue peak j =
      maxThrough (fun i => (stageRow j i).p) (if peak then j+1 else 0) := by
    cases peak <;> rfl
  rw [eq, eq]
  obtain ⟨r,hr,att⟩ := maxThrough_attained (fun i => (stageRow (k+1) i).p)
    (if peak then k+2 else 0)
  have bound : r ≤ k+2 := by split at hr <;> omega
  obtain ⟨m,hm,upper⟩ := five_stage_upper (k+1) (by omega) (triangle (k+1)+r)
    (Nat.le_add_right ..) (by rw [triangle_succ (k+1)]; omega)
  obtain ⟨q,hq,off,rfl⟩ := (fourSplit_iff k r m).mp hm
  have old : q ≤ if peak then k+1 else 0 := by
    cases peak <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> omega
  rw [att]
  exact Nat.le_trans upper (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (le_maxThrough (fun i => (stageRow k i).p) old) 2))

end Hanoi
end
