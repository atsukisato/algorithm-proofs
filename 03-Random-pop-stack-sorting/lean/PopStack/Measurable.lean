module
public import PopStack.Dynamics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PopStack.Stationary

/-! Measurability of the initial condition, the rows, and the bounded event. -/
@[expose] public section
noncomputable section
namespace PopStack.Dynamics
open MeasureTheory Set
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω]

theorem allMeas {ι : Type*} [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext;simp]
  exact MeasurableSet.iInter h

theorem someMeas {ι : Type*} [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∃ i, p x i} := by
  rw [show {x | ∃ i, p x i} = ⋃ i, {x | p x i} by ext;simp]
  exact MeasurableSet.iUnion h

theorem regular_meas {x : Ω → Row} (h : ∀ i, Measurable fun ω => x ω i) :
    MeasurableSet {ω | Regular (x ω)} := by
  unfold Regular Function.Injective
  change MeasurableSet ({ω | ∀ i j, x ω i = x ω j → i = j} ∩ {ω | ∀ i : ℤ, (∃ a < i, x ω a < x ω (a+1)) ∧ (∃ b ≥ i, x ω b < x ω (b+1))})
  refine MeasurableSet.inter ?_ (allMeas (fun i : ℤ => ?_))
  · refine allMeas (fun i => allMeas (fun j => ?_))
    by_cases he : i = j
    · simp [he]
    · simp only [he, imp_false]
      exact (measurableSet_eq_fun (h i) (h j)).compl
  · change MeasurableSet ({ω | ∃ a < i, x ω a < x ω (a+1)} ∩ {ω | ∃ b ≥ i, x ω b < x ω (b+1)})
    refine MeasurableSet.inter ?_ ?_
    · exact someMeas (fun a => (MeasurableSet.const _).inter (measurableSet_lt (h a) (h (a+1))))
    · exact someMeas (fun b => (MeasurableSet.const _).inter (measurableSet_lt (h b) (h (b+1))))

theorem run_meas {x : Ω → Row} (h : ∀ i, Measurable fun ω => x ω i) (l r : ℤ) :
    MeasurableSet {ω | LineRun (x ω) l r} := by
  have e : {ω | LineRun (x ω) l r} = {ω | x ω (l-1) < x ω l} ∩
      {ω | x ω r < x ω (r+1)} ∩ {ω | ∀ i, l ≤ i → i < r → x ω (i+1) < x ω i} := by
    ext ω
    exact ⟨fun h => ⟨⟨h.left,h.right⟩,h.dec⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [e]
  refine ((measurableSet_lt (h _) (h _)).inter
    (measurableSet_lt (h _) (h _))).inter (allMeas (fun i => ?_))
  by_cases hl : l ≤ i
  · by_cases hr : i < r
    · simp only [hl,hr,true_implies]
      exact measurableSet_lt (h _) (h _)
    · simp [hr]
  · simp [hl]

theorem history_meas {x : Ω → Row} (h : ∀ i, Measurable fun ω => x ω i) (t : ℕ)
    (i : ℤ) : Measurable fun ω => history (x ω) t i := by
  induction t generalizing i with
  | zero =>
    have e : (fun ω => history (x ω) 0 i) = (fun ω => if Regular (x ω) then x ω i else (i : ℝ)) := by
      funext ω
      simp only [history,start]
      split <;> rfl
    rw [e]
    exact Measurable.ite (regular_meas h) (h i) measurable_const
  | succ t ih =>
    intro S hS
    have e : (fun ω => history (x ω) (t+1) i) ⁻¹' S =
        {ω | ∃ l r, (l ≤ i ∧ i ≤ r) ∧ LineRun (history (x ω) t) l r ∧
          history (x ω) t (l+r-i) ∈ S} := by
      ext ω
      constructor
      · intro hω
        obtain ⟨l,r,hr,a,b⟩ := covering (regular (x ω) t) i
        exact ⟨l,r,⟨a,b⟩,hr,by rwa [← reflected (regular (x ω) t) hr a b]⟩
      · rintro ⟨l,r,⟨a,b⟩,hr,hω⟩
        rwa [← reflected (regular (x ω) t) hr a b] at hω
    rw [e]
    exact someMeas (fun l => someMeas (fun r => (MeasurableSet.const _).inter
      ((run_meas ih l r).inter (ih _ hS))))
end PopStack.Dynamics
end
end
