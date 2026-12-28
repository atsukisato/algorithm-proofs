module

public import PopStack.LineLaw
public import PopStack.Exhaust
public import PopStack.Pivots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Transferring a one-site result to finite uniform permutations -/
@[expose] public section
namespace PopStack.LineLaw
open Filter MeasureTheory Finset Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {L : LineLaw μ}

/-- Sample a uniform permutation together with a uniform marked site.
Joint probabilities are only needed on cuts of the input. For iid inputs
one can use the mark floor(nU), with one independent uniform U for all n,
and rank the window starting that many positions to the left of zero. -/
structure Sampling (L : LineLaw μ) where
  rank : (n : ℕ) → Ω → Perms n
  mark : ℕ → Ω → ℤ
  measurable : ∀ n π i, MeasurableSet {ω | rank n ω = π ∧ mark n ω = i}
  joint : ∀ n π, ∀ i ∈ cuts n, μ.real {ω | rank n ω = π ∧ mark n ω = i} =
    1 / ((Fintype.card (Perms n) : ℝ) * n)
  exhaust : ∀ᵐ ω ∂μ, Exhausts (L.line 0 ω) (fun n => rank n ω) (fun n => mark n ω)
  center : ∀ t, MeasurableSet {ω | (L.line 0 ω).Center t 0}

namespace Sampling
variable (s : L.Sampling)

def marked (n r : ℕ) : Set Ω :=
  {ω | s.mark n ω ∈ pivotCuts (desc (row (input (s.rank n ω)) r)) (cuts n)}

theorem mass (n r : ℕ) : MeasurableSet (s.marked n r) ∧
    μ.real (s.marked n r) = (pivotTotal n r : ℝ) / ((Fintype.card (Perms n) : ℝ) * n) := by
  classical
  let P (π : Perms n) := pivotCuts (desc (row (input π) r)) (cuts n)
  let A (π : Perms n) (i : ℤ) := {ω | s.rank n ω = π ∧ s.mark n ω = i}
  let B (π : Perms n) := ⋃ i ∈ P π, A π i
  have he (π : Perms n) (ω : Ω) : ω ∈ B π ↔ s.rank n ω = π ∧ s.mark n ω ∈ P π := by
    simp [B, A, and_left_comm, and_comm]
  have hs : s.marked n r = ⋃ π, B π := by
    ext ω
    simp only [Set.mem_iUnion, he]
    simp [marked, P]
  have hm (π : Perms n) : MeasurableSet (B π) :=
    (P π).finite_toSet.measurableSet_biUnion (fun i _ => s.measurable n π i)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro π σ h
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => h (((he π ω).mp h₁).1.symm.trans ((he σ ω).mp h₂).1)
  rw [hs]
  refine ⟨MeasurableSet.iUnion hm, ?_⟩
  rw [measureReal_iUnion_fintype (μ := μ) hd hm (fun _ => measure_ne_top _ _), pivotTotal, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  have hi : (↑(P π) : Set ℤ).PairwiseDisjoint (A π) := by
    intro i _ j _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hne (h₁.2.symm.trans h₂.2)
  unfold B
  rw [measureReal_biUnion_finset (μ := μ) hi (fun i _ => s.measurable n π i) (fun _ _ => measure_ne_top _ _)]
  have hj (i : ℤ) (h : i ∈ P π) : μ.real (A π i) = 1 / ((Fintype.card (Perms n) : ℝ) * n) :=
    s.joint n π i (Finset.mem_filter.mp h).1
  rw [Finset.sum_congr rfl hj, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

include s in
theorem fixed_time (r : ℕ) : Tendsto
    (fun n => (pivotTotal n r : ℝ) / ((Fintype.card (Perms n) : ℝ) * n))
    atTop (𝓝 (L.pivotProb r)) := by
  let f (n : ℕ) := (s.marked n r).indicator (1 : Ω → ℝ)
  let g := {ω | (L.line 0 ω).Center r 0}.indicator (1 : Ω → ℝ)
  have ha (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (measurable_const.indicator (s.mass n r).1).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro ω
    by_cases he : ω ∈ s.marked n r <;> simp [f, he]
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [s.exhaust] with ω he
    apply tendsto_const_nhds.congr'
    filter_upwards [pivot_eventually _ _ _ he r] with n hn
    have eq : ω ∈ s.marked n r ↔ (L.line 0 ω).Center r 0 := hn
    by_cases h : (L.line 0 ω).Center r 0
    · simp [g, f, h, eq.mpr h]
    · simp [g, f, h, mt eq.mp h]
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
    (f := g) (fun _ => (1:ℝ)) ha (integrable_const _) hb hc
  have hi (n : ℕ) : ∫ ω, f n ω ∂μ =
      (pivotTotal n r : ℝ) / ((Fintype.card (Perms n) : ℝ) * n) :=
    (integral_indicator_one (s.mass n r).1).trans (s.mass n r).2
  have hg : ∫ ω, g ω ∂μ = L.pivotProb r := integral_indicator_one (s.center r)
  simpa only [hi,hg] using hh

include s in
theorem sparse (h : L.NoPlateau) : SparsePivots := by
  intro c hc
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  filter_upwards [(L.pivot_limit h).eventually_lt_const (one_div_pos.mpr hc')] with r hr
  filter_upwards [(s.fixed_time r).eventually_lt_const hr, eventually_gt_atTop 0] with n hn h₀
  have hpop : 0 < (Fintype.card (Perms n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := (div_lt_div_iff₀ (mul_pos hpop (show 0 < (n:ℝ) by positivity)) hc').mp hn
  rw [one_mul, mul_comm] at ht
  exact_mod_cast ht.le

include s in
theorem mean (h : L.NoPlateau) : Tendsto normalizedMean atTop (𝓝 1) :=
  limit_of_local (sparse_of_pivots (s.sparse h))

end Sampling
end PopStack.LineLaw
end
