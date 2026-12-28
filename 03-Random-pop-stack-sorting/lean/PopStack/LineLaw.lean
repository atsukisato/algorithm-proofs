module

public import PopStack.Phases
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From cumulative crossing deficits to one-site pivot probabilities

The probabilistic assumptions here describe a single cut. No independence of
successive rows is assumed. In particular we only need a bound on the mass
of a central band, invariance under reflection, and the initial drift bound. -/
@[expose] public section
namespace PopStack
open MeasureTheory Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Distribution at one cut, with a separate height function for each threshold. -/
structure LineLaw (μ : Measure Ω) where
  line : ℝ → Ω → ThresholdLine
  threshold : ∀ q ω, (line q ω).q = q
  same : ∀ q ω, (line q ω).x = (line 0 ω).x
  lowMeas : ∀ q t, MeasurableSet {ω | (line 0 ω).Center t 0 ∧ (line 0 ω).x t 0 ≤ q}
  reflect : ∀ q t, μ.real {ω | (line 0 ω).Center t 0 ∧ 1-q < (line 0 ω).x t 0} ≤
      μ.real {ω | (line 0 ω).Center t 0 ∧ (line 0 ω).x t 0 ≤ q}
  band : ∀ q : ℝ, 0 < q → q < 1/2 → ∀ t,
      μ.real {ω | q < (line 0 ω).x t 0 ∧ (line 0 ω).x t 0 ≤ 1-q} ≤ 1-2*q
  drift : ∀ q : ℝ, 0 < q → q < 1/2 → ∀ᵐ ω ∂μ, ∃ K, (line q ω).GoodCut K 0

namespace LineLaw
variable (L : LineLaw μ)

def NoPlateau : Prop :=
  ∀ q : ℝ, 0 < q → q < 1/2 → ∀ᵐ ω ∂μ, ¬ (L.line q ω).Bounded 0

def low (q : ℝ) (t : ℕ) : Set Ω :=
  {ω | (L.line 0 ω).Center t 0 ∧ (L.line 0 ω).x t 0 ≤ q}

noncomputable def pivotProb (t : ℕ) : ℝ := μ.real {ω | (L.line 0 ω).Center t 0}

theorem low_limit (h : L.NoPlateau) (q : ℝ) (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (fun t => μ.real (L.low q t)) atTop (𝓝 0) := by
  let f (t : ℕ) := (L.low q t).indicator (1 : Ω → ℝ)
  have hm (t : ℕ) : MeasurableSet (L.low q t) := L.lowMeas q t
  have ha (t : ℕ) : AEStronglyMeasurable (f t) μ :=
    (measurable_const.indicator (hm t)).aestronglyMeasurable
  have hb (t : ℕ) : ∀ᵐ ω ∂μ, ‖f t ω‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro ω
    by_cases he : ω ∈ L.low q t <;> simp [f, he]
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun t => f t ω) atTop (𝓝 0) := by
    filter_upwards [h q hq hq', L.drift q hq hq'] with ω hd hg
    apply tendsto_const_nhds.congr'
    filter_upwards [(L.line q ω).no_late_low hd hg] with t ht
    have hn : ω ∉ L.low q t := by
      simpa only [low, Set.mem_ofPred_eq, ThresholdLine.Center, ThresholdLine.down,
        L.same q ω, L.threshold] using ht
    exact (Set.indicator_of_notMem hn _).symm
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ)) ha (integrable_const _) hb hc
  have hi (t : ℕ) : ∫ ω, f t ω ∂μ = μ.real (L.low q t) := integral_indicator_one (hm t)
  simpa only [hi, integral_zero] using hh

theorem pivot_upper (q : ℝ) (hq : 0 < q) (hq' : q < 1/2) (t : ℕ) :
    L.pivotProb t ≤ 2 * μ.real (L.low q t) + (1-2*q) := by
  let high := {ω | (L.line 0 ω).Center t 0 ∧ 1-q < (L.line 0 ω).x t 0}
  let middle := {ω | q < (L.line 0 ω).x t 0 ∧ (L.line 0 ω).x t 0 ≤ 1-q}
  have hs : {ω | (L.line 0 ω).Center t 0} ⊆ L.low q t ∪ high ∪ middle := by
    intro ω h
    rcases le_or_gt ((L.line 0 ω).x t 0) q with h₁|h₁
    · exact Or.inl (Or.inl ⟨h,h₁⟩)
    rcases le_or_gt ((L.line 0 ω).x t 0) (1-q) with h₂|h₂
    · exact Or.inr ⟨h₁,h₂⟩
    · exact Or.inl (Or.inr ⟨h,h₂⟩)
  have hu : μ.real high ≤ μ.real (L.low q t) := L.reflect q t
  have hv : μ.real middle ≤ 1-2*q := L.band q hq hq' t
  apply (measureReal_mono (μ := μ) hs).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add ((measureReal_union_le _ _).trans (by linarith)) hv

theorem pivot_limit (h : L.NoPlateau) : Tendsto L.pivotProb atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hx measureReal_nonneg
  intro ε hε
  let δ := min (ε/8) (1/4)
  have hd : 0 < δ := lt_min (by linarith) (by norm_num)
  have hu : δ ≤ ε/8 := min_le_left _ _
  have hv : δ ≤ 1/4 := min_le_right _ _
  have hp : 0 < 1/2 - δ := by linarith
  have hn : 1/2 - δ < 1/2 := by linarith
  filter_upwards [(L.low_limit h _ hp hn).eventually_lt_const hd] with t ht
  linarith only [L.pivot_upper _ hp hn t, ht, hd, hu]

end LineLaw
end PopStack
end
