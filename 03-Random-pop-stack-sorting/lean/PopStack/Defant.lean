module

public import PopStack.Profiles
public import PopStack.ApplyMesh
public import PopStack.FieldMeans
public import PopStack.Moments
public import PopStack.Integral
public import PopStack.Convergence
import Mathlib.Tactic.Linarith

/-! # Defant's conjecture for deterministic pop-stack sorting

An interval of bounded thresholds would give stationary counts with
impossible moments. The one-site estimate on the product space therefore
applies to the ranked finite samples, with no hypothesis on the input law.
-/
@[expose] public section
namespace PopStack
open Filter Topology MeasureTheory Finset
open scoped Classical

namespace IID

theorem no_interval (a : ℝ) : ¬ law.Plateau a := by
  intro h
  have ha := law.quarter h
  obtain ⟨m,q,ρ,bad,hm,hw,hq,hp,hp',hm',hi,he,hn,ok⟩ :=
    Mesh.field_hypotheses a ha h.small
  have h1 : 1 ≤ m := by omega
  have hu : wideQ a m < 1/2 := by linarith only [hw,hq,hp]
  have hx : ∀ᵐ ω ∂μ, (law.line 0 ω).x 0 = x ω := sample_start 0
  have hb : ∀ᵐ ω ∂μ, 0 ≤ bad ω := Eventually.of_forall hn
  obtain ⟨hg,hpr⟩ := Mesh.local_estimates ha hm hw hq hp hp' hm' ok
  obtain ⟨hl,hr⟩ := scales a h1
  obtain ⟨i₂,i₄,h₂,h₄⟩ := moments law hx (ha.trans hl.le) (hr.trans_lt hu) h1
  obtain ⟨im,ic,hmass,hcost⟩ := field_means h h1 hu (totalBad m bad)
  obtain ⟨ie,hbad⟩ := bad_mean m hi
  refine integral_impossible hm (field law a m (totalBad m bad))
    (field_valid h h1 hu hx hb hg hpr) (field_profiles hb hpr)
    i₂ i₄ im ic ie h₂ h₄ hmass hcost ?_
  change (m:ℝ)^97 * (∫ ω, totalBad m bad ω ∂μ) ≤ 1
  rw [hbad]
  linarith only [he]

theorem no_plateau : law.NoPlateau := by
  by_contra hn
  obtain ⟨a,h⟩ := plateau hn
  exact no_interval a h

end IID

theorem sparse_pivots : SparsePivots := IID.sparse IID.law (IID.sample_start 0) IID.no_plateau

/-- The mean limit conjectured by Defant, and the two exponential bounds. -/
theorem main_theorem :
    Tendsto normalizedMean atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε ∧
        fastFraction n ε ≤ Real.exp (-c*n)) :=
  pivot_criterion sparse_pivots

theorem defant_conjecture : Tendsto normalizedMean atTop (𝓝 1) :=
  main_theorem.1

/-- Convergence in probability and convergence in every finite L^p, p ≥ 1. -/
theorem convergence :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      ((univ.filter fun π : Perms n => ε ≤ |(passes π : ℝ)/n-1|).card : ℝ) /
        Fintype.card (Perms n)) atTop (𝓝 0)) ∧
    (∀ p : ℝ, 1 ≤ p → Tendsto (fun n : ℕ =>
      (∑ π : Perms n, |(passes π : ℝ)/n-1| ^ p) / Fintype.card (Perms n)) atTop (𝓝 0)) :=
  ⟨in_probability_of_mean defant_conjecture,lp_of_mean defant_conjecture⟩

end PopStack
end
