module

public import PopStack.BandLaw
public import PopStack.Drift
import Mathlib.Tactic.Linarith

/-!
# The lower endpoint of the interval of bounded thresholds

The infimum uses only thresholds below one half. Reflection and the
pathwise interval theorem then give the entire open interval about the
median. All the almost-sure conclusions below are for fixed thresholds.
-/
@[expose] public section
namespace PopStack
open Filter MeasureTheory

namespace LineLaw
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (L : LineLaw μ)

/-- The left half of the interval of bounded thresholds. -/
def boundedLeft : Set ℝ :=
  {q | 0 < q ∧ q < 1/2 ∧ ∀ᵐ ω ∂μ, (L.line q ω).Bounded 0}

theorem ae_between {p q r : ℝ} (hp : ∀ᵐ ω ∂μ, (L.line p ω).Bounded 0)
    (hr : ∀ᵐ ω ∂μ, (L.line r ω).Bounded 0) (hpq : p ≤ q) (hqr : q ≤ r) :
    ∀ᵐ ω ∂μ, (L.line q ω).Bounded 0 := by
  filter_upwards [hp, hr] with ω hb hc
  exact (L.line p ω).bounded_between (L.line q ω) (L.line r ω)
    ((L.same q ω).trans (L.same p ω).symm) ((L.same r ω).trans (L.same p ω).symm)
    (by simpa only [L.threshold] using hpq) (by simpa only [L.threshold] using hqr) hb hc

/-- If a bounded threshold exists below one half with positive
probability, a nonempty open plateau follows from the zero-one law. -/
theorem plateau_of_not_noPlateau
    (zeroOne : ∀ q : ℝ, 0 < q → q < 1 →
      (∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) ∨ (∀ᵐ ω ∂μ, ¬ (L.line q ω).Bounded 0))
    (symm : ∀ q : ℝ, 0 < q → q < 1/2 →
      ((∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) ↔ (∀ᵐ ω ∂μ, (L.line (1-q) ω).Bounded 0)))
    (meas : ∀ t i, Measurable (fun ω => (L.line 0 ω).x t i))
    (unif : ∀ t i (b c : ℝ), 0 ≤ b → b ≤ c → c ≤ 1 →
      μ.real {ω | (L.line 0 ω).x t i ∈ Set.Ioc b c} = c-b)
    (left : ∀ q : ℝ, 0 < q → q < 1/2 → ∀ i : ℤ, ∀ᵐ ω ∂μ,
      ∃ K, (L.line q ω).GoodCut K i)
    (right : ∀ q : ℝ, 1/2 < q → q < 1 → ∀ i : ℤ, ∀ᵐ ω ∂μ,
      ∃ h K, ((L.line q ω).reflect h).GoodCut K (-i))
    (hn : ¬ L.NoPlateau) : L.Plateau (sInf L.boundedLeft) := by
  have ne : L.boundedLeft.Nonempty := by
    by_contra h
    apply hn
    intro q hq hu
    exact (zeroOne q hq (by linarith)).resolve_left (fun he => h ⟨q,hq,hu,he⟩)
  have lb : ∀ q ∈ L.boundedLeft, 0 ≤ q := fun _ h => h.1.le
  have bd : BddBelow L.boundedLeft := ⟨0,lb⟩
  have small : sInf L.boundedLeft < 1/2 := by
    obtain ⟨q,hq⟩ := ne
    exact (csInf_le bd hq).trans_lt hq.2.1
  refine ⟨le_csInf ne lb,small,meas,unif,?_,?_,?_⟩
  · intro q hq hu
    obtain ⟨p,hp,hpq⟩ := exists_lt_of_csInf_lt ne (show sInf L.boundedLeft < min q (1-q)
      from lt_min hq (by linarith))
    obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hpq
    exact L.ae_between hp.2.2 ((symm p hp.1 hp.2.1).mp hp.2.2) hp₁.le (by linarith)
  · intro q hq hu i
    have half : q < 1/2 := hu.trans small
    have hnq : ¬ (∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) := by
      intro h
      exact hu.not_ge (csInf_le bd (show q ∈ L.boundedLeft from ⟨hq,half,h⟩))
    exact ((zeroOne q hq (by linarith)).resolve_left hnq).and (left q hq half i)
  · intro q hq hu i
    have half : 1/2 < q := by linarith
    have hnq : ¬ (∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) := by
      intro h
      have hp : 0 < 1-q := by linarith
      have ht : 1-q < 1/2 := by linarith
      have hm : 1-q ∈ L.boundedLeft :=
        ⟨hp,ht,(symm _ hp ht).mpr (by rwa [sub_sub_cancel])⟩
      linarith [csInf_le bd hm]
    exact ((zeroOne q (by linarith) hu).resolve_left hnq).and (right q half hu i)

end LineLaw

namespace IID

/-- Specialization to the product measure. The marginal laws and both
drift estimates follow from the common initial data. -/
theorem plateau_of_not_noPlateau (L : LineLaw μ)
    (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (meas : ∀ t i, Measurable (fun ω => (L.line 0 ω).x t i))
    (zeroOne : ∀ q : ℝ, 0 < q → q < 1 →
      (∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) ∨ (∀ᵐ ω ∂μ, ¬ (L.line q ω).Bounded 0))
    (symm : ∀ q : ℝ, 0 < q → q < 1/2 →
      ((∀ᵐ ω ∂μ, (L.line q ω).Bounded 0) ↔ (∀ᵐ ω ∂μ, (L.line (1-q) ω).Bounded 0)))
    (hn : ¬ L.NoPlateau) : ∃ a : ℝ, L.Plateau a := by
  have initial (q : ℝ) : ∀ᵐ ω ∂μ, (L.line q ω).x 0 = x ω := by
    simpa only [L.same] using hx
  refine ⟨_, L.plateau_of_not_noPlateau zeroOne symm meas (uniform meas hx) ?_ ?_ hn⟩
  · intro q hq hu
    exact drift (initial q) q (L.threshold q) hq hu
  · intro q hq hu
    exact reflected_drift (initial q) q (L.threshold q) hq hu

end IID
end PopStack
end
