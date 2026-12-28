module

public import PopStack.WindowLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Averaging the pointwise fourth-moment obstruction

The integral version only needs measurability of aggregate quantities.
No measurable choice of the late time in the balance identity is required. -/
@[expose] public section
namespace PopStack
open MeasureTheory

theorem integral_impossible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} (hm : 3072 < m) (w : Ω → Window)
    (hv : ∀ᵐ ω ∂μ, (w ω).Valid) (hp : ∀ᵐ ω ∂μ, (w ω).Profiles m)
    (i₂ : Integrable (fun ω => (w ω).initial^2) μ)
    (i₄ : Integrable (fun ω => (w ω).initial^4) μ)
    (im : Integrable (fun ω => (w ω).mass) μ)
    (ic : Integrable (fun ω => (w ω).cost) μ)
    (ie : Integrable (fun ω => (w ω).exceptional) μ)
    (h₂ : 1/2 ≤ ∫ ω, (w ω).initial^2 ∂μ)
    (h₄ : (∫ ω, (w ω).initial^4 ∂μ) ≤ 3)
    (hmass : (∫ ω, (w ω).mass ∂μ) = 8)
    (hcost : (m:ℝ) * (∫ ω, (w ω).cost ∂μ) ≤ 39)
    (he : (m:ℝ)^97 * (∫ ω, (w ω).exceptional ∂μ) ≤ 1) : False := by
  have h : 3072 < (m:ℝ) := by exact_mod_cast hm
  have h1 : 1 ≤ (m:ℝ) := by linarith
  have h0 : 0 ≤ (m:ℝ) := by linarith
  have il := i₂.const_mul (16 * (m:ℝ))
  have iA := (ic.const_mul (m:ℝ)).add (integrable_const (μ := μ) (192:ℝ))
  have iB := ie.const_mul (9 * (m:ℝ)^97)
  have iC := ((integrable_const (μ := μ) (8:ℝ)).sub im).const_mul (m:ℝ)
  have ir := (i₄.const_mul (m:ℝ)).add (((iA.add iB).add iC).const_mul 64)
  have s := integral_mono_ae il ir (by
    filter_upwards [hv,hp] with ω v p
    dsimp
    linarith only [mul_le_mul_of_nonneg_left (Window.quartic v) h0,
      Window.loss_bound h1 v p])
  simp only [Pi.add_def,Pi.sub_def] at s iA iC
  have iD := iA.add iB
  simp only [Pi.add_def] at iD
  have iE := iD.add iC
  simp only [Pi.add_def] at iE
  rw [integral_add (i₄.const_mul (m:ℝ)) (iE.const_mul 64),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add iD iC,
    integral_add iA iB,integral_add (ic.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub (integrable_const _) im,hmass] at s
  simp only [integral_const,probReal_univ,one_smul] at s
  linarith only [s,h,hcost,he,mul_le_mul_of_nonneg_left h₂ h0,mul_le_mul_of_nonneg_left h₄ h0]

end PopStack
end
