module

public import PopStack.Field

/-!
# Expectation estimates for the four cuts

The translated and reflected samples all have the original distribution.
Their normalized counts consequently have mean one without any need for
independence. The expected final imbalance and all four strip costs vanish
on the square-root scale.
-/

@[expose] public section
noncomputable section
namespace PopStack.IID
open MeasureTheory Filter

/-- Summing one observable over the four copies of the line. -/
theorem bad_mean (m : ℕ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (totalBad m f) μ ∧
      (∫ ω, totalBad m f ω ∂μ) = 4 * ∫ ω, f ω ∂μ := by
  have hi (i : Fin 4) : Integrable (fun ω => f (transform m i ω)) μ :=
    (transform_preserving m i).integrable_comp_of_integrable hf
  have he (i : Fin 4) : (∫ ω, f (transform m i ω) ∂μ) = ∫ ω, f ω ∂μ := by
    have h := transform_preserving m i
    rw [← integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable f (μ.map (transform m i)) by
        rw [h.map_eq]; exact hf.aestronglyMeasurable), h.map_eq]
  unfold totalBad
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

variable {L : LineLaw μ} {a : ℝ} {m : ℕ}

private theorem size (m k : ℕ) : ((Finset.Ioc 0 ((m:ℤ)^k)).card : ℝ) = (m:ℝ)^k := by
  rw [Int.card_Ioc, sub_zero, ← Nat.cast_pow, Int.toNat_natCast, Nat.cast_pow]

private def mass0 (L : LineLaw μ) (a : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  L.settledCount (Finset.Ioc 0 ((m:ℤ)^72)) (Set.Ioc a (wideQ a m)) ω / (m:ℝ)^8 +
  L.settledCount (Finset.Ioc 0 ((m:ℤ)^112)) (Set.Ioc a (fineQ a m)) ω / (m:ℝ)^16

private theorem mass_mean (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2) :
    Integrable (mass0 L a m) μ ∧ (∫ ω, mass0 L a m ω ∂μ) = 2 := by
  obtain ⟨hb,hbc⟩ := scales a hm
  have hc := hb.trans_le hbc
  have hw' : wideQ a m ≤ 1-a := by linarith [h.small]
  have hi := (L.settled_integrable h (Finset.Ioc 0 ((m:ℤ)^72))
    (measurableSet_Ioc (a:=a) (b:=wideQ a m))).div_const ((m:ℝ)^8)
  have hj := (L.settled_integrable h (Finset.Ioc 0 ((m:ℤ)^112))
    (measurableSet_Ioc (a:=a) (b:=fineQ a m))).div_const ((m:ℝ)^16)
  refine ⟨hi.fun_add hj, ?_⟩
  unfold mass0
  rw [integral_add hi hj, integral_div, integral_div,
    L.settled_mean h _ le_rfl hc.le hw', L.settled_mean h _ le_rfl hb.le (hbc.trans hw'),
    size, size, wideQ, fineQ, add_sub_cancel_left, add_sub_cancel_left]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp
  ring

private def cost0 (L : LineLaw μ) (a : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (m:ℝ)^72 / (m:ℝ)^80 +
    L.strip (Finset.Ioc 0 ((m:ℤ)^112)) (fineQ a m) (wideQ a m) ω / (m:ℝ)^80 +
    6*((m:ℝ)/(m:ℝ)^80)

private theorem cost_arithmetic {z : ℝ} (hz : 1 ≤ z) :
    z * (z^72 / z^80 + (2 * z^112 * ((z^64)⁻¹ - (z^96)⁻¹)) / z^80 +
      6*(z/z^80)) ≤ 9 := by
  have hp : 0 < z := by linarith
  have e : z^112 * (z^64)⁻¹ = z^48 := by
    rw [show z^112 = z^48 * z^64 by ring, mul_inv_cancel_right₀ (by positivity)]
  have s : 2*z^112*((z^64)⁻¹ - (z^96)⁻¹) ≤ 2*z^48 := by
    rw [← e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
  rw [← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_right₀ hz (show 73 ≤ 80 by decide)
  have h2 := pow_le_pow_right₀ hz (show 49 ≤ 80 by decide)
  have h3 := pow_le_pow_right₀ hz (show 2 ≤ 80 by decide)
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left s hp.le]

private theorem cost_mean (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2) :
    Integrable (cost0 L a m) μ ∧ (m:ℝ) * (∫ ω, cost0 L a m ω ∂μ) ≤ 9 := by
  obtain ⟨hb,hbc⟩ := scales a hm
  let J := Finset.Ioc 0 ((m:ℤ)^112)
  have hi : Integrable (L.strip J (fineQ a m) (wideQ a m)) μ :=
    (L.initial_integrable h J measurableSet_Ioc).fun_add
      (L.settled_integrable h J measurableSet_Ioc)
  have hj := (integrable_const (μ:=μ) ((m:ℝ)^72 / (m:ℝ)^80)).fun_add (hi.div_const ((m:ℝ)^80))
  refine ⟨hj.fun_add (integrable_const _), ?_⟩
  unfold cost0
  rw [integral_add hj (integrable_const _), integral_add (integrable_const _) (hi.div_const _),
    integral_div _ (L.strip J _ _), L.strip_mean h _ hb.le hbc (by linarith [h.small])]
  simp only [integral_const, probReal_univ, one_smul, J, size, fineQ, wideQ, add_sub_add_left_eq_sub]
  exact cost_arithmetic (by exact_mod_cast hm)

private def last0 (L : LineLaw μ) (a : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  |L.finalImbalance 0 ((m:ℤ)^160) (fineQ a m) (1-fineQ a m) ω / (m:ℝ)^80|

private theorem last_arithmetic {z : ℝ} (hz : 1 ≤ z) :
    z * ((1 + 2*z^160*(z^96)⁻¹) / z^80) ≤ 3 := by
  have hp : 0 < z := by linarith
  have e : z^160 * (z^96)⁻¹ = z^64 := by
    rw [show z^160 = z^64 * z^96 by ring, mul_inv_cancel_right₀ (by positivity)]
  rw [mul_assoc 2, e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_right₀ hz (show 1 ≤ 80 by decide)
  have h2 := pow_le_pow_right₀ hz (show 65 ≤ 80 by decide)
  linarith only [h1,h2]

private theorem last_mean (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2) :
    Integrable (last0 L a m) μ ∧ (m:ℝ) * (∫ ω, last0 L a m ω ∂μ) ≤ 3 := by
  obtain ⟨hb,hbc⟩ := scales a hm
  refine ⟨((L.final_integrable h 0 _ _ _).div_const _).abs, ?_⟩
  have hlast := L.final_mean h 0 ((m:ℤ)^160) hb.le (hbc.trans hw.le)
  rw [size, fineQ, add_sub_cancel_left] at hlast
  simp only [last0, fineQ, abs_div, abs_of_nonneg (show 0 ≤ (m:ℝ)^80 by positivity)]
  rw [integral_div]
  exact le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlast (by positivity)) (by positivity))
    (last_arithmetic (by exact_mod_cast hm))

theorem field_means (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2) (bad : Ω → ℝ) :
    Integrable (fun ω => (field L a m bad ω).mass) μ ∧
    Integrable (fun ω => (field L a m bad ω).cost) μ ∧
    (∫ ω, (field L a m bad ω).mass ∂μ) = 8 ∧
    (m:ℝ) * (∫ ω, (field L a m bad ω).cost ∂μ) ≤ 39 := by
  obtain ⟨im,em⟩ := mass_mean h hm hw
  obtain ⟨ic,ec⟩ := cost_mean h hm hw
  obtain ⟨il,el⟩ := last_mean h hm hw
  obtain ⟨iM,eM⟩ := bad_mean m im
  obtain ⟨iC,eC⟩ := bad_mean m ic
  refine ⟨iM, il.fun_add iC, ?_, ?_⟩
  · change (∫ ω, totalBad m (mass0 L a m) ω ∂μ) = 8
    rw [eM, em]
    norm_num
  · change (m:ℝ) * (∫ ω, last0 L a m ω + totalBad m (cost0 L a m) ω ∂μ) ≤ 39
    rw [integral_add il iC, eC]
    linarith only [ec,el]

end PopStack.IID
end
end
