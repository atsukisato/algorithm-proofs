module

public import PopStack.ZeroOne
public import Mathlib.Probability.Independence.Integration

/-!
# Nondegenerate initial fluctuations

Each site contributes +1 for a low label and −1 for a high label.
Induction on finite sets and independence of the new coordinate give
the second and fourth moments without a limit theorem.
-/

@[expose] public section
noncomputable section
namespace PopStack.IID
open Finset MeasureTheory ProbabilityTheory Filter

private def score (q y : ℝ) : ℝ :=
  (Set.Iic q).indicator 1 y - (Set.Ioi (1-q)).indicator 1 y

private def single (q : ℝ) (i : ℤ) (ω : Ω) : ℝ := score q (x ω i)

private theorem score_meas (q : ℝ) : Measurable (score q) :=
  (measurable_one.indicator measurableSet_Iic).sub (measurable_one.indicator measurableSet_Ioi)

private theorem single_meas (q : ℝ) (i : ℤ) : Measurable (single q i) :=
  (score_meas q).comp (label_preserving i).measurable

private theorem single_le (q : ℝ) (i : ℤ) (ω : Ω) : |single q i ω| ≤ 1 := by
  unfold single score
  simp only [Set.indicator, Pi.one_apply]
  split <;> split <;> norm_num

private theorem single_int (q : ℝ) (i : ℤ) (k : ℕ) :
    Integrable (fun ω => single q i ω ^ k) μ := by
  apply Integrable.of_bound ((single_meas q i).pow_const k).aestronglyMeasurable 1
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (single_le _ _ _)

private theorem single_indep (q : ℝ) : iIndepFun (single q) μ := by
  have h : iIndepFun (fun i ω => x ω i) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (label_preserving i).measurable)]
    simp_rw [fun i => (label_preserving i).map_eq]
    exact x_preserving.map_eq
  exact h.comp (fun _ => score q) (fun _ => score_meas q)

private theorem below_mass {q : ℝ} (hq : 0 < q) (hu : q < 1) (i : ℤ) :
    μ.real {ω | x ω i ≤ q} = q := by
  have hs : Set.Iic q ∩ Set.Ico 0 1 = Set.Icc 0 q := by
    ext y
    exact ⟨fun ⟨a,b,_⟩ => ⟨b,a⟩, fun ⟨a,b⟩ => ⟨b,a,b.trans_lt hu⟩⟩
  change μ.real ((fun ω => x ω i) ⁻¹' Set.Iic q) = _
  rw [(label_preserving i).measureReal_preimage measurableSet_Iic.nullMeasurableSet,
    unitLaw, measureReal_restrict_apply measurableSet_Iic, hs,
    Real.volume_real_Icc, sub_zero, max_eq_left hq.le]

private theorem single_moment {q : ℝ} (hq : 1/4 ≤ q) (hu : q < 1/2)
    (i : ℤ) (k : ℕ) (hk : 0 < k) :
    (∫ ω, single q i ω ^ k ∂μ) = q + (-1)^k*q := by
  let A := {ω | x ω i ≤ q}
  let B := {ω | 1-q < x ω i}
  have ha : MeasurableSet A := measurableSet_le (label_preserving i).measurable measurable_const
  have hb : MeasurableSet B := measurableSet_lt measurable_const (label_preserving i).measurable
  have hma : μ.real A = q := below_mass (by linarith) (by linarith) _
  have hmb : μ.real B = q := by
    have e : B = {ω | x ω i ≤ 1-q}ᶜ := by ext; simp [B]
    rw [e, probReal_compl_eq_one_sub (measurableSet_le (label_preserving i).measurable
      measurable_const), below_mass (by linarith) (by linarith)]
    ring
  have he (ω : Ω) : single q i ω ^ k =
      A.indicator (1 : Ω → ℝ) ω + (-1)^k * B.indicator (1 : Ω → ℝ) ω := by
    simp only [single, score, A, B, Set.indicator, Set.mem_Iic, Set.mem_Ioi, Set.mem_ofPred_eq,
      Pi.one_apply]
    split <;> split <;> first | exfalso; linarith | simp [hk.ne']
  simp_rw [he]
  have ia : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator ha
  have ib : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hb
  rw [integral_add ia (ib.const_mul _), integral_const_mul,
    integral_indicator_one ha, integral_indicator_one hb, hma, hmb]

private def total (q : ℝ) (W : Finset ℤ) (ω : Ω) : ℝ := ∑ i ∈ W, single q i ω

private theorem total_int (q : ℝ) (W : Finset ℤ) (k : ℕ) :
    Integrable (fun ω => total q W ω ^ k) μ := by
  have hm : Measurable (total q W) := measurable_fun_sum W (fun i _ => single_meas q i)
  apply Integrable.of_bound (hm.pow_const k).aestronglyMeasurable ((W.card : ℝ)^k)
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s := W) (fun i _ => single_le q i ω)

private theorem powers_indep (q : ℝ) {W : Finset ℤ} {i : ℤ} (hi : i ∉ W) (k l : ℕ) :
    IndepFun (fun ω => total q W ω ^ k) (fun ω => single q i ω ^ l) μ := by
  have h : IndepFun (total q W) (single q i) μ := by
    have e : total q W = ∑ j ∈ W, single q j := by ext; simp [total]
    rw [e]
    exact (single_indep q).indepFun_finsetSum_of_notMem (single_meas q) hi
  exact h.comp (φ := fun y => y ^ k) (ψ := fun y => y ^ l) (by fun_prop) (by fun_prop)

private theorem cross_int (q : ℝ) {W : Finset ℤ} {i : ℤ} (hi : i ∉ W) (k l : ℕ) :
    Integrable (fun ω => total q W ω ^ k * single q i ω ^ l) μ :=
  (powers_indep q hi k l).integrable_mul (total_int _ _ _) (single_int _ _ _)

private theorem cross_moment {q : ℝ} (hq : 1/4 ≤ q) (hu : q < 1/2)
    {W : Finset ℤ} {i : ℤ} (hi : i ∉ W) (k l : ℕ) (hl : 0 < l) :
    (∫ ω, total q W ω ^ k * single q i ω ^ l ∂μ) =
    (∫ ω, total q W ω ^ k ∂μ) * (q + (-1)^l*q) := by
  rw [(powers_indep q hi k l).integral_fun_mul_eq_mul_integral
    (total_int _ _ _).aestronglyMeasurable (single_int _ _ _).aestronglyMeasurable,
    single_moment hq hu _ _ hl]

private theorem second {q : ℝ} (hq : 1/4 ≤ q) (hu : q < 1/2) (W : Finset ℤ) :
    (∫ ω, total q W ω ^ 2 ∂μ) = W.card * (2*q) := by
  induction W using Finset.induction_on with
  | empty => simp [total]
  | @insert i W hi ih =>
    have e (ω : Ω) : total q (insert i W) ω ^ 2 =
        total q W ω ^ 2 + (2 * (total q W ω ^ 1 * single q i ω ^ 1) + single q i ω ^ 2) := by
      rw [total, sum_insert hi, ← total]
      ring
    simp_rw [e]
    have hi' := (cross_int q hi 1 1).const_mul (2:ℝ)
    have h₂ := single_int q i 2
    rw [integral_add (total_int q W 2) (hi'.fun_add h₂), integral_add hi' h₂,
      integral_const_mul, cross_moment hq hu hi 1 1 (by decide), ih,
      single_moment hq hu _ _ (by decide), card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

set_option maxHeartbeats 800000 in
private theorem fourth {q : ℝ} (hq : 1/4 ≤ q) (hu : q < 1/2) (W : Finset ℤ) :
    (∫ ω, total q W ω ^ 4 ∂μ) =
      W.card * (2*q) + 3*W.card*((W.card : ℝ)-1)*(2*q)^2 := by
  induction W using Finset.induction_on with
  | empty => simp [total]
  | @insert i W hi ih =>
    have e (ω : Ω) : total q (insert i W) ω ^ 4 =
        total q W ω ^ 4 + (4 * (total q W ω ^ 3 * single q i ω ^ 1) +
        (6 * (total q W ω ^ 2 * single q i ω ^ 2) +
        (4 * (total q W ω ^ 1 * single q i ω ^ 3) + single q i ω ^ 4))) := by
      rw [total, sum_insert hi, ← total]
      ring
    simp_rw [e]
    have h₁ := (cross_int q hi 3 1).const_mul (4:ℝ)
    have h₂ := (cross_int q hi 2 2).const_mul (6:ℝ)
    have h₃ := (cross_int q hi 1 3).const_mul (4:ℝ)
    have h₄ := single_int q i 4
    rw [integral_add (total_int q W 4) (h₁.fun_add (h₂.fun_add (h₃.fun_add h₄))),
      integral_add h₁ (h₂.fun_add (h₃.fun_add h₄)), integral_add h₂ (h₃.fun_add h₄),
      integral_add h₃ h₄, integral_const_mul, integral_const_mul, integral_const_mul, ih,
      cross_moment hq hu hi 3 1 (by decide), cross_moment hq hu hi 2 2 (by decide),
      cross_moment hq hu hi 1 3 (by decide), second hq hu,
      single_moment hq hu _ _ (by decide), card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

/-- Signed initial imbalance at symmetric thresholds, normalized by the
square root of the interval length. -/
def imbalance (L : LineLaw μ) (q : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (((L.line q ω).lowCount 0 0 ((m:ℤ)^160) : ℝ) +
    (L.line (1-q) ω).lowCount 0 0 ((m:ℤ)^160) - (m:ℝ)^160) / (m:ℝ)^80

private def block (m : ℕ) := Ioc 0 ((m:ℤ)^160)

private theorem card_block (m : ℕ) : ((block m).card : ℝ) = (m:ℝ)^160 := by
  rw [block, Int.card_Ioc, sub_zero, ← Nat.cast_pow, Int.toNat_natCast, Nat.cast_pow]

private theorem imbalance_eq (L : LineLaw μ) (q : ℝ) (m : ℕ) (ω : Ω) :
    imbalance L q m ω =
      (∑ i ∈ block m, score q ((L.line 0 ω).x 0 i)) / (m:ℝ)^80 := by
  have eq (y : ℝ) : score q y =
      (if y ≤ q then 1 else 0) + (if y ≤ 1-q then 1 else 0) - 1 := by
    simp only [score, Set.indicator, Pi.one_apply, Set.mem_Iic, Set.mem_Ioi, ← not_le]
    split <;> split <;> simp_all
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, sum_boole, sum_boole, sum_const, nsmul_eq_mul, mul_one,
    card_block]
  unfold imbalance ThresholdLine.lowCount
  rw [L.same q, L.same (1-q), L.threshold, L.threshold]
  rfl

theorem imbalance_meas (L : LineLaw μ) (h : ∀ i, Measurable (fun ω => (L.line 0 ω).x 0 i))
    (q : ℝ) (m k : ℕ) : Measurable (fun ω => imbalance L q m ω ^ k) := by
  simp_rw [imbalance_eq]
  exact ((measurable_fun_sum _ (fun i _ => (score_meas q).comp (h i))).div_const _).pow_const _

private theorem ae_power (L : LineLaw μ) (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (q : ℝ) (m k : ℕ) :
    (fun ω => imbalance L q m ω ^ k) =ᵐ[μ]
      (fun ω => total q (block m) ω ^ k / ((m:ℝ)^80)^k) := by
  filter_upwards [hx] with ω h
  rw [imbalance_eq, h, div_pow]
  rfl

theorem imbalance_integrable (L : LineLaw μ) (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (q : ℝ) (m k : ℕ) : Integrable (fun ω => imbalance L q m ω ^ k) μ :=
  ((total_int q (block m) k).div_const _).congr (ae_power L hx q m k).symm

private theorem fourth_bound {a n : ℝ} (h : 0 ≤ a) (ha : a ≤ 1) (hn : 1 ≤ n) :
    (n*a+3*n*(n-1)*a^2)/n^2 ≤ 3 := by
  rw [div_le_iff₀ (pow_pos (by linarith : 0 < n) _)]
  have hn' : 0 ≤ n := by linarith
  have hn'' : 0 ≤ n-1 := by linarith
  have e := mul_le_mul_of_nonneg_left (pow_le_one₀ h ha (n := 2))
    (show 0 ≤ 3*n*(n-1) by positivity)
  linarith only [e, hn', mul_le_mul_of_nonneg_left ha hn']

theorem moments (L : LineLaw μ) (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    {q : ℝ} {m : ℕ} (hq : 1/4 ≤ q) (hu : q < 1/2) (hm : 0 < m) :
    Integrable (fun ω => imbalance L q m ω ^ 2) μ ∧
    Integrable (fun ω => imbalance L q m ω ^ 4) μ ∧
    1/2 ≤ (∫ ω, imbalance L q m ω ^ 2 ∂μ) ∧
    (∫ ω, imbalance L q m ω ^ 4 ∂μ) ≤ 3 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : (1:ℝ) ≤ (m:ℝ)^160 := one_le_pow₀ hp
  have h₂ : ((m:ℝ)^80)^2 = (m:ℝ)^160 := by rw [← pow_mul]
  refine ⟨imbalance_integrable L hx _ _ _,imbalance_integrable L hx _ _ _,?_,?_⟩
  · rw [integral_congr_ae (ae_power L hx _ _ 2), integral_div, second hq hu, card_block, h₂,
      mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    linarith
  · have h₄ : ((m:ℝ)^80)^4 = ((m:ℝ)^160)^2 := by rw [← pow_mul, ← pow_mul]
    rw [integral_congr_ae (ae_power L hx _ _ 4), integral_div, fourth hq hu, card_block, h₄]
    exact fourth_bound (by linarith) (by linarith) h₁

end PopStack.IID
end
end
