module

public import PopStack.IID
public import PopStack.AnchorsPool
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Uniform estimates for narrow bands of initial labels
-/
@[expose] public section
noncomputable section

namespace PopStack.Deviation

open Finset MeasureTheory ProbabilityTheory Filter Topology Real
open scoped Classical

open PopStack.IID


/-- A coordinate of the initial two-sided line. -/
def label (i : ℤ) (ω : Ω) : ℝ := x ω i

theorem label_meas (i : ℤ) : Measurable (label i) :=
  (measurable_pi_apply _).comp measurable_snd

theorem label_law (i : ℤ) : μ.map (label i) = unitLaw := by
  change μ.map ((fun z : ℤ → ℝ => z i) ∘ Prod.snd) = unitLaw
  rw [← Measure.map_map (measurable_pi_apply _) measurable_snd,
    μ, Measure.map_snd_prod, measure_univ, one_smul, productLaw, Measure.infinitePi_map_eval]

theorem label_indep : iIndepFun label μ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map label_meas]
  simp_rw [label_law]
  change μ.map Prod.snd = productLaw ℤ
  rw [μ, Measure.map_snd_prod, measure_univ, one_smul]

theorem interval_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    unitLaw.real (Set.Ioc a b) = b-a := by
  have hs : Set.Ioc a b ⊆ Set.Ico (0:ℝ) 1 := fun _ h =>
    ⟨ha.trans h.1.le, h.2.trans_lt hb⟩
  rw [unitLaw, measureReal_restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hs, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hab)]

/-- Number of labels in the measurable band A over the finite set J. -/
def hits (A : Set ℝ) (J : Finset ℤ) (ω : Ω) : ℝ :=
  ∑ i ∈ J, A.indicator 1 (label i ω)

theorem hits_eq_card (A : Set ℝ) (J : Finset ℤ) (ω : Ω) :
    hits A J ω = ((J.filter fun i => x ω i ∈ A).card : ℝ) := by
  simp only [hits, Set.indicator, Pi.one_apply, label]
  exact Finset.sum_boole _ _

theorem hits_meas {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ) :
    Measurable (hits A J) :=
  Finset.measurable_fun_sum J fun i _ => (measurable_one.indicator hA).comp (label_meas i)

private theorem one_factor {A : Set ℝ} (hA : MeasurableSet A) (t : ℝ) (i : ℤ) :
    (∫ ω, exp (t * A.indicator 1 (label i ω)) ∂μ) =
      1 + (exp t - 1) * unitLaw.real A := by
  let B := (label i) ⁻¹' A
  have hb : MeasurableSet B := hA.preimage (label_meas i)
  have he : μ.real B = unitLaw.real A := by
    rw [← label_law i, measureReal_def, measureReal_def, Measure.map_apply (label_meas i) hA]
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hb
  calc
    _ = ∫ ω, (1:ℝ) + (exp t-1) * B.indicator 1 ω ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        by_cases h : label i ω ∈ A <;> simp [Set.indicator, B, h]
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
        integral_indicator_one hb, he]
      simp

theorem hits_mgf {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ) (t : ℝ) :
    (∫ ω, exp (t * hits A J ω) ∂μ) =
      (1 + (exp t - 1) * unitLaw.real A)^J.card := by
  let f := fun _ : J => fun z : ℝ => exp (t * A.indicator 1 z)
  have hf (j : J) : Measurable (f j) :=
    (measurable_const.mul (measurable_one.indicator hA)).exp
  have hi := label_indep.precomp (g := fun j : J => (j:ℤ)) Subtype.val_injective
  have hp := hi.integral_fun_prod_comp (f := f)
    (fun j => (label_meas j).aemeasurable) (fun j => (hf j).aestronglyMeasurable)
  have he (ω : Ω) : exp (t * hits A J ω) = ∏ j : J, f j (label j ω) := by
    rw [hits,mul_sum,Real.exp_sum]
    exact (J.prod_coe_sort fun i => exp (t * A.indicator 1 (label i ω))).symm
  simp_rw [he]
  rw [hp]
  simp only [f, one_factor hA, prod_const, card_univ, Fintype.card_coe]

private theorem hits_integrable {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ)
    {t : ℝ} (ht : t ≤ 1) :
    Integrable (fun ω => exp (t * hits A J ω)) μ := by
  apply Integrable.of_bound ((measurable_const.mul (hits_meas hA J)).exp.aestronglyMeasurable)
    (exp (J.card:ℝ))
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, Pi.mul_apply, hits_eq_card]
    exact (mul_le_of_le_one_left (by positivity) ht).trans
      (Nat.cast_le.mpr (card_filter_le _ _))


/-- Markov at either sign of the tilt. A Taylor estimate introduces the
mean, not the length, as the variance proxy. -/
theorem tilted_count {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ)
    {t : ℝ} (ht : |t| ≤ 1) (T : ℝ) :
    μ.real {ω | T ≤ t * (hits A J ω - unitLaw.real A * J.card)} ≤
      exp (t^2 * (unitLaw.real A * J.card) - T) := by
  let p := unitLaw.real A
  have hp : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    exact (measureReal_mono (μ := unitLaw) (Set.subset_univ A)).trans (probReal_univ.le)
  have hx : exp t - 1 ≤ t+t^2 := by
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]
  have hpos : 0 ≤ 1 + (exp t-1)*p := by
    linarith only [hp1,mul_nonneg (exp_pos t).le hp]
  have hbound : 1 + (exp t-1)*p ≤ exp ((t+t^2)*p) := by
    linarith only [mul_le_mul_of_nonneg_right hx hp, add_one_le_exp ((t+t^2)*p)]
  let u := T + t*(p * J.card)
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => (exp_pos _).le)
    (hits_integrable hA J (abs_le.mp ht).2) (exp u)
  have hs : {ω | T ≤ t * (hits A J ω - unitLaw.real A * J.card)} ⊆
      {ω | exp u ≤ exp (t * hits A J ω)} := by
    intro ω h
    change T ≤ t * (hits A J ω - p*J.card) at h
    apply exp_le_exp.mpr
    unfold u
    linarith
  apply le_of_mul_le_mul_left _ (exp_pos u)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hs) (exp_pos _).le).trans
    (hm.trans ?_)
  rw [hits_mgf hA J t, ← Real.exp_add]
  refine (pow_le_pow_left₀ hpos hbound J.card).trans ?_
  rw [← Real.exp_nat_mul]
  apply le_of_eq
  congr 1
  unfold u p
  ring

/-- A deviation d from the mean in either direction. -/
theorem hits_deviation {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (d : ℝ) :
    μ.real {ω | d ≤ |hits A J ω - unitLaw.real A * J.card|} ≤
      2 * exp (t^2 * (unitLaw.real A * J.card) - t*d) := by
  let f := fun ω => hits A J ω - unitLaw.real A * J.card
  let above := {ω | t*d ≤ t * f ω}
  let below := {ω | t*d ≤ -t * f ω}
  have he : {ω | d ≤ |f ω|} ⊆ above ∪ below := by
    intro ω h
    change d ≤ |f ω| at h
    rcases le_abs.mp h with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h ht)
    · exact Or.inr (by
        change t*d ≤ -t * f ω
        linarith only [mul_le_mul_of_nonneg_left h ht])
  have hp := tilted_count hA J (t := t) (by rwa [abs_of_nonneg ht]) (t*d)
  have hn := tilted_count hA J (t := -t) (by rwa [abs_neg,abs_of_nonneg ht]) (t*d)
  rw [neg_sq] at hn
  rw [two_mul]
  exact (measureReal_mono (μ := μ) he).trans
    ((measureReal_union_le above below).trans (add_le_add hp hn))

/-- If the expected count of a subinterval is at most R, the error
allowance R/m has a tail controlled by R rather than by the full length. -/
theorem scaled_deviation {A : Set ℝ} (hA : MeasurableSet A) (J : Finset ℤ)
    {m R : ℝ} (hm : 1 ≤ m) (hR : unitLaw.real A * J.card ≤ R) :
    μ.real {ω | R/m ≤ |hits A J ω - unitLaw.real A * J.card|} ≤
      2 * exp (-(R / (4*m^2))) := by
  have hm0 : 0 < m := by linarith
  have ht : 1/(2*m) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine (hits_deviation hA J (by positivity) ht (R/m)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hi := mul_le_mul_of_nonneg_left hR (sq_nonneg (1/(2*m)))
  have he : (1/(2*m))^2 * R - 1/(2*m)*(R/m) = -(R/(4*m^2)) := by
    field_simp
    ring
  linarith only [hi, he]


/-- A numerical band count test specified in advance. The allowance is
R divided by d, and R majorizes the expected count. -/
structure Test where
  band : Set ℝ
  sites : Finset ℤ
  R : ℝ
  d : ℝ

namespace Test

def Valid (T : Test) (m : ℝ) : Prop :=
  MeasurableSet T.band ∧ 1 ≤ T.d ∧
  unitLaw.real T.band * T.sites.card ≤ T.R ∧ m*T.d^2 ≤ T.R

def failure (T : Test) : Set Ω :=
  {ω | T.R/T.d ≤ |hits T.band T.sites ω - unitLaw.real T.band * T.sites.card|}

theorem failure_bound {T : Test} {m : ℝ} (hv : T.Valid m) :
    μ.real T.failure ≤ 2 * exp (-(1/4)*m) := by
  obtain ⟨hA,hd,hR,hr⟩ := hv
  apply (scaled_deviation hA T.sites hd hR).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have hd0 : 0 < T.d := by linarith
  rw [neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  linarith only [hr]

/-- A slice of width b−a in a subinterval J. The reference count R is
computed using the full window length. -/
def slice (m a b : ℝ) (L : ℕ) (J : Finset ℤ) : Test :=
  ⟨Set.Ioc a b, J, (b-a)*L, m⟩

theorem slice_valid {m a b : ℝ} {L : ℕ} {J : Finset ℤ} (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hlen : J.card ≤ L)
    (hlarge : m^3 ≤ (b-a)*L) : (slice m a b L J).Valid m := by
  refine ⟨measurableSet_Ioc,hm,?_,?_⟩
  · simp only [slice,interval_mass ha hab hb]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) (sub_nonneg.mpr hab)
  · change m*m^2 ≤ (b-a)*L
    rwa [← pow_succ']

theorem slice_ok {m a b : ℝ} {L : ℕ} {J : Finset ℤ} {ω : Ω}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (h : ω ∉ (slice m a b L J).failure) :
    hits (Set.Ioc a b) J ω ≤ (b-a)*J.card + (b-a)*L/m := by
  simp only [failure, Set.mem_ofPred_eq, slice, interval_mass ha hab hb, not_le, abs_lt] at h
  linarith only [h.2]

/-- Relative error one half, for the witness pool and the probes. -/
def relative (a b : ℝ) (J : Finset ℤ) : Test :=
  ⟨Set.Ioc a b, J, (b-a)*J.card, 2⟩

theorem relative_valid {m a b : ℝ} {J : Finset ℤ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < 1) (hlarge : 4*m ≤ (b-a)*J.card) :
    (relative a b J).Valid m := by
  refine ⟨measurableSet_Ioc,by norm_num [relative],?_,?_⟩
  · simp only [relative, interval_mass ha hab hb, le_refl]
  · change m*2^2 ≤ (b-a)*J.card
    linarith

theorem relative_ok {a b : ℝ} {J : Finset ℤ} {ω : Ω} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < 1) (h : ω ∉ (relative a b J).failure) :
    (b-a)*J.card/2 < hits (Set.Ioc a b) J ω ∧
      hits (Set.Ioc a b) J ω < 2*((b-a)*J.card) := by
  simp only [failure, Set.mem_ofPred_eq, relative, interval_mass ha hab hb, not_le, abs_lt] at h
  constructor <;> linarith

end Test

/-- Uniform event for a family of tests of different widths and lengths. -/
def anyFailure (tests : Finset Test) : Set Ω := ⋃ T ∈ tests, T.failure

theorem family_bound {tests : Finset Test} {m : ℝ}
    (h : ∀ T ∈ tests, T.Valid m) :
    μ.real (anyFailure tests) ≤ (tests.card:ℝ) * (2 * exp (-(1/4)*m)) := by
  apply (measureReal_biUnion_finset_le tests Test.failure).trans
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s := tests) fun T ht => Test.failure_bound (h T ht))

/-- An exponential tail survives any polynomial number of choices and
any fixed polynomial multiplier. -/
theorem polynomial_tail {f : ℕ → ℝ} (d k : ℕ) (C c : ℝ) (hc : 0 < c)
    (h0 : ∀ m, 0 ≤ f m)
    (h : ∀ᶠ m : ℕ in atTop, f m ≤ (m:ℝ)^d * (C * exp (-c*m))) :
    Tendsto (fun m : ℕ => (m:ℝ)^k * f m) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k+d:ℕ) : ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT : Tendsto (fun m : ℕ => C * ((m:ℝ)^(k+d) * exp (-c*m))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, mul_zero] using ht.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hT (Eventually.of_forall fun m => mul_nonneg (by positivity) (h0 m)) ?_
  filter_upwards [h] with m hm
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (m:ℝ)^k)).trans (le_of_eq (by ring))

theorem simultaneous_limit {tests : ℕ → Finset Test} (d k : ℕ)
    (size : ∀ᶠ m : ℕ in atTop, (tests m).card ≤ m^d)
    (valid : ∀ᶠ m : ℕ in atTop, ∀ T ∈ tests m, T.Valid m) :
    Tendsto (fun m : ℕ => (m:ℝ)^k * μ.real (anyFailure (tests m))) atTop (𝓝 0) := by
  refine polynomial_tail d k 2 (1/4) (by norm_num) (fun _ => measureReal_nonneg) ?_
  filter_upwards [size, valid] with m hs hv
  exact (family_bound hv).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (by positivity))


/-! ## Arbitrarily long intervals to the left of a cut -/

private theorem geometric_union (A : ℕ → Set Ω) {u r : ℝ} (hu : 0 ≤ u)
    (hr : 0 ≤ r) (hr' : r < 1) (h : ∀ n, μ.real (A n) ≤ u*r^n) :
    μ.real (⋃ n, A n) ≤ u * (1-r)⁻¹ := by
  have hs := (hasSum_geometric_of_lt_one hr hr').mul_left u
  have hm : μ (⋃ n, A n) ≤ ENNReal.ofReal (u * (1-r)⁻¹) := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
    apply (measure_iUnion_le A).trans
    apply tsum_le_tsum
    intro n
    have hx := ENNReal.ofReal_le_ofReal (h n)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hx
  rw [measureReal_def]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [ENNReal.toReal_ofReal (mul_nonneg hu (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)))] at hh

theorem lower_mass {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) : unitLaw.real (Set.Iic q) = q := by
  have he : Set.Iic q ∩ Set.Ico (0:ℝ) 1 = Set.Icc 0 q := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_lt hq'⟩⟩
  rw [unitLaw, measureReal_restrict_apply measurableSet_Iic, he, Real.volume_real_Icc,
    sub_zero, max_eq_left hq]

/-- A drift violation at any length at least m, with the right endpoint i
held fixed. There is no restriction on how far to the left it extends. -/
def driftFailure (q ρ : ℝ) (i : ℤ) (m : ℕ) :=
  ⋃ j : ℕ, {ω | (q+ρ) * ((m+j : ℕ):ℝ) ≤
    hits (Set.Iic q) (Ioc (i - ((m+j : ℕ):ℤ)) i) ω}

private theorem left_tail {q ρ : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (i : ℤ) (h : ℕ) :
    μ.real {ω | (q+ρ) * (h:ℝ) ≤ hits (Set.Iic q) (Ioc (i-(h:ℤ)) i) ω} ≤
      2 * exp (-(ρ^2/4)*h) := by
  let J := Ioc (i-(h:ℤ)) i
  have hc : J.card = h := by simp [J, Int.card_Ioc]
  have ht : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hp, one_mul]; exact hp'
  have hb : unitLaw.real (Set.Iic q) * J.card ≤ (h:ℝ) := by
    rw [hc,lower_mass hq hq']
    exact mul_le_of_le_one_left (by positivity) hq'.le
  have hh := scaled_deviation measurableSet_Iic J ht hb
  rw [hc, lower_mass hq hq',
    show -((h:ℝ) / (4*(1/ρ)^2)) = -(ρ^2/4)*h by field_simp] at hh
  refine (measureReal_mono (μ := μ) ?_).trans hh
  intro ω hω
  change (q+ρ) * (h:ℝ) ≤ hits (Set.Iic q) J ω at hω
  change (h:ℝ)/(1/ρ) ≤ |hits (Set.Iic q) J ω - q*h|
  rw [div_div_eq_mul_div,div_one]
  apply le_abs.mpr
  left
  linarith

theorem drift_bound {q ρ : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (i : ℤ) (m : ℕ) :
    μ.real (driftFailure q ρ i m) ≤
      (2*exp (-(ρ^2/4)*m)) * (1-exp (-(ρ^2/4)))⁻¹ := by
  unfold driftFailure
  apply geometric_union _ (by positivity) (exp_pos _).le
    (by rw [exp_lt_one_iff]; exact neg_neg_of_pos (by positivity))
  intro j
  refine (left_tail hq hq' hp hp' i (m+j)).trans (le_of_eq ?_)
  rw [Nat.cast_add, mul_add, Real.exp_add, mul_comm _ (j:ℝ),
    Real.exp_nat_mul, mul_assoc]


/-! ## Controlling the first reversal by two separated bands -/

private theorem rise_between (f : ℤ → ℝ) {i j : ℤ} (hij : i ≤ j) (hlt : f i < f j) :
    ∃ c, i ≤ c ∧ c < j ∧ f c < f (c+1) := by
  have hn : i ≠ j := fun h => (lt_irrefl _) (h ▸ hlt)
  by_cases h : f (j-1) < f j
  · exact ⟨j-1,by omega,by omega,by simpa using h⟩
  obtain ⟨c,hl,hr,hc⟩ := rise_between f (i := i) (j := j-1)
    (by omega) (hlt.trans_le (le_of_not_gt h))
  exact ⟨c,hl,by omega,hc⟩
termination_by (j-i).toNat
decreasing_by omega

private theorem site_of_positive {A : Set ℝ} {J : Finset ℤ} {ω : Ω}
    (h : 0 < hits A J ω) : ∃ i ∈ J, x ω i ∈ A := by
  rw [hits_eq_card, Nat.cast_pos] at h
  obtain ⟨i,hi⟩ := card_pos.mp h
  exact ⟨i,mem_filter.mp hi⟩

/-- No initial ascent strictly inside a consecutive block of 2n sites. -/
def noRise (a : ℤ) (n : ℕ) : Set Ω :=
  {ω | ¬∃ c : ℤ, a < c ∧ c < a+2*n ∧ x ω c < x ω (c+1)}

/-- Two counting tests suffice to exclude a long decreasing block. This
avoids any appeal to a distribution for the initial run lengths. -/
theorem noRise_bound (a : ℤ) (n : ℕ) :
    μ.real (noRise a n) ≤ 4 * exp (-((n:ℝ)/64)) := by
  let L := Ioc a (a+n)
  let R := Ioc (a+n) (a+2*n)
  let B := Test.relative 0 (1/4) L
  let C := Test.relative (1/2) (3/4) R
  have hl : L.card = n := by unfold L; rw [Int.card_Ioc]; omega
  have hr : R.card = n := by unfold R; rw [Int.card_Ioc]; omega
  have hx : noRise a n ⊆ B.failure ∪ C.failure := by
    intro ω he
    by_contra hn
    have hb : ω ∉ B.failure := fun h => hn (Or.inl h)
    have hc : ω ∉ C.failure := fun h => hn (Or.inr h)
    have h1 := (Test.relative_ok (by norm_num) (by norm_num) (by norm_num) hb).1
    have h2 := (Test.relative_ok (by norm_num) (by norm_num) (by norm_num) hc).1
    obtain ⟨i,hi,hy⟩ := site_of_positive (lt_of_le_of_lt (by norm_num; positivity) h1)
    obtain ⟨j,hj,hz⟩ := site_of_positive (lt_of_le_of_lt (by norm_num; positivity) h2)
    obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
    obtain ⟨c,hci,hcj,hd⟩ := rise_between (x ω) (hi2.trans hj1.le)
      (hy.2.trans_lt ((by norm_num : (1:ℝ)/4 < 1/2).trans hz.1))
    exact he ⟨c,hi1.trans_le hci,hcj.trans_le hj2,hd⟩
  have hb : B.Valid ((n:ℝ)/16) :=
    Test.relative_valid (by norm_num) (by norm_num) (by norm_num)
      (by rw [hl]; linarith)
  have hc : C.Valid ((n:ℝ)/16) :=
    Test.relative_valid (by norm_num) (by norm_num) (by norm_num)
      (by rw [hr]; linarith)
  refine ((measureReal_mono (μ := μ) hx).trans (measureReal_union_le _ _)).trans ?_
  refine (add_le_add (Test.failure_bound hb) (Test.failure_bound hc)).trans ?_
  rw [show -(1/4)*((n:ℝ)/16) = -((n:ℝ)/64) by ring]
  linarith


/-! ## A common event for all thresholds and all future times -/

def halfBlock (ρ : ℝ) (m : ℕ) : ℕ := ⌊ρ * m / 4⌋₊

def localBad (q ρ : ℝ) (m : ℕ) (i : ℤ) : Set Ω :=
  driftFailure q ρ i m ∪
  (noRise i (halfBlock ρ m) ∪ noRise (i - 2 * halfBlock ρ m) (halfBlock ρ m))

private theorem block_bounds {ρ : ℝ} {m : ℕ} (hm : 8 ≤ ρ * m) :
    ρ*m/8 ≤ (halfBlock ρ m : ℝ) ∧ 4*(halfBlock ρ m : ℝ) ≤ ρ*m := by
  unfold halfBlock
  constructor
  · linarith only [hm,Nat.lt_floor_add_one (ρ*m/4)]
  · linarith only [Nat.floor_le (by linarith : 0 ≤ ρ*m/4)]

/-- Convert the no-failure event into the hypotheses on the first
pass used by the probe and immigrant bounds. The same event works
simultaneously for lines with every threshold below q. -/
theorem good_cut {q ρ : ℝ} {m : ℕ} {i : ℤ} {ω : Ω} (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (hq : q+2*ρ ≤ 1/2) (hm : 8 ≤ ρ*m) (hok : ω ∉ localBad q ρ m i)
    (w : ThresholdLine) (init : w.x 0 = x ω) (hw : w.q ≤ q) :
    w.GoodCut m i ∧ (∀ p : Tracks w.x,
      (∀ z ≤ i, p.pos 1 z ≤ i+m) ∧ i ≤ p.pos 1 i + m) := by
  let n := halfBlock ρ m
  have hd : ω ∉ driftFailure q ρ i m := fun h => hok (Or.inl h)
  have hr : ω ∉ noRise i n := fun h => hok (Or.inr (Or.inl h))
  have hl : ω ∉ noRise (i - 2*n) n := fun h => hok (Or.inr (Or.inr h))
  obtain ⟨c,hic,hci,hx⟩ := of_not_not hr
  obtain ⟨a,hai,hia,hy⟩ := of_not_not hl
  rw [← init] at hx hy
  have hB : 4*(n:ℝ) ≤ ρ*m := (block_bounds hm).2
  have hρ : ρ*(m:ℝ) ≤ m := mul_le_of_le_one_left (by positivity) hp'
  have hn : 4*(n:ℤ) ≤ (m:ℤ) := by exact_mod_cast hB.trans hρ
  have hgain : 2 * (w.H 1 i - w.H 0 i) ≤ 4 * (n:ℤ) := by
    have hs := w.stable 0 c hx
    rw [zero_add] at hs
    have h0 := (w.span 0 i c hic.le).2.1
    have h1 := (w.span 1 i c hic.le).1
    omega
  constructor
  · refine ⟨hgain.trans hn, ?_⟩
    intro j hj
    let s := (i-j-m).toNat
    have hlen : ((m+s:ℕ):ℤ) = i-j := by unfold s; omega
    have hlo : hits (Set.Iic q) (Ioc (i-((m+s:ℕ):ℤ)) i) ω < (q+ρ)*((m+s:ℕ):ℝ) :=
      lt_of_not_ge fun h => hd (Set.mem_iUnion.mpr ⟨s,h⟩)
    rw [hlen,show i-(i-j) = j by omega,hits_eq_card] at hlo
    have hsub : ((Ioc j i).filter fun z => w.x 0 z ≤ w.q) ⊆
        ((Ioc j i).filter fun z => x ω z ∈ Set.Iic q) := by
      intro z hz
      obtain ⟨hmz, hlow⟩ := mem_filter.mp hz
      rw [init] at hlow
      exact mem_filter.mpr ⟨hmz,hlow.trans hw⟩
    have hcnt : (w.lowCount 0 j i : ℝ) < (q+ρ)*((m+s:ℕ):ℝ) :=
      lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub)) hlo
    rw [w.height_count 0 (by omega : j ≤ i)]
    have hlinear : 1 + 2*(w.lowCount 0 j i : ℝ) + 4*(n:ℝ) < ((m+s:ℕ):ℝ) := by
      have hlow := mul_le_mul_of_nonneg_right hq
        (by positivity : 0 ≤ ((m+s:ℕ):ℝ))
      have hmon : ρ*(m:ℝ) ≤ ρ*((m+s:ℕ):ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hp.le
      linarith only [hcnt,hB,hm,hlow,hmon]
    have hfinal : 1 + 2*(w.lowCount 0 j i : ℤ) + 4*(n:ℤ) < ((m+s:ℕ):ℤ) := by
      exact_mod_cast hlinear
    omega
  · intro p
    constructor
    · intro z hz
      obtain ⟨l,r,run,hu,hv⟩ := w.cover 0 (p.pos 0 z)
      rw [show 1 = (0:ℕ)+1 by decide,p.moves run hu hv]
      rw [p.start] at hu hv ⊢
      have hrc : r ≤ c := by
        by_contra h
        exact not_lt_of_ge hx.le (run.dec c (by omega) (by omega))
      omega
    · have hst := p.stays_right (y := i) hy (by rw [p.start]; omega)
      rw [zero_add] at hst
      omega


def rate (ρ : ℝ) := min (ρ^2/4) (ρ/512)
def prefactor (ρ : ℝ) := 2*(1-exp (-(ρ^2/4)))⁻¹ + 8

def anyLocalBad (q ρ : ℝ) (m : ℕ) (cuts : Finset ℤ) :=
  ⋃ i ∈ cuts, localBad q ρ m i

theorem local_bound {q ρ : ℝ} {m : ℕ} (hq : 0 ≤ q) (hq' : q < 1)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hm : 8 ≤ ρ*m) (i : ℤ) :
    μ.real (localBad q ρ m i) ≤ prefactor ρ * exp (-(rate ρ)*m) := by
  let n := halfBlock ρ m
  have hpos : 0 < 1-exp (-(ρ^2/4)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hdr := drift_bound hq hq' hp hp' i m
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hd : exp (-(ρ^2/4)*m) ≤ exp (-(rate ρ)*m) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hm0)
  have hb := (block_bounds hm).1
  have hr : exp (-((n:ℝ)/64)) ≤ exp (-(rate ρ)*m) := by
    rw [exp_le_exp]
    have hle : rate ρ * m ≤ (ρ/512) * m :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
    unfold n
    linarith
  have h₁ := hdr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) (inv_nonneg.mpr hpos.le))
  have h₂ (a : ℤ) := (noRise_bound a n).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4))
  unfold localBad prefactor
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add h₁ ((measureReal_union_le _ _).trans
    (add_le_add (h₂ i) (h₂ (i-2*n))))).trans (le_of_eq ?_)
  ring

theorem local_limit {q ρ : ℝ} {cuts : ℕ → Finset ℤ} (d k : ℕ)
    (hq : 0 ≤ q) (hq' : q < 1) (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (size : ∀ᶠ m : ℕ in atTop, (cuts m).card ≤ m^d) :
    Tendsto (fun m : ℕ => (m:ℝ)^k * μ.real (anyLocalBad q ρ m (cuts m))) atTop (𝓝 0) := by
  refine polynomial_tail d k (prefactor ρ) (rate ρ)
    (by unfold rate; positivity) (fun _ => measureReal_nonneg) ?_
  filter_upwards [size, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (8/ρ))] with m hs hm
  have hm' : 8 ≤ ρ*m := (div_le_iff₀' hp).mp hm
  have h : μ.real (anyLocalBad q ρ m (cuts m)) ≤
      ((cuts m).card:ℝ) * (prefactor ρ * exp (-(rate ρ)*m)) := by
    apply (measureReal_biUnion_finset_le (cuts m) (localBad q ρ m)).trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := cuts m)
      (fun i _ => local_bound hq hq' hp hp' hm' i)
  have hpos : 0 < 1-exp (-(ρ^2/4)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (by unfold prefactor; positivity))

/-- Fixed and growing families of intervals and cuts may be used together.
The exceptional set can absorb any fixed polynomial loss. -/
theorem common_limit {q ρ : ℝ} {cuts : ℕ → Finset ℤ} {tests : ℕ → Finset Test}
    (d e k : ℕ) (hq : 0 ≤ q) (hq' : q < 1) (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (size : ∀ᶠ m : ℕ in atTop, (cuts m).card ≤ m^d)
    (num : ∀ᶠ m : ℕ in atTop, (tests m).card ≤ m^e)
    (valid : ∀ᶠ m : ℕ in atTop, ∀ T ∈ tests m, T.Valid m) :
    Tendsto (fun m : ℕ => (m:ℝ)^k *
      μ.real (anyLocalBad q ρ m (cuts m) ∪ anyFailure (tests m))) atTop (𝓝 0) := by
  have ht := (local_limit d k hq hq' hp hp' size).add (simultaneous_limit e k num valid)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => mul_nonneg (by positivity) measureReal_nonneg) ?_
  intro m
  simpa only [mul_add, Pi.add_apply] using
    mul_le_mul_of_nonneg_left
      (measureReal_union_le (μ := μ) (anyLocalBad q ρ m (cuts m)) (anyFailure (tests m)))
      (by positivity : 0 ≤ (m:ℝ)^k)


/-! ## A polynomial family of all subinterval tests -/

def gridTests (m L : ℕ) (G : Finset ℤ) (B : Finset ℝ) : Finset Test :=
  let U := (G ×ˢ G) ×ˢ (B ×ˢ B)
  ((U.image fun t => Test.relative t.2.1 t.2.2 (Ioc t.1.1 t.1.2)) ∪
    (U.image fun t => Test.slice m t.2.1 t.2.2 L (Ioc t.1.1 t.1.2))).filter
    fun T => T.Valid m

def gridFailure (q ρ : ℝ) (m L : ℕ) (G : Finset ℤ) (B : Finset ℝ) : Set Ω :=
  anyLocalBad q ρ m G ∪ anyFailure (gridTests m L G B)

theorem grid_limit {q ρ : ℝ} {G : ℕ → Finset ℤ} {B : ℕ → Finset ℝ}
    (L : ℕ → ℕ) (d k : ℕ) (hq : 0 ≤ q) (hq' : q < 1) (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (hG : ∀ᶠ m : ℕ in atTop, (G m).card ≤ m^d)
    (hB : ∀ᶠ m : ℕ in atTop, (B m).card ≤ m^d) :
    Tendsto (fun m : ℕ => (m:ℝ)^k *
      μ.real (gridFailure q ρ m (L m) (G m) (B m))) atTop (𝓝 0) := by
  refine common_limit (tests := fun m => gridTests m (L m) (G m) (B m))
    d ((d+d)+(d+d)+1) k hq hq' hp hp' hG ?_ ?_
  · filter_upwards [hG, hB, eventually_ge_atTop 2] with m hg hb hm
    have h : (((G m ×ˢ G m) ×ˢ (B m ×ˢ B m))).card ≤ m^((d+d)+(d+d)) := by
      simp only [card_product,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hg hg) (Nat.mul_le_mul hb hb)
    unfold gridTests
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    refine (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h)).trans ?_
    rw [pow_succ, ← mul_two]
    exact Nat.mul_le_mul_left _ hm
  · exact Eventually.of_forall fun _ _ ht => (mem_filter.mp ht).2

section Grid
variable {q ρ : ℝ} {m L : ℕ} {G : Finset ℤ} {B : Finset ℝ} {ω : Ω}
    (ok : ω ∉ gridFailure q ρ m L G B)

include ok

theorem grid_local {i : ℤ} (hi : i ∈ G) : ω ∉ localBad q ρ m i := by
  intro h
  exact ok (Or.inl (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩))

theorem grid_relative {l r : ℤ} {a b : ℝ} (hl : l ∈ G) (hr : r ∈ G)
    (ha : a ∈ B) (hb : b ∈ B) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (hlarge : 4*(m:ℝ) ≤ (b-a)*(Ioc l r).card) :
    (b-a)*(Ioc l r).card/2 < hits (Set.Ioc a b) (Ioc l r) ω ∧
      hits (Set.Ioc a b) (Ioc l r) ω < 2*((b-a)*(Ioc l r).card) := by
  apply Test.relative_ok ha0 hab hb1
  intro h
  refine ok (Or.inr (Set.mem_iUnion₂.mpr ⟨_,?_,h⟩))
  refine mem_filter.mpr ⟨mem_union_left _ ?_,Test.relative_valid ha0 hab hb1 hlarge⟩
  exact mem_image.mpr ⟨((l,r),(a,b)),mem_product.mpr
    ⟨mem_product.mpr ⟨hl,hr⟩,mem_product.mpr ⟨ha,hb⟩⟩,rfl⟩

theorem grid_slice {l r : ℤ} {a b : ℝ} (hl : l ∈ G) (hr : r ∈ G)
    (ha : a ∈ B) (hb : b ∈ B) (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    (hm : 1 ≤ (m:ℝ)) (hlen : (Ioc l r).card ≤ L) (hlarge : (m:ℝ)^3 ≤ (b-a)*L) :
    hits (Set.Ioc a b) (Ioc l r) ω ≤ (b-a)*(Ioc l r).card + (b-a)*L/m := by
  apply Test.slice_ok ha0 hab hb1
  intro h
  refine ok (Or.inr (Set.mem_iUnion₂.mpr ⟨_,?_,h⟩))
  refine mem_filter.mpr ⟨mem_union_right _ ?_,
    Test.slice_valid hm ha0 hab hb1 hlen hlarge⟩
  exact mem_image.mpr ⟨((l,r),(a,b)),mem_product.mpr
    ⟨mem_product.mpr ⟨hl,hr⟩,mem_product.mpr ⟨ha,hb⟩⟩,rfl⟩
end Grid


/-! ## From one grid event to the hypotheses on the witness pool -/

def extension (m : ℕ) (γ : ℝ) := ⌈32*m/γ⌉₊

theorem extension_bounds {m : ℕ} {γ : ℝ} (hm : 1 ≤ (m:ℝ)) (hγ : 0 < γ)
    (hγ' : γ ≤ 1) :
    32*(m:ℝ) ≤ γ * extension m γ ∧ γ * extension m γ ≤ 33*(m:ℝ) := by
  unfold extension
  refine ⟨(div_le_iff₀' hγ).mp (Nat.le_ceil _), ?_⟩
  have he : (⌈32*(m:ℝ)/γ⌉₊ : ℝ) ≤ 32*(m:ℝ)/γ+1 := by
    refine (Nat.cast_le.mpr (Nat.ceil_le_floor_add_one _)).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have h := mul_le_mul_of_nonneg_left he hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne',mul_one] at h
  linarith

/-- One spatial grid covers all left margins and right probe intervals. -/
def Covers (G W : Finset ℤ) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ i ∈ W, Icc (i-m-2) (i+extension m γ) ⊆ G

theorem Covers.subset {G W : Finset ℤ} {m : ℕ} {γ : ℝ}
    (h : Covers G W m γ) : W ⊆ G :=
  fun i hi => h i hi (mem_Icc.mpr (by omega))

theorem hits_Ioc (a b : ℝ) (J : Finset ℤ) (ω : Ω) :
    hits (Set.Ioc a b) J ω = ((J.filter fun z => a < x ω z ∧ x ω z ≤ b).card : ℝ) := by
  rw [hits_eq_card]
  congr 2
  ext i
  simp only [mem_filter,Set.mem_Ioc]

theorem grid_favorable {q ρ γ : ℝ} {m L : ℕ} {G W S : Finset ℤ} {B : Finset ℝ}
    {ω : Ω} {l r : ℤ} {o : ℤ → ℤ} {b : ℝ} {w : ThresholdLine}
    (p : Tracks w.x) (init : w.x 0 = x ω) (ht : w.q = b+γ)
    (line : ∀ a : ℝ, ∃ u : ThresholdLine, u.x = w.x ∧ u.q = a)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hq : q+2*ρ ≤ 1/2)
    (hm : 1 ≤ (m:ℝ)) (hm' : 8 ≤ ρ*m) (hγ : 0 < γ) (ha : 0 ≤ b-γ) (hb : b+γ ≤ q)
    (haB : b-γ ∈ B) (hbB : b ∈ B) (hcB : b+γ ∈ B)
    (ok : ω ∉ gridFailure q ρ m L G B) (cover : Covers G W m γ)
    (hlr : l ≤ r) (hW : Icc l r ⊆ W) (hS : S ⊆ Icc l r)
    (hband : ∀ i ∈ S, b < w.x 0 (o i) ∧ w.x 0 (o i) ≤ w.q) :
    p.Favorable m S o (144 * (γ * (Icc l r).card + m)) := by
  let n := extension m γ
  let c : ℤ := l-m-1
  let e : ℤ := r+n
  let Y := (Ioc r e).filter fun z => b-γ < x ω z ∧ x ω z ≤ b
  have hL := cover l (hW (mem_Icc.mpr ⟨le_rfl,hlr⟩))
  have hR := cover r (hW (mem_Icc.mpr ⟨hlr,le_rfl⟩))
  have hc : c ∈ G := hL (mem_Icc.mpr (by unfold c; omega))
  have hc' : c-1 ∈ G := hL (mem_Icc.mpr (by unfold c; omega))
  have hr : r ∈ G := hR (mem_Icc.mpr (by omega))
  have he : e ∈ G := hR (mem_Icc.mpr (by unfold e n; omega))
  have good (i : ℤ) (hi : i ∈ G) := good_cut hp hp' hq hm'
    (grid_local ok hi) w init (ht.trans_le hb)
  have hγ' : γ ≤ 1 := by linarith
  obtain ⟨hn₁,hn₂⟩ := extension_bounds hm hγ hγ'
  have hsize : (Ioc r e).card = extension m γ := by
    unfold e n
    rw [Int.card_Ioc]
    omega
  have htotal : (Ioc c e).card = (Icc l r).card + m + extension m γ := by
    unfold c e n
    rw [Int.card_Ioc,Int.card_Icc]
    omega
  have hy : 12*m < Y.card := by
    have h := (grid_relative ok hr he haB hbB ha (by linarith) (by linarith)
      (by rw [hsize]; linarith only [hm,hn₁])).1
    rw [hsize,hits_Ioc] at h
    change 12*m < ((Ioc r e).filter fun z => b-γ < x ω z ∧ x ω z ≤ b).card
    have hnum : 12*(m:ℝ) < (Y.card:ℝ) := by
      refine lt_of_le_of_lt ?_ h
      linarith only [hm,hn₁]
    exact_mod_cast hnum
  refine ⟨c,e,b-γ,b,Y,(good _ hc').1,(good _ hc).1,((good _ hc).2 p).1,?_,hy,?_,?_,?_⟩
  · intro y hy
    have h := mem_Ioc.mp (mem_filter.mp hy).1
    have hyG : y ∈ G := hR (mem_Icc.mpr (by unfold e n at h; omega))
    exact ((good y hyG).2 p).2
  · intro y hy
    rw [init]
    exact ⟨(mem_Ioc.mp (mem_filter.mp hy).1).2,(mem_filter.mp hy).2⟩
  · have hγm := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) m) hγ'
    have hnonneg := mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) (Icc l r).card)
    have h := (grid_relative ok hc he haB hcB ha (by linarith) (by linarith)
      (by rw [htotal, Nat.cast_add, Nat.cast_add]
          linarith only [hm,hn₁,hnonneg,mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) m)])).2
    rw [hits_Ioc,htotal,Nat.cast_add,Nat.cast_add] at h
    rw [init,ht,Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    change ((Ioc c e).filter fun z => b-γ < x ω z ∧ x ω z ≤ b+γ).card +
      (3*(m:ℝ)+4) ≤ 144 * (γ * (Icc l r).card + m)
    refine (add_le_add h.le le_rfl).trans ?_
    linarith only [hγm,hnonneg,hn₂,hm]
  · intro i hi
    obtain ⟨hli,hir⟩ := mem_Icc.mp (hS hi)
    obtain ⟨hlo,hhi⟩ := hband i hi
    refine ⟨by unfold c; omega, fun y hy => hir.trans_lt (mem_Ioc.mp (mem_filter.mp hy).1).1,
      hlo,hhi,?_⟩
    obtain ⟨v,hx,hv⟩ := line (w.x 0 (o i))
    refine ⟨v,hx,hv,(good_cut hp hp' hq hm' (grid_local ok (cover.subset (hW (hS hi))))
      v (by rw [hx,init]) ?_).1⟩
    exact hv.trans_le (hhi.trans (ht.trans_le hb))


private theorem initial_le {u v : ThresholdLine} {ω : Ω} (hu : u.x 0 = x ω)
    (hv : v.x 0 = x ω) (l r : ℤ) :
    (v.lowCount 0 l r : ℝ) - u.lowCount 0 l r ≤ hits (Set.Ioc u.q v.q) (Ioc l r) ω := by
  rw [hits_Ioc,sub_le_iff_le_add]
  unfold ThresholdLine.lowCount
  rw [hu,hv,← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  obtain ⟨hm,hx⟩ := mem_filter.mp hi
  rcases lt_or_ge u.q (x ω i) with hlo | hhi
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,hlo,hx⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hm,hhi⟩)

private theorem reindex {X : ℕ → ℤ → ℝ} {w : ThresholdLine}
    (p : Tracks X) (h : w.x = X) : ∃ t : Tracks w.x, t.pos = p.pos := by
  subst X
  exact ⟨p,rfl⟩

/-- All local estimates for slicing follow from the same event. The
sets of settled sites and their origins can depend on the entire input. -/
theorem grid_source {q ρ a γ : ℝ} {m k : ℕ} {G W : Finset ℤ} {B : Finset ℝ}
    {X : ℕ → ℤ → ℝ} {ω : Ω} {o : ℤ → ℤ} {v : ℕ → ThresholdLine} {S : ℕ → Finset ℤ}
    (p : Tracks X) (init : X 0 = x ω)
    (line : ∀ b : ℝ, ∃ u : ThresholdLine, u.x = X ∧ u.q = b)
    (same : ∀ j ≤ k, (v j).x = X) (lev : ∀ j ≤ k, (v j).q = a + (j:ℝ)*γ)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hq : q+2*ρ ≤ 1/2)
    (hm : 1 ≤ (m:ℝ)) (hm' : 8 ≤ ρ*m) (hγ : 0 < γ) (ha : 0 ≤ a-γ)
    (hb : a + (k:ℝ)*γ ≤ q) (hlong : (m:ℝ)^3 ≤ γ * W.card)
    (interval : ∃ l r, W = Icc l r) (cover : Covers G W m γ)
    (ok : ω ∉ gridFailure q ρ m W.card G B)
    (hbB : ∀ j < k, a+(j:ℝ)*γ-γ ∈ B ∧ a+(j:ℝ)*γ ∈ B ∧ a+(j:ℝ)*γ+γ ∈ B)
    (sub : ∀ j < k, S j ⊆ W) (fixed : ∀ j < k, ∀ i ∈ S j,
      p.Settled i (o i) ∧ (v j).q < X 0 (o i) ∧ X 0 (o i) ≤ (v (j+1)).q) :
    p.SliceSource S W k m γ 144 (γ*W.card/m) v o := by
  have h0 (j : ℕ) (hj : j ≤ k) : (v j).x 0 = x ω := by rw [same j hj,init]
  have ho (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : (v i).q ≤ (v j).q := by
    rw [lev i (hij.trans hj),lev j hj]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hγ.le) _
  have hi (j : ℕ) (hj : j ≤ k) : γ ≤ (v j).q := by
    rw [lev j hj]
    exact (sub_nonneg.mp ha).trans (le_add_of_nonneg_right (by positivity))
  have hu (j : ℕ) (hj : j ≤ k) : (v j).q ≤ q :=
    (ho j k hj le_rfl).trans (by rwa [lev k le_rfl])
  have hs (j : ℕ) (hj : j < k) : (v (j+1)).q = (v j).q + γ := by
    rw [lev _ hj,lev _ hj.le,Nat.cast_succ]
    ring
  have hB (j : ℕ) (hj : j < k) :
      (v j).q-γ ∈ B ∧ (v j).q ∈ B ∧ (v j).q+γ ∈ B := by
    rw [lev j hj.le]
    exact hbB j hj
  refine ⟨interval,⟨hγ.le,by norm_num,by positivity⟩,by exact_mod_cast hm,
    same,ho,?_,sub,fixed,?_,?_⟩
  · intro j hj i hwi
    exact (good_cut hp hp' hq hm' (grid_local ok (cover.subset hwi)) (v j) (h0 j hj)
      (hu j hj)).1
  · intro j hj l hl r hr hlr
    have hw : Ioc l r ⊆ W := by
      obtain ⟨s,t,rfl⟩ := interval
      exact fun z hz => mem_Icc.mpr
        ⟨(mem_Icc.mp hl).1.trans (mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2.trans (mem_Icc.mp hr).2⟩
    have he : (v (j+1)).q - (v j).q = γ := by rw [hs j hj]; ring
    refine (initial_le (h0 j hj.le) (h0 (j+1) hj) l r).trans ?_
    have hb' : (v (j+1)).q ∈ B := by rw [hs j hj]; exact (hB j hj).2.2
    have hx := grid_slice ok (cover.subset hl) (cover.subset hr) (hB j hj).2.1 hb'
      (hγ.le.trans (hi _ hj.le)) (ho j (j+1) (by omega) hj)
      (by linarith only [hp,hq,hu (j+1) hj]) hm (card_le_card hw) (by rwa [he])
    rwa [he] at hx
  · intro j hj l r hlr hw
    obtain ⟨t,ht⟩ := reindex p (same (j+1) hj)
    obtain ⟨ha',hb',hc'⟩ := hB j hj
    refine ⟨v (j+1),t,same _ hj,ht,grid_favorable t (h0 _ hj) (hs _ hj) ?_
      hp hp' hq hm hm' hγ (sub_nonneg.mpr (hi _ hj.le)) (by rw [← hs _ hj]; exact hu _ hj)
      ha' hb' hc' ok cover hlr hw inter_subset_right ?_⟩
    · rw [same _ hj]
      exact line
    · intro i hi
      rw [same _ hj]
      exact (fixed j hj i (mem_inter.mp hi).1).2


theorem noRise_meas (a : ℤ) (n : ℕ) : MeasurableSet (noRise a n) := by
  have he : noRise a n =
      (⋃ c ∈ Ioo a (a+2*(n:ℤ)), {ω | label c ω < label (c+1) ω})ᶜ := by
    ext ω
    simp only [noRise,Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq,mem_Ioo,label]
    simp only [exists_prop,and_assoc]
  rw [he]
  exact (Finset.measurableSet_biUnion _ (fun c _ =>
    measurableSet_lt (label_meas _) (label_meas _))).compl

theorem localBad_meas (q ρ : ℝ) (m : ℕ) (i : ℤ) : MeasurableSet (localBad q ρ m i) := by
  refine MeasurableSet.union ?_ ((noRise_meas _ _).union (noRise_meas _ _))
  exact MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (hits_meas measurableSet_Iic _)

theorem gridFailure_meas (q ρ : ℝ) (m L : ℕ) (G : Finset ℤ) (B : Finset ℝ) :
    MeasurableSet (gridFailure q ρ m L G B) := by
  refine (G.measurableSet_biUnion (fun i _ => localBad_meas q ρ m i)).union ?_
  apply Finset.measurableSet_biUnion
  intro T hT
  have hA : MeasurableSet T.band := (mem_filter.mp hT).2.1
  exact measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((hits_meas hA T.sites).sub measurable_const))

end PopStack.Deviation
end
end
