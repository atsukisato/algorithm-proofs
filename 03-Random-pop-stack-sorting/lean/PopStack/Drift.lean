module

public import PopStack.Symmetries
public import PopStack.Stationary
public import Mathlib.Probability.StrongLaw

/-!
# Almost sure input regularity and drift

Apply the strong law on each of the two half-lines. For a fixed threshold
below one half the excess of the interval length over twice the initial
count eventually absorbs any finite first gain.
-/

@[expose] public section
noncomputable section
namespace PopStack.IID
open Filter MeasureTheory Set ProbabilityTheory Topology

private def small (q : ℝ) : ℝ → ℝ := (Iic q).indicator (1 : ℝ → ℝ)

private def frequency (q : ℝ) (u : ℕ → ℝ) : Prop :=
  Tendsto (fun n => (∑ j ∈ Finset.range n, small q (u j)) / (n : ℝ)) atTop (𝓝 q)

private theorem ae_frequency (q : ℝ) (hq : 0 < q) (hu : q < 1)
    (f : ℕ → ℤ) (hf : Function.Injective f) :
    ∀ᵐ ω ∂μ, frequency q (fun i => x ω (f i)) := by
  have hv : MeasurePreserving Prod.snd μ (productLaw ℤ) := by
    refine ⟨measurable_snd, ?_⟩
    rw [μ, Measure.map_snd_prod, measure_univ, one_smul]
  have hw : MeasurePreserving (fun u : ℤ → ℝ => fun j => u (f j))
      (productLaw ℤ) (productLaw ℕ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => unitLaw) hf⟩
  apply (hw.comp hv).quasiMeasurePreserving.ae (p := frequency q)
  let X := fun i : ℕ => fun u : ℕ → ℝ => small q (u i)
  have hm : Measurable (small q) := measurable_const.indicator measurableSet_Iic
  have hi : Integrable (X 0) (productLaw ℕ) := by
    have hi : Integrable (small q) unitLaw :=
      (integrable_const _).indicator measurableSet_Iic
    have h : MeasurePreserving (fun u : ℕ → ℝ => u 0) (productLaw ℕ) unitLaw :=
      ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
    exact h.integrable_comp_of_integrable hi
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) (productLaw ℕ) (productLaw ℕ) := by
    have he : IdentDistrib (fun u : ℕ → ℝ => u i) (fun u => u 0)
        (productLaw ℕ) (productLaw ℕ) :=
      ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
        by rw [productLaw, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
    exact he.comp hm
  have hind : iIndepFun X (productLaw ℕ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unitLaw) (X := fun _ => small q) (fun _ => hm)
  have mean : ∫ u, X 0 u ∂productLaw ℕ = q := by
    have hs : Iic q ∩ Ico 0 1 = Icc 0 q := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      exact ⟨fun ⟨a,b,_⟩ => ⟨b,a⟩, fun ⟨a,b⟩ => ⟨b,a,b.trans_lt hu⟩⟩
    unfold X
    rw [← integral_map (φ := fun u : ℕ → ℝ => u 0) (measurable_pi_apply _).aemeasurable
      hm.aestronglyMeasurable, productLaw, Measure.infinitePi_map_eval, small,
      integral_indicator_one measurableSet_Iic, unitLaw, measureReal_restrict_apply measurableSet_Iic,
      hs, Real.volume_real_Icc, sub_zero, max_eq_left hq.le]
  have h := strong_law_ae_real X hi (fun _ _ h => hind.indepFun h) hd
  rw [mean] at h
  exact h

private theorem height_sum (w : ThresholdLine) (i : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, small w.q (w.x 0 (i-(j:ℤ)))) =
      ((w.H 0 i - w.H 0 (i-(n:ℤ)) : ℤ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← sub_sub]
    have h := w.diff 0 (i-n)
    by_cases hq : w.x 0 (i-n) ≤ w.q
    · rw [ite_eq_left hq] at h
      simp only [small, Pi.one_apply, indicator_of_mem (show w.x 0 (i-n) ∈ Iic w.q from hq)]
      exact_mod_cast (show (w.H 0 i - w.H 0 (i-n)) + 1 =
        w.H 0 i - w.H 0 (i-n-1) by omega)
    · rw [ite_eq_right hq] at h
      simp only [small, indicator_of_notMem (show w.x 0 (i-n) ∉ Iic w.q from hq), add_zero]
      rw [h, add_zero]

private theorem cut_of_freq (w : ThresholdLine) (i : ℤ) (hu : w.q < 1/2)
    (h : frequency w.q (fun j => w.x 0 (i-j))) : ∃ K, w.GoodCut K i := by
  let b := (w.q + 1/2)/2
  have hb : w.q < b := by unfold b; linarith
  have hb' : 0 < 1-2*b := by unfold b; linarith
  let m := 1+2*(w.H 1 i - w.H 0 i)
  have eventually : ∀ᶠ n : ℕ in atTop,
      m + 2*(w.H 0 i - w.H 0 (i-(n:ℤ))) < n := by
    unfold frequency at h
    filter_upwards [h.eventually_lt_const hb, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((m:ℝ)/(1-2*b)))]
      with n hl hn hr
    rw [height_sum, div_lt_iff₀ (by positivity)] at hl
    have h' := (div_lt_iff₀ hb').mp hr
    exact_mod_cast (show (m:ℝ) + 2*((w.H 0 i - w.H 0 (i-(n:ℤ)) : ℤ) : ℝ) < (n:ℝ) by
      linarith)
  obtain ⟨s,hs⟩ := eventually_atTop.mp eventually
  refine ⟨s + m.toNat, ?_, ?_⟩
  · unfold m
    omega
  · intro j hj
    have he := hs (i-j).toNat (by omega)
    rw [show i-((i-j).toNat:ℤ) = j by omega] at he
    unfold m at he
    omega

theorem good_cut (q : ℝ) (hq : 0 < q) (hu : q < 1/2) :
    ∀ᵐ ω ∂μ, ∀ w : ThresholdLine, w.x 0 = x ω → w.q = q → ∀ i, ∃ K, w.GoodCut K i := by
  have hf : ∀ᵐ ω ∂μ, ∀ i : ℤ, frequency q (fun j => x ω (i-j)) := by
    rw [ae_all_iff]
    intro i
    exact ae_frequency q hq (by linarith) (fun j => i-j) (by intro j k h; dsimp at h; omega)
  filter_upwards [hf] with ω h
  intro w hx hw i
  apply cut_of_freq _ _ (hw.trans_lt hu)
  rw [hw, hx]
  exact h i

theorem drift {w : Ω → ThresholdLine} (hx : ∀ᵐ ω ∂μ, (w ω).x 0 = x ω)
    (q : ℝ) (hw : ∀ ω, (w ω).q = q) (hq : 0 < q) (hu : q < 1/2) (i : ℤ) :
    ∀ᵐ ω ∂μ, ∃ K, (w ω).GoodCut K i := by
  filter_upwards [hx, good_cut _ hq hu] with ω h g
  exact g _ h (hw ω) i

theorem ae_avoid (q : ℝ) : ∀ᵐ ω ∂μ, ∀ i : ℤ, x ω i ≠ q := by
  rw [ae_all_iff]
  intro i
  apply (label_preserving i).quasiMeasurePreserving.ae (p := fun y => y ≠ q)
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton _

theorem reflected_drift {w : Ω → ThresholdLine} (hx : ∀ᵐ ω ∂μ, (w ω).x 0 = x ω)
    (q : ℝ) (hw : ∀ ω, (w ω).q = q) (hq : 1/2 < q) (hu : q < 1) (i : ℤ) :
    ∀ᵐ ω ∂μ, ∃ h K, ((w ω).reflect h).GoodCut K (-i) := by
  filter_upwards [hx, ae_avoid q, mirror_preserving.quasiMeasurePreserving.ae
    (good_cut (1-q) (by linarith) (by linarith))] with ω h ha g
  have hv : ∀ j, (w ω).x 0 j ≠ (w ω).q := by rwa [h, hw]
  refine ⟨hv, g _ ?_ ?_ _⟩
  · change (fun i => 1-(w ω).x 0 (-i)) = x (mirror ω)
    rw [h]
    rfl
  · exact congrArg (fun y => 1-y) (hw ω)

private theorem has_both {u : ℕ → ℝ} (h : frequency (1/2) u) :
    (∃ n, u n ≤ 1/2) ∧ ∃ n, 1/2 < u n := by
  unfold frequency at h
  constructor
  · by_contra! ha
    have he (i : ℕ) : small (1/2) (u i) = 0 :=
      indicator_of_notMem (show u i ∉ Iic (1/2) from not_le_of_gt (ha i)) _
    obtain ⟨n,hn⟩ := (h.eventually_const_lt (show (0:ℝ) < 1/2 by norm_num)).exists
    simp only [he] at hn
    simp at hn
  · by_contra! ha
    have he (i : ℕ) : small (1/2) (u i) = 1 :=
      indicator_of_mem (show u i ∈ Iic (1/2) from ha i) _
    obtain ⟨n,hn,hp⟩ := ((h.eventually_lt_const (show (1:ℝ)/2 < 1 by norm_num)).and
      (eventually_gt_atTop 0)).exists
    simp only [he] at hn
    simp [div_self (show (n:ℝ) ≠ 0 by positivity)] at hn

private theorem ae_right : ∀ᵐ ω ∂μ, ∀ i : ℤ, ∃ j ≥ i, x ω j < x ω (j+1) := by
  have hf : ∀ᵐ ω ∂μ, ∀ i : ℤ, frequency (1/2) (fun j => x ω (i+j)) := by
    rw [ae_all_iff]
    intro i
    exact ae_frequency (1/2) (by norm_num) (by norm_num) (fun j => i+j)
      (by intro j k h; dsimp at h; omega)
  filter_upwards [hf] with ω h
  intro i
  obtain ⟨n,hn⟩ := (has_both (h i)).1
  obtain ⟨m,hm⟩ := (has_both (h (i+n))).2
  by_contra! bad
  have lo (j : ℕ) : x ω (i+n+j) ≤ 1/2 := by
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (bad _ (by omega)).trans ih
  exact (not_le_of_gt hm) (lo m)

/-- Almost every input has distinct entries and unboundedly many ascent
boundaries in either direction. -/
theorem ae_regular : ∀ᵐ ω ∂μ, Function.Injective (x ω) ∧ ∀ i : ℤ,
    (∃ a < i, x ω a < x ω (a+1)) ∧ (∃ b ≥ i, x ω b < x ω (b+1)) := by
  filter_upwards [ae_distinct, ae_right, mirror_preserving.quasiMeasurePreserving.ae ae_right]
    with ω hd hr hl
  refine ⟨hd,fun i => ⟨?_,hr i⟩⟩
  obtain ⟨j,hj,ha⟩ := hl (-i)
  change 1-x ω (-j) < 1-x ω (-(j+1)) at ha
  refine ⟨-(j+1), by omega, ?_⟩
  rw [show -(j+1)+1 = -j by omega]
  linarith

end PopStack.IID
end
end
