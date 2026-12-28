module
public import PopStack.Motion
public import PopStack.SpeedLaw
import Mathlib.Tactic.Linarith

/-! # Divergence of the deficit at every fixed threshold

We first apply the cylinder argument of ZeroOne to even translations,
so an eventual bit alternating under translation by one site is impossible.
-/
@[expose] public section
noncomputable section
namespace PopStack.IID
open MeasureTheory Filter ProbabilityTheory Set Dynamics
open scoped symmDiff
private theorem cylinder_even {C : Set (ℤ → ℝ)}
    (hc : C ∈ measurableCylinders (fun _ : ℤ => ℝ)) :
    ∃ j : ℤ, (productLaw ℤ).real (C ∩ translate (2*j) ⁻¹' C) =
      (productLaw ℤ).real C * (productLaw ℤ).real C := by
  obtain ⟨I,S,hs,rfl⟩ := (mem_measurableCylinders C).mp hc
  obtain ⟨j,hd⟩ := Infinite.exists_notMem_finset
    ((I ×ˢ I).image (fun p : ℤ × ℤ => (p.1-p.2)/2))
  let d : ℤ := 2*j
  let J := I.image (fun i => i+d)
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hj
    exact hd (Finset.mem_image.mpr ⟨(i,k), Finset.mem_product.mpr ⟨hi,hk⟩,by dsimp; unfold d at e; omega⟩)
  let g := fun v : J → ℝ => fun i : I => v ⟨i.val+d,Finset.mem_image_of_mem _ i.property⟩
  have hg : Measurable g := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hind : iIndepFun (fun i : ℤ => fun u : ℤ → ℝ => u i) (productLaw ℤ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => unitLaw) (X := fun _ => id) (fun _ => measurable_id)
  have h := (hind.indepFun_finset I J hIJ (fun _ => measurable_pi_apply _)
    ).measure_inter_preimage_eq_mul S (g ⁻¹' S) hs (hs.preimage hg)
  change productLaw ℤ (cylinder I S ∩ translate d ⁻¹' cylinder I S) =
    productLaw ℤ (cylinder I S) * productLaw ℤ (translate d ⁻¹' cylinder I S) at h
  refine ⟨j, ?_⟩
  rw [measureReal_def, h, (translate_preserving d).measure_preimage hs.cylinder.nullMeasurableSet,
    ENNReal.toReal_mul]
  rfl

private theorem invariant_even_sq {A : Set (ℤ → ℝ)} (ha : MeasurableSet A)
    (hi : ∀ d, translate (2*d) ⁻¹' A =ᵐ[productLaw ℤ] A) :
    (productLaw ℤ).real A ≤ (productLaw ℤ).real A * (productLaw ℤ).real A := by
  let ν := productLaw ℤ
  by_contra! bad
  let ε := (ν.real A - ν.real A * ν.real A)/4
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
  have cover : ∃ D : Set (Set (ℤ → ℝ)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℤ => ℝ) ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),by simp⟩
  obtain ⟨C,hc,hε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders cover generateFrom_measurableCylinders.symm ha
      (ENNReal.ofReal_pos.mpr he)
  have he' : ν.real (C ∆ A) < ε := ENNReal.toReal_lt_of_lt_ofReal hε
  have cm := MeasurableSet.of_mem_measurableCylinders hc
  have diff : ν.real C - ν.real A ≤ ν.real (C ∆ A) :=
    (le_abs_self _).trans (abs_measureReal_sub_le_measureReal_symmDiff
      cm.nullMeasurableSet ha.nullMeasurableSet)
  obtain ⟨j,hd⟩ := cylinder_even hc
  let d := 2*j
  have sub : A ≤ᵐ[ν] (C ∩ translate d ⁻¹' C ∪ (C ∆ A) ∪ translate d ⁻¹' (C ∆ A)) := by
    filter_upwards [hi j] with u h
    intro hu
    have h' : translate d u ∈ A := h.mpr hu
    by_cases h₁ : u ∈ C
    · by_cases h₂ : translate d u ∈ C
      · exact Or.inl (Or.inl ⟨h₁,h₂⟩)
      · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨h',h₂⟩))
    · exact Or.inl (Or.inr (mem_symmDiff.mpr (Or.inr ⟨hu,h₁⟩)))
  have bound : ν.real A ≤ ν.real (C ∩ translate d ⁻¹' C) +
      ν.real (C ∆ A) + ν.real (translate d ⁻¹' (C ∆ A)) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  have sq : ν.real C * ν.real C - ν.real A * ν.real A ≤ ε * 2 := by
    rw [show ν.real C * ν.real C - ν.real A * ν.real A =
      (ν.real C - ν.real A)*(ν.real C + ν.real A) by ring]
    exact mul_le_mul (diff.trans he'.le) ((add_le_add measureReal_le_one measureReal_le_one).trans
      (show (1:ℝ)+1 ≤ 2 by norm_num)) (by positivity) he.le
  change ν.real (C ∩ translate d ⁻¹' C) = ν.real C * ν.real C at hd
  have htr : ν.real (translate d ⁻¹' (C ∆ A)) = ν.real (C ∆ A) :=
    (translate_preserving d).measureReal_preimage (cm.symmDiff ha).nullMeasurableSet
  rw [hd,htr] at bound
  unfold ε at he' sq
  linarith only [he',sq,bound]

private theorem even_zero_one {A : Set (ℤ → ℝ)} (ha : MeasurableSet A)
    (hi : ∀ d, translate (2*d) ⁻¹' A =ᵐ[productLaw ℤ] A) :
    productLaw ℤ A = 0 ∨ productLaw ℤ Aᶜ = 0 := by
  have h := invariant_even_sq ha hi
  by_cases hz : (productLaw ℤ).real A = 0
  · exact Or.inl ((measureReal_eq_zero_iff ..).mp hz)
  right
  have he : (productLaw ℤ).real A = 1 := by
    apply le_antisymm measureReal_le_one
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))
  apply (measureReal_eq_zero_iff ..).mp
  rw [probReal_compl_eq_one_sub ha, he, sub_self]

/-- The independent mark is irrelevant for any event determined by the initial row. -/
private theorem even_zero_one_x {P : (ℤ → ℝ) → Prop} (hm : MeasurableSet {u | P u})
    (hi : ∀ d, ∀ᵐ ω ∂μ, P (x (shift (2*d) ω)) ↔ P (x ω)) :
    (∀ᵐ ω ∂μ, P (x ω)) ∨ (∀ᵐ ω ∂μ, ¬ P (x ω)) := by
  let A := {u | P u}
  have hinv (j : ℤ) : translate (2*j) ⁻¹' A =ᵐ[productLaw ℤ] A := by
    let d := 2*j
    have null : productLaw ℤ ((translate d ⁻¹' A) ∆ A) = 0 := by
      have m : MeasurableSet ((translate d ⁻¹' A) ∆ A) :=
        (hm.preimage (translate_preserving d).measurable).symmDiff hm
      rw [← x_preserving.measure_preimage m.nullMeasurableSet]
      apply measure_mono_null _ (ae_iff.mp (hi j))
      intro ω h
      rcases mem_symmDiff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact fun e => h2 (e.mp h1)
      · exact fun e => h2 (e.mpr h1)
    filter_upwards [show ∀ᵐ u ∂productLaw ℤ, u ∉ ((translate d ⁻¹' A) ∆ A) by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using null] with u h
    exact ⟨fun hl => by_contra fun hr => h (mem_symmDiff.mpr (Or.inl ⟨hl,hr⟩)),
      fun hr => by_contra fun hl => h (mem_symmDiff.mpr (Or.inr ⟨hr,hl⟩))⟩
  rcases even_zero_one hm hinv with h|h
  · right
    rw [ae_iff]
    simp only [not_not]
    exact (x_preserving.measure_preimage hm.nullMeasurableSet).trans h
  · left
    rw [ae_iff]
    exact (x_preserving.measure_preimage hm.compl.nullMeasurableSet).trans h



/-- Eventual strict motion precludes any permanently occupied site. -/
theorem no_stationary (h : law.NoPlateau) :
    ∀ᵐ ω ∂μ, ∀ i : ℤ, ¬ (sample (1/2) ω).Stationary i := by
  filter_upwards [motion_of_gaps (rare_gaps h),ae_position (1/2)] with ω hm hp
  obtain ⟨p,he,_⟩ := hp
  rintro i ⟨y,hy⟩
  obtain ⟨z,hz,_⟩ := (p.settled_iff i y).mp (eventually_atTop.mp hy)
  obtain ⟨n,hn⟩ := hz.1
  rw [he] at hn
  rcases hm z with ⟨_,hl,_⟩ | ⟨_,hr,_⟩
  · obtain ⟨t,ht,he⟩ := (hl.and (eventually_ge_atTop n)).exists
    rw [hn t he,hn (t+1) (by omega)] at ht
    exact lt_irrefl _ ht
  · obtain ⟨t,ht,he⟩ := (hr.and (eventually_ge_atTop n)).exists
    rw [hn t he,hn (t+1) (by omega)] at ht
    exact lt_irrefl _ ht

private def bit (w : ThresholdLine) (i : ℤ) : Prop :=
  ∀ᶠ n : ℕ in atTop, w.down (2*n) i

private theorem fixed_bit (w : ThresholdLine) (h : w.Bounded 0) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, w.down (2*n) i ↔ bit w i := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (w.alternating (w.bounded_at h i))
  have key (n : ℕ) (hn : s ≤ n) : w.down (2*n) i ↔ w.down (2*s) i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,(hs _ (by omega)).1,(hs _ (by omega)).1,not_not,ih]
  filter_upwards [eventually_ge_atTop s] with n hn
  rw [key n hn]
  constructor
  · exact fun h => eventually_atTop.mpr ⟨s, fun m hm => (key m hm).mpr h⟩
  · intro hb
    obtain ⟨m,h₁,h₂⟩ := (hb.and (eventually_ge_atTop s)).exists
    exact (key m h₂).mp h₁

private theorem next_bit (w : ThresholdLine) (h : w.Bounded 0)
    (ns : ∀ i, ¬ w.Stationary i) (i : ℤ) :
    bit w (i+1) ↔ ¬ bit w i := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (w.stationary_bits h (i+1))
  obtain ⟨n,hi,hj,hn⟩ :=
    ((fixed_bit w h i).and ((fixed_bit w h (i+1)).and (eventually_ge_atTop s))).exists
  have hx := hs (2*n) (by omega)
  rw [add_sub_cancel_right,hi,hj] at hx
  have hh := mt hx.mp (ns (i+1))
  tauto

private theorem periodic_bit (w : ThresholdLine) (h : w.Bounded 0)
    (ns : ∀ i, ¬ w.Stationary i) (d : ℤ) :
    bit w (2*d) ↔ bit w 0 := by
  have step (j : ℤ) : bit w (j+1+1) ↔ bit w j := by
    rw [next_bit w h ns,next_bit w h ns,not_not]
  induction d using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show 2*((n:ℤ)+1)=2*n+1+1 by omega]
    exact (step _).trans ih
  | pred n ih =>
    have he := step (2*(-(n:ℤ)-1))
    rw [show 2*(-(n:ℤ)-1)+1+1=2*(-n) by omega] at he
    exact he.symm.trans ih


private theorem bit_meas : MeasurableSet {u : ℤ → ℝ | bit (line u (1/2)) 0} := by
  have e : {u : ℤ → ℝ | bit (line u (1/2)) 0} =
      {u : ℤ → ℝ | ∃ n : ℕ, ∀ m : ℕ, m < n ∨ (line u (1/2)).down (2*m) 0} := by
    ext u
    simp only [mem_ofPred_eq,bit,eventually_atTop]
    simp only [← not_le,or_iff_not_imp_left,not_not]
  rw [e]
  refine someMeas (fun _ => allMeas (fun m => ?_))
  exact (MeasurableSet.const _).union (measurableSet_lt
    (history_meas (x := fun u => u) measurable_pi_apply (2*m) (0+1))
    (history_meas (x := fun u => u) measurable_pi_apply (2*m) 0))

private theorem bit_shift (d : ℤ) :
    ∀ᵐ ω ∂μ, bit (sample (1/2) (shift d ω)) 0 ↔ bit (sample (1/2) ω) d := by
  filter_upwards [ae_shift (sample_start (1/2)) d] with ω h
  unfold bit
  apply eventually_congr
  exact Eventually.of_forall (fun n => by
    unfold ThresholdLine.down
    rw [h,h,show (0:ℤ)+1+d = d+1 by omega,zero_add])

theorem median_unbounded (h : law.NoPlateau) :
    ∀ᵐ ω ∂μ, ¬ (sample (1/2) ω).Bounded 0 := by
  apply Or.resolve_left (zero_one_x (P := fun u => (line u (1/2)).Bounded 0)
    (ThresholdLine.bounded_meas (fun u => line u (1/2)) (1/2)
      (history_meas (x := fun u => u) measurable_pi_apply) (fun _ => rfl) 0)
    (shift_bounded (1/2)))
  intro hb
  have heven (d : ℤ) : ∀ᵐ ω ∂μ, bit (sample (1/2) (shift (2*d) ω)) 0 ↔
      bit (sample (1/2) ω) 0 := by
    filter_upwards [bit_shift (2*d),hb,no_stationary h] with ω hs hh hn
    exact hs.trans (periodic_bit _ hh hn d)
  have hflip : ∀ᵐ ω ∂μ, bit (sample (1/2) (shift 1 ω)) 0 ↔ ¬ bit (sample (1/2) ω) 0 := by
    filter_upwards [bit_shift 1,hb,no_stationary h] with ω hs hh hn
    exact hs.trans (next_bit _ hh hn 0)
  rcases even_zero_one_x (P := fun u => bit (line u (1/2)) 0) bit_meas heven with h | h
  · obtain ⟨ω,ha,hb,hc⟩ :=
      (hflip.and (h.and ((shift_preserving 1).quasiMeasurePreserving.ae h))).exists
    exact ha.mp hc hb
  · obtain ⟨ω,ha,hb,hc⟩ :=
      (hflip.and (h.and ((shift_preserving 1).quasiMeasurePreserving.ae h))).exists
    exact hc (ha.mpr hb)


private theorem unbounded_limit (w : ThresholdLine) (h : ¬ w.Bounded 0) (i : ℤ) :
    Tendsto (fun t => w.deficit t i) atTop atTop := by
  have hi : ¬ w.Bounded i := fun hb => h (w.bounded_at hb 0)
  rw [tendsto_atTop]
  intro z
  have hz : ∃ s : ℕ, max (w.deficit 0 i) z < w.deficit s i := by
    by_contra! h'
    exact hi ⟨_,h'⟩
  obtain ⟨s,hs⟩ := hz
  have hs' : 1 ≤ s := by
    by_contra hn
    rw [show s = 0 by omega] at hs
    exact (not_lt_of_ge (le_max_left _ _)) hs
  have hnext : z ≤ w.deficit (s+1) i := by
    have h1 := (w.gain_bounds hs' i).2
    have h2 := (le_max_right _ _).trans_lt hs
    unfold ThresholdLine.gain at h1
    unfold ThresholdLine.deficit at h2 ⊢
    omega
  filter_upwards [eventually_ge_atTop s] with t ht
  rcases (show s+2*((t-s)/2) = t ∨ s+1+2*((t-s)/2) = t by omega) with he | he
  · exact ((le_max_right _ _).trans hs.le).trans
      (he ▸ w.mono_parity hs' i ((t-s)/2))
  · exact hnext.trans
      (he ▸ w.mono_parity (by omega : 1 ≤ s+1) i ((t-s)/2))

/-- The shortfall diverges at every site, simultaneously, for each
fixed threshold in the open unit interval. -/
theorem deficit_diverges (h : law.NoPlateau) (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    ∀ᵐ ω ∂μ, ∀ i : ℤ, Tendsto (fun t => (sample q ω).deficit t i) atTop atTop := by
  have hn : ∀ᵐ ω ∂μ, ¬ (sample q ω).Bounded 0 := by
    rcases lt_trichotomy q (1/2) with hl | he | hr
    · exact h q hq hl
    · rw [he]; exact median_unbounded h
    have hf := (mirror_preserving.quasiMeasurePreserving.ae
      (h (1-q) (by linarith) (by linarith)))
    filter_upwards [hf,mirror_bounded q] with ω hx he
    exact fun hb => hx (he.mpr hb)
  filter_upwards [hn] with ω hω
  exact unbounded_limit _ hω

end PopStack.IID
end
end
