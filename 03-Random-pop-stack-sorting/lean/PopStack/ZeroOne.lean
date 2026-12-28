module

public import PopStack.Symmetries
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Zero-one law for shift-invariant events

Approximate an input event by a finite cylinder. A sufficiently distant
translate is independent of this cylinder. Invariance then forces the
probability of the event to equal its square.
-/
@[expose] public section
noncomputable section
namespace PopStack.IID
open MeasureTheory Set Filter ProbabilityTheory
open scoped symmDiff

def translate (d : ℤ) (u : ℤ → ℝ) : ℤ → ℝ := fun i => u (i+d)

theorem translate_preserving (d : ℤ) :
    MeasurePreserving (translate d) (productLaw ℤ) (productLaw ℤ) :=
  ⟨by unfold translate; fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ => unitLaw) (f := fun i => i+d) (by intros i j h; exact add_right_cancel h)⟩

private theorem cylinder_far {C : Set (ℤ → ℝ)}
    (hc : C ∈ measurableCylinders (fun _ : ℤ => ℝ)) :
    ∃ d, (productLaw ℤ).real (C ∩ translate d ⁻¹' C) =
      (productLaw ℤ).real C * (productLaw ℤ).real C := by
  obtain ⟨I,S,hs,rfl⟩ := (mem_measurableCylinders C).mp hc
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset
    ((I ×ˢ I).image (fun p : ℤ × ℤ => p.1-p.2))
  let J := I.image (fun i => i+d)
  have hIJ : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hj
    exact hd (Finset.mem_image.mpr ⟨(i,k), Finset.mem_product.mpr ⟨hi,hk⟩,by dsimp; omega⟩)
  let g := fun v : J → ℝ => fun i : I => v ⟨i.val+d,Finset.mem_image_of_mem _ i.property⟩
  have hg : Measurable g := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hind : iIndepFun (fun i : ℤ => fun u : ℤ → ℝ => u i) (productLaw ℤ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => unitLaw) (X := fun _ => id) (fun _ => measurable_id)
  have h := (hind.indepFun_finset I J hIJ (fun _ => measurable_pi_apply _)
    ).measure_inter_preimage_eq_mul S (g ⁻¹' S) hs (hs.preimage hg)
  change productLaw ℤ (cylinder I S ∩ translate d ⁻¹' cylinder I S) =
    productLaw ℤ (cylinder I S) * productLaw ℤ (translate d ⁻¹' cylinder I S) at h
  refine ⟨d, ?_⟩
  rw [measureReal_def, h, (translate_preserving d).measure_preimage hs.cylinder.nullMeasurableSet,
    ENNReal.toReal_mul]
  rfl

private theorem invariant_sq {A : Set (ℤ → ℝ)} (ha : MeasurableSet A)
    (hi : ∀ d, translate d ⁻¹' A =ᵐ[productLaw ℤ] A) :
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
  obtain ⟨d,hd⟩ := cylinder_far hc
  have sub : A ≤ᵐ[ν] (C ∩ translate d ⁻¹' C ∪ (C ∆ A) ∪ translate d ⁻¹' (C ∆ A)) := by
    filter_upwards [hi d] with u h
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

theorem zero_one {A : Set (ℤ → ℝ)} (ha : MeasurableSet A)
    (hi : ∀ d, translate d ⁻¹' A =ᵐ[productLaw ℤ] A) :
    productLaw ℤ A = 0 ∨ productLaw ℤ Aᶜ = 0 := by
  have h := invariant_sq ha hi
  by_cases hz : (productLaw ℤ).real A = 0
  · exact Or.inl ((measureReal_eq_zero_iff ..).mp hz)
  right
  have he : (productLaw ℤ).real A = 1 := by
    apply le_antisymm measureReal_le_one
    exact le_of_mul_le_mul_left (by rwa [mul_one]) (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))
  apply (measureReal_eq_zero_iff ..).mp
  rw [probReal_compl_eq_one_sub ha, he, sub_self]

theorem x_preserving : MeasurePreserving x μ (productLaw ℤ) := by
  refine ⟨measurable_snd, ?_⟩
  unfold x
  rw [μ, Measure.map_snd_prod, measure_univ, one_smul]

/-- The independent mark is irrelevant for any event determined by the initial row. -/
theorem zero_one_x {P : (ℤ → ℝ) → Prop} (hm : MeasurableSet {u | P u})
    (hi : ∀ d, ∀ᵐ ω ∂μ, P (x (shift d ω)) ↔ P (x ω)) :
    (∀ᵐ ω ∂μ, P (x ω)) ∨ (∀ᵐ ω ∂μ, ¬ P (x ω)) := by
  let A := {u | P u}
  have hinv (d : ℤ) : translate d ⁻¹' A =ᵐ[productLaw ℤ] A := by
    have null : productLaw ℤ ((translate d ⁻¹' A) ∆ A) = 0 := by
      have m : MeasurableSet ((translate d ⁻¹' A) ∆ A) :=
        (hm.preimage (translate_preserving d).measurable).symmDiff hm
      rw [← x_preserving.measure_preimage m.nullMeasurableSet]
      apply measure_mono_null _ (ae_iff.mp (hi d))
      intro ω h
      rcases mem_symmDiff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact fun e => h2 (e.mp h1)
      · exact fun e => h2 (e.mpr h1)
    filter_upwards [show ∀ᵐ u ∂productLaw ℤ, u ∉ ((translate d ⁻¹' A) ∆ A) by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using null] with u h
    exact ⟨fun hl => by_contra fun hr => h (mem_symmDiff.mpr (Or.inl ⟨hl,hr⟩)),
      fun hr => by_contra fun hl => h (mem_symmDiff.mpr (Or.inr ⟨hr,hl⟩))⟩
  rcases zero_one hm hinv with h|h
  · right
    rw [ae_iff]
    simp only [not_not]
    exact (x_preserving.measure_preimage hm.nullMeasurableSet).trans h
  · left
    rw [ae_iff]
    exact (x_preserving.measure_preimage hm.compl.nullMeasurableSet).trans h

end PopStack.IID
end
end
