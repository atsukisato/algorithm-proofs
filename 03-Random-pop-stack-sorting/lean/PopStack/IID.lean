module

public import PopStack.Transfer
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Coupling all uniform finite permutations to one independent sequence

The first coordinate supplies the mark. The second is the doubly infinite
sequence of real labels. Almost surely the marked finite windows exhaust
the line in both directions. Stable sorting defines the rank map even on
the null set of ties.
-/
@[expose] public section
noncomputable section

namespace PopStack.IID

open Filter MeasureTheory Set

/-- One independent uniform mark and a sequence of independent uniform labels. -/
abbrev Ω := ℝ × (ℤ → ℝ)

def unitLaw : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by
    rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Ico]
    simp

instance : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance

def productLaw (ι : Type) : Measure (ι → ℝ) :=
  Measure.infinitePi (fun _ : ι => unitLaw)

instance (ι : Type) : IsProbabilityMeasure (productLaw ι) := by
  unfold productLaw
  infer_instance

def μ : Measure Ω := unitLaw.prod (productLaw ℤ)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def x (ω : Ω) : ℤ → ℝ := ω.2

theorem product_distinct (ι : Type) [Countable ι] :
    ∀ᵐ f ∂productLaw ι, Function.Injective f := by
  have hdiag : (unitLaw.prod unitLaw) (diagonal ℝ) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have he (a : ℝ) : Prod.mk a ⁻¹' diagonal ℝ = {a} := by
      ext b
      exact eq_comm
    simp_rw [he, measure_singleton]
    simp
  have hp : ∀ᵐ f ∂productLaw ι, ∀ i j, f i = f j → i = j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    have ht : ∀ᵐ f ∂productLaw ι, f i ≠ f j := by
      rw [ae_iff]
      simp only [not_not]
      have he := Measure.infinitePi_map_eval_prod (P := fun _ : ι => unitLaw) hij
      rw [← he, Measure.map_apply (by fun_prop) measurableSet_diagonal] at hdiag
      exact hdiag
    filter_upwards [ht] with f hf
    exact fun he => (hf he).elim
  exact hp.mono (fun _ h _ _ => h _ _)

theorem ae_distinct : ∀ᵐ ω ∂μ, Function.Injective (x ω) := by
  apply ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable
  rw [μ, Measure.map_snd_prod, measure_univ, one_smul]
  exact product_distinct ℤ

theorem ae_open : ∀ᵐ y ∂unitLaw, y ∈ Ioo (0:ℝ) 1 := by
  have h : ∀ᵐ y ∂unitLaw, y ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton _
  have h' : ∀ᵐ y ∂unitLaw, y ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
  filter_upwards [h,h'] with y hy hyy
  exact ⟨lt_of_le_of_ne hyy.1 hy.symm, hyy.2⟩

theorem ae_mark : ∀ᵐ ω ∂μ, ω.1 ∈ Ioo (0:ℝ) 1 := by
  apply ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable
  rw [μ, Measure.map_fst_prod, measure_univ, one_smul]
  exact ae_open

theorem ae_labels : ∀ᵐ ω ∂μ, ∀ i, x ω i ∈ Ioo (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (f := Prod.snd)
    (p := fun z : ℤ → ℝ => z i ∈ Ioo (0:ℝ) 1) measurable_snd.aemeasurable
  rw [μ, Measure.map_snd_prod, measure_univ, one_smul]
  apply ae_of_ae_map (f := fun z : ℤ → ℝ => z i) (measurable_pi_apply _).aemeasurable
  rw [productLaw, Measure.infinitePi_map_eval]
  exact ae_open

variable {n : ℕ}

def tupleRank (v : Fin n → ℝ) : Perms n := (Tuple.sort v).symm

private theorem rank_event (π : Perms n) :
    MeasurableSet {v | tupleRank v = π} := by
  have he : {v | tupleRank v = π} =
      {v : Fin n → ℝ | (∀ i j, i ≤ j → v (π.symm i) ≤ v (π.symm j)) ∧
        (∀ i j, i ≤ j → v (π.symm i) = v (π.symm j) → π.symm i ≤ π.symm j)} := by
    ext v
    simp only [mem_ofPred_eq]
    have h : tupleRank v = π ↔ π.symm = Tuple.sort v := by
      constructor <;> intro eq <;> simpa [tupleRank] using (congrArg Equiv.symm eq).symm
    rw [h, Tuple.eq_sort_iff]
    exact Iff.rfl
  rw [he, ofPred_and]
  apply MeasurableSet.inter
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : i ≤ j
    · simp only [h, forall_const]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [h]
  · rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases h : i ≤ j
    · by_cases h' : π.symm i ≤ π.symm j
      · simp [h']
      · simp only [h, h', imp_false, forall_const]
        exact (measurableSet_eq_fun (f := fun v : Fin n → ℝ => v (π.symm i))
          (g := fun v => v (π.symm j)) (measurable_pi_apply _) (measurable_pi_apply _)).compl
    · simp [h]

private theorem rank_iff {v : Fin n → ℝ} (hv : Function.Injective v)
    (π : Perms n) : tupleRank v = π ↔ Monotone (v ∘ π.symm) := by
  constructor
  · rintro rfl
    exact Tuple.monotone_sort v
  · intro hm
    have h : π.symm = Tuple.sort v := by
      apply Equiv.ext
      intro i
      exact hv (congrFun (Tuple.unique_monotone hm (Tuple.monotone_sort v)) i)
    simpa [tupleRank] using (congrArg Equiv.symm h).symm

private theorem rank_eq_mass (π : Perms n) :
    (productLaw (Fin n)).real {v | tupleRank v = π} =
      (productLaw (Fin n)).real {v | tupleRank v = (1 : Perms n)} := by
  let f := fun (v : Fin n → ℝ) (j : Fin n) => v (π.symm j)
  have hm : Measure.map f (productLaw (Fin n)) = productLaw (Fin n) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin n => unitLaw) π.symm.injective
  calc
    _ = (productLaw (Fin n)).real (f ⁻¹' {v | tupleRank v = (1 : Perms n)}) := by
      apply measureReal_congr
      filter_upwards [product_distinct (Fin n)] with v hv
      simp only [mem_preimage, mem_ofPred_eq]
      rw [rank_iff hv, rank_iff (v := f v) (hv.comp π.symm.injective)]
      exact Iff.rfl
    _ = _ := by
      rw [measureReal_def, ← Measure.map_apply (show Measurable f by unfold f; fun_prop)
        (rank_event _), hm, measureReal_def]

theorem rank_uniform (π : Perms n) :
    (productLaw (Fin n)).real {v | tupleRank v = π} = 1 / (Fintype.card (Perms n) : ℝ) := by
  let A := fun σ : Perms n => {v | tupleRank v = σ}
  have hc : (⋃ σ, A σ) = univ := iUnion_eq_univ_iff.mpr (fun v => ⟨tupleRank v, rfl⟩)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro σ τ h
    exact disjoint_left.mpr fun _ h₁ h₂ => h (h₁.symm.trans h₂)
  have htot : (productLaw (Fin n)).real (⋃ σ, A σ) = 1 := by rw [hc, probReal_univ]
  rw [measureReal_iUnion_fintype hd rank_event] at htot
  have he (σ : Perms n) : (productLaw (Fin n)).real (A σ) =
      (productLaw (Fin n)).real (A π) := (rank_eq_mass σ).trans (rank_eq_mass π).symm
  simp_rw [he] at htot
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
  have hp : (0 : ℝ) < Fintype.card (Perms n) := Nat.cast_pos.mpr Fintype.card_pos
  rw [eq_div_iff hp.ne', mul_comm]
  exact htot

def segment (n : ℕ) (o : ℤ) (u : ℤ → ℝ) (j : Fin n) : ℝ := u (j.val - o)

private theorem segment_meas (n : ℕ) (o : ℤ) : Measurable (segment n o) := by
  unfold segment
  fun_prop

private theorem segment_mass (n : ℕ) (o : ℤ) (π : Perms n) :
    (productLaw ℤ).real {u | tupleRank (segment n o u) = π} =
      1 / (Fintype.card (Perms n) : ℝ) := by
  have hinj : Function.Injective (fun j : Fin n => (j.val : ℤ) - o) := by
    intro a b he
    dsimp only at he
    exact Fin.ext (by omega)
  have hm : Measure.map (segment n o) (productLaw ℤ) = productLaw (Fin n) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => unitLaw) hinj
  rw [← rank_uniform π, measureReal_def, measureReal_def, ← hm,
    Measure.map_apply (segment_meas _ _) (rank_event _)]
  rfl

/-- The same independent mark is scaled for every window size. -/
def mark (n : ℕ) (ω : Ω) : ℤ := ⌊ω.1 * n⌋

def rank (n : ℕ) (ω : Ω) : Perms n :=
  tupleRank (segment n (mark n ω) (x ω))

private def markEvent (n : ℕ) (i : ℤ) := {y : ℝ | ⌊y*n⌋ = i}

private theorem mark_meas (n : ℕ) (i : ℤ) : MeasurableSet (markEvent n i) := by
  simp only [markEvent, Int.floor_eq_iff, ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem rectangle (n : ℕ) (π : Perms n) (i : ℤ) :
    {ω | rank n ω = π ∧ mark n ω = i} =
      markEvent n i ×ˢ {u | tupleRank (segment n i u) = π} := by
  ext ω
  change (tupleRank (segment n (mark n ω) (x ω)) = π ∧ mark n ω = i) ↔
    (mark n ω = i ∧ tupleRank (segment n i (x ω)) = π)
  by_cases h : mark n ω = i <;> simp [h]

theorem measurable (n : ℕ) (π : Perms n) (i : ℤ) :
    MeasurableSet {ω | rank n ω = π ∧ mark n ω = i} := by
  rw [rectangle]
  exact (mark_meas n i).prod ((rank_event π).preimage (segment_meas n i))

private theorem mark_mass (n : ℕ) (i : ℤ) (hi : 0 ≤ i) (hi' : i < (n : ℤ)) :
    unitLaw.real (markEvent n i) = 1 / n := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have ha : markEvent n i = Ico ((i:ℝ)/n) (((i:ℝ)+1)/n) := by
    ext y
    simp only [markEvent, mem_ofPred_eq, Int.floor_eq_iff, mem_Ico,
      div_le_iff₀ hn', lt_div_iff₀ hn']
  have hsub : markEvent n i ⊆ Ico (0:ℝ) 1 := by
    rw [ha]
    apply Ico_subset_Ico
    · exact div_nonneg (by exact_mod_cast hi) hn'.le
    · rw [div_le_iff₀ hn', one_mul]
      exact_mod_cast (show i + 1 ≤ (n:ℤ) by omega)
  rw [unitLaw, measureReal_restrict_apply (mark_meas _ _), inter_eq_self_of_subset_left hsub,
    ha, Real.volume_real_Ico, ← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]

/-- Every permissible pair of a rank permutation and marked position
has its required joint probability. -/
theorem joint (n : ℕ) (π : Perms n) (i : ℤ) (hi : 0 ≤ i) (hi' : i < (n : ℤ)) :
    μ.real {ω | rank n ω = π ∧ mark n ω = i} =
    1 / ((Fintype.card (Perms n) : ℝ) * n) := by
  rw [rectangle, μ, measureReal_prod_prod, mark_mass _ _ hi hi', segment_mass]
  ring

private def expand (v : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then v (Tuple.sort v ⟨i,h⟩) else (i:ℝ)+1

private theorem expand_strict {v : Fin n → ℝ} (hv : Function.Injective v)
    (hu : ∀ i, v i < 1) : StrictMono (expand v) := by
  intro i j hij
  unfold expand
  split
  next hi =>
    split
    next hj =>
      exact (Tuple.monotone_sort v).strictMono_of_injective
        (hv.comp (Tuple.sort v).injective)
        (show (⟨i,hi⟩ : Fin n) < ⟨j,hj⟩ from hij)
    next =>
      exact lt_of_lt_of_le (hu _) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  next hi =>
    rw [dite_eq_right (show ¬ j < n by omega)]
    exact add_lt_add_left (by exact_mod_cast hij) _

private theorem expand_rank (v : Fin n → ℝ) (i : Fin n) :
    expand v (tupleRank v i).val = v i := by
  simp [expand, tupleRank]

private theorem left_right (ω : Ω) (hω : ω.1 ∈ Ioo (0:ℝ) 1) (i : ℤ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ mark n ω + i ∧ mark n ω + i < n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((1-(i:ℝ))/ω.1)),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((i:ℝ)/(1-ω.1)))] with n hl hu
  have hl' := (div_lt_iff₀' hω.1).mp hl
  have hu' := (div_lt_iff₀' (sub_pos.mpr hω.2)).mp hu
  unfold mark
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_add, Int.cast_zero]
    linarith [Int.lt_floor_add_one (ω.1*n)]
  · apply (Int.cast_lt (R := ℝ)).mp
    rw [Int.cast_add, Int.cast_natCast]
    linarith [Int.floor_le (ω.1*n)]

/-- A single event of full probability suffices for all positions. The
strict embeddings turn each finite rank back into its initial real value. -/
theorem exhaust : ∀ᵐ ω ∂μ, ∃ d : ℕ → ℕ → ℝ, (∀ n, StrictMono (d n)) ∧
    ∀ i : ℤ, ∀ᶠ n : ℕ in atTop,
      AtLabel (input (rank n ω)) (d n) (mark n ω+i) (x ω i) := by
  filter_upwards [ae_distinct, ae_mark, ae_labels] with ω hd hm hx
  let v := fun n => segment n (mark n ω) (x ω)
  refine ⟨fun n => expand (v n), ?_, ?_⟩
  · intro n
    apply expand_strict
    · intro i j he
      have he' : (i.val : ℤ) - mark n ω = j.val - mark n ω := hd he
      exact Fin.ext (by omega)
    · intro i
      exact (hx _).2
  · intro i
    filter_upwards [left_right ω hm i] with n hn
    let j : Fin n := ⟨(mark n ω+i).toNat, by omega⟩
    refine ⟨hn.1, (rank n ω j).val, ?_, ?_⟩
    · rw [input, List.getElem?_ofFn, dite_eq_left (by omega)]
    · rw [show rank n ω = tupleRank (v n) by rfl, expand_rank]
      dsimp only [v, segment, j]
      rw [show (↑(mark n ω+i).toNat : ℤ) - mark n ω = i by omega]

/-- Build the marked-window sampling required by the transfer theorem
whenever the initial row agrees almost surely with this concrete input. -/
def sampling (L : LineLaw μ) (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω) : L.Sampling where
  rank := rank
  mark := mark
  measurable := measurable
  joint n π i hi := joint n π i (mem_cuts.mp hi).1 (by have := mem_cuts.mp hi; omega)
  exhaust := by
    filter_upwards [exhaust, hx] with ω he hω
    unfold Exhausts
    rw [hω]
    exact he
  center t := by
    have eq : {ω | (L.line 0 ω).Center t 0} =
        ⋃ k : ℕ, {ω | (L.line 0 ω).Center t 0 ∧ (L.line 0 ω).x t 0 ≤ k} := by
      ext ω
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fun h => (exists_nat_gt ((L.line 0 ω).x t 0)).imp
        (fun _ hk => ⟨h,hk.le⟩), fun ⟨_,h,_⟩ => h⟩
    rw [eq]
    exact MeasurableSet.iUnion (fun k => L.lowMeas k t)

theorem sparse (L : LineLaw μ) (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (h : L.NoPlateau) : SparsePivots :=
  (sampling L hx).sparse h

end PopStack.IID
end
end
