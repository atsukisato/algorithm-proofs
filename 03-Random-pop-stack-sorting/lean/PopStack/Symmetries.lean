module

public import PopStack.IID
public import PopStack.AnchorsTracks
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Symmetries and one-site laws on the integer line

The reversal rule commutes with translations and reverse-complement.
A mass transport indexed by the origin and destination of a label then
shows that every position has the original marginal distribution.
-/
@[expose] public section
noncomputable section

namespace PopStack.IID
open MeasureTheory Set Filter

def shift (a : ℤ) (ω : Ω) : Ω := (ω.1, fun i => x ω (i+a))

def mirror (ω : Ω) : Ω := (ω.1, fun i => 1-x ω (-i))

theorem shift_preserving (a : ℤ) : MeasurePreserving (shift a) μ μ := by
  have h : MeasurePreserving (fun u : ℤ → ℝ => fun i => u (i+a))
      (productLaw ℤ) (productLaw ℤ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => unitLaw) (f := fun i => i+a) (by intros i j h; exact add_right_cancel h)⟩
  exact (MeasurePreserving.id unitLaw).prod h

theorem complement_preserving :
    MeasurePreserving (fun y : ℝ => 1-y) unitLaw unitLaw := by
  have hp := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ico (a := (0:ℝ)) (b := 1))
  have hs : (fun y : ℝ => 1-y) ⁻¹' Ico 0 1 = Ioc 0 1 := by
    ext y
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [hs, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at hp
  exact hp

theorem mirror_preserving : MeasurePreserving mirror μ μ := by
  have h : MeasurePreserving (fun u : ℤ → ℝ => fun i => u (-i))
      (productLaw ℤ) (productLaw ℤ) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ => unitLaw) (f := fun i => -i) neg_injective⟩
  have g : MeasurePreserving (fun u : ℤ → ℝ => fun i => 1-u i)
      (productLaw ℤ) (productLaw ℤ) := by
    refine ⟨by fun_prop, ?_⟩
    unfold productLaw
    rw [Measure.infinitePi_map_pi _ (f := fun _ y => 1-y)
      (fun _ => complement_preserving.measurable)]
    simp_rw [complement_preserving.map_eq]
  exact (MeasurePreserving.id unitLaw).prod (g.comp h)

theorem label_preserving (i : ℤ) : MeasurePreserving (fun ω => x ω i) μ unitLaw := by
  have hv : MeasurePreserving Prod.snd μ (productLaw ℤ) := by
    refine ⟨measurable_snd, ?_⟩
    rw [μ, Measure.map_snd_prod, measure_univ, one_smul]
  exact (show MeasurePreserving (fun u : ℤ → ℝ => u i) (productLaw ℤ) unitLaw from
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩).comp hv

theorem translated (v w : ThresholdLine) (a : ℤ)
    (h : ∀ i, v.x 0 i = w.x 0 (i+a)) (t : ℕ) (i : ℤ) :
    v.x t i = w.x t (i+a) := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    obtain ⟨l,r,u,hl,hr⟩ := v.cover t i
    have run : LineRun (w.x t) (l+a) (r+a) := by
      constructor
      · simpa only [ih, show l-1+a=l+a-1 by omega] using u.left
      · simpa only [ih, show r+1+a=r+a+1 by omega] using u.right
      · intro j hj hk
        simpa only [ih, show j-a+1+a=j+1 by omega, sub_add_cancel] using
          u.dec (j-a) (by omega) (by omega)
    rw [v.flip _ _ _ _ u hl hr, w.flip _ _ _ _ run (by omega) (by omega), ih,
      show l+a+(r+a)-(i+a)=l+r-i+a by omega]

theorem mirrored (v w : ThresholdLine)
    (h : ∀ i, v.x 0 i = 1-w.x 0 (-i)) (t : ℕ) (i : ℤ) :
    v.x t i = 1-w.x t (-i) := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    obtain ⟨l,r,u,hl,hr⟩ := v.cover t i
    have run : LineRun (w.x t) (-r) (-l) := by
      constructor
      · have hu := u.right
        rw [ih, ih, show -(r+1) = -r-1 by omega] at hu
        linarith
      · have hu := u.left
        rw [ih, ih, show -(l-1) = -l+1 by omega] at hu
        linarith
      · intro j hj hk
        have hu := u.dec (-j-1) (by omega) (by omega)
        rw [ih, ih, show -(-j-1+1)=j by omega, show -(-j-1)=j+1 by omega] at hu
        linarith
    rw [v.flip _ _ _ _ u hl hr, w.flip _ _ _ _ run (by omega) (by omega), ih,
      show -r + -l - -i = -(l+r-i) by omega]

variable {w : Ω → ThresholdLine}
  (hm : ∀ t i, Measurable (fun ω => (w ω).x t i))
  (hx : ∀ᵐ ω ∂μ, (w ω).x 0 = x ω)

include hx in
theorem ae_shift (a : ℤ) :
    ∀ᵐ ω ∂μ, ∀ t i, (w (shift a ω)).x t i = (w ω).x t (i+a) := by
  filter_upwards [hx, (shift_preserving a).quasiMeasurePreserving.ae hx] with ω h h'
  exact translated _ _ a (fun i => by rw [h', h]; rfl)

include hx in
theorem ae_mirror : ∀ᵐ ω ∂μ, ∀ t i, (w (mirror ω)).x t i = 1-(w ω).x t (-i) := by
  filter_upwards [hx, mirror_preserving.quasiMeasurePreserving.ae hx] with ω h h'
  exact mirrored _ _ (fun i => by rw [h', h]; rfl)

include hm in
theorem low_meas (q : ℝ) (t : ℕ) :
    MeasurableSet {ω | (w ω).Center t 0 ∧ (w ω).x t 0 ≤ q} :=
  ((measurableSet_lt (hm t _) (hm t _)).inter
    (measurableSet_lt (hm t _) (hm t _))).inter (measurableSet_le (hm t _) measurable_const)

include hm hx in
theorem reflect (q : ℝ) (t : ℕ) :
    μ.real {ω | (w ω).Center t 0 ∧ 1-q < (w ω).x t 0} ≤
      μ.real {ω | (w ω).Center t 0 ∧ (w ω).x t 0 ≤ q} := by
  rw [measureReal_def, measureReal_def,
    ← mirror_preserving.measure_preimage (low_meas hm q t).nullMeasurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_mirror hx] with ω h
  rintro ⟨⟨l,r⟩,u⟩
  simp only [ThresholdLine.Center, ThresholdLine.down, neg_add_cancel, Set.mem_preimage,
    mem_ofPred_eq, h, neg_zero, zero_sub, neg_neg, zero_add] at l r ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

/-- The mass sent from site i of the initial row to site j of row t. -/
private def send (w : Ω → ThresholdLine) (t : ℕ) (S : Set ℝ) (i j : ℤ) : Set Ω :=
  {ω | (w ω).x t j = (w ω).x 0 i ∧ (w ω).x 0 i ∈ S}

include hm in
private theorem send_meas (t : ℕ) {S : Set ℝ} (hs : MeasurableSet S) (i j : ℤ) :
    MeasurableSet (send w t S i j) :=
  (measurableSet_eq_fun (hm t j) (hm 0 i)).inter (hs.preimage (hm 0 i))

include hm hx in
private theorem send_eq (t : ℕ) {S : Set ℝ} (hs : MeasurableSet S) (i j : ℤ) :
    μ (send w t S i j) = μ (send w t S j (j+j-i)) := by
  rw [← (shift_preserving (j-i)).measure_preimage (send_meas hm t hs i j).nullMeasurableSet]
  apply measure_congr
  filter_upwards [ae_shift hx (j-i)] with ω h
  simp only [send, mem_preimage, mem_ofPred_eq, h, show i+(j-i)=j by omega,
    show j+(j-i)=j+j-i by omega]

include hm hx in
theorem marginal (t : ℕ) (j : ℤ) {S : Set ℝ} (hs : MeasurableSet S) :
    μ {ω | (w ω).x t j ∈ S} = unitLaw S := by
  have hd : ∀ᵐ ω ∂μ, ∀ s, Function.Injective ((w ω).x s) := by
    filter_upwards [hx, ae_distinct] with ω h h'
    exact (w ω).row_distinct (by rwa [h])
  have din : Pairwise (Function.onFun (AEDisjoint μ) (fun i => send w t S i j)) := by
    intro i k ne
    apply show (∀ᵐ ω ∂μ, ω ∉ send w t S i j ∩ send w t S k j) → _ from
      fun hh => by simpa only [ae_iff, not_not, ofPred_mem_eq, Function.onFun, AEDisjoint] using hh
    filter_upwards [hd] with ω h
    exact fun ⟨a,b⟩ => ne (h 0 (a.1.symm.trans b.1))
  have dout : Pairwise (Function.onFun (AEDisjoint μ) (send w t S j)) := by
    intro i k ne
    apply show (∀ᵐ ω ∂μ, ω ∉ send w t S j i ∩ send w t S j k) → _ from
      fun hh => by simpa only [ae_iff, not_not, ofPred_mem_eq, Function.onFun, AEDisjoint] using hh
    filter_upwards [hd] with ω h
    exact fun ⟨a,b⟩ => ne (h t (a.1.trans b.1.symm))
  have incoming : {ω | (w ω).x t j ∈ S} = ⋃ i, send w t S i j := by
    ext ω
    simp only [send, mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := (w ω).origin t j
      exact ⟨i,hi,hi ▸ h⟩
    · rintro ⟨i,hi,h⟩
      rwa [hi]
  have outgoing : {ω | (w ω).x 0 j ∈ S} = ⋃ i, send w t S j i := by
    ext ω
    simp only [send, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun h => ((w ω).reaches t j).imp (fun _ he => ⟨he,h⟩),fun ⟨_,_,h⟩ => h⟩
  calc
    _ = ∑' i, μ (send w t S i j) := by
      rw [incoming, measure_iUnion₀ din (fun i => (send_meas hm t hs i j).nullMeasurableSet)]
    _ = ∑' i, μ (send w t S j (j+j-i)) := tsum_congr (fun i => send_eq hm hx t hs i j)
    _ = ∑' i, μ (send w t S j i) := (Equiv.subLeft (j+j)).tsum_eq (fun i => μ (send w t S j i))
    _ = μ {ω | (w ω).x 0 j ∈ S} := by
      rw [outgoing, measure_iUnion₀ dout (fun i => (send_meas hm t hs j i).nullMeasurableSet)]
    _ = unitLaw S := by
      rw [← (label_preserving j).measure_preimage hs.nullMeasurableSet]
      apply measure_congr
      filter_upwards [hx] with ω h
      simp only [mem_preimage, h]

include hm hx in
theorem uniform (t : ℕ) (i : ℤ) (b c : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    μ.real {ω | (w ω).x t i ∈ Ioc b c} = c-b := by
  have hsub : Ioc b c ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hb hc
  rw [measureReal_def, marginal hm hx _ _ measurableSet_Ioc, unitLaw,
    Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)]

include hm hx in
theorem band (q : ℝ) (hq : 0 < q) (hu : q < 1/2) (t : ℕ) :
    μ.real {ω | q < (w ω).x t 0 ∧ (w ω).x t 0 ≤ 1-q} ≤ 1-2*q := by
  have h := uniform hm hx t 0 q (1-q) hq.le (by linarith) (by linarith)
  rw [show 1-q-q=1-2*q by ring] at h
  exact h.le

end PopStack.IID
end
end
