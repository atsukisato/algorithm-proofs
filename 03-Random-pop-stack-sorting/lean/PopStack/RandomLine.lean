module

public import PopStack.Measurable
public import PopStack.Drift
public import PopStack.BandLaw
public import PopStack.Main
public import PopStack.Endpoint
public import PopStack.ZeroOne

/-! # The actual random line and the translation invariant bounded event -/

@[expose] public section
noncomputable section
namespace PopStack
open MeasureTheory Filter Dynamics
open scoped Classical
namespace ThresholdLine

theorem gain_translate (v w : ThresholdLine) (a : ℤ)
    (hx : ∀ t j, v.x t j = w.x t (j+a)) (hq : v.q = w.q) {t : ℕ} (ht : 1 ≤ t) (i : ℤ) :
    v.gain t i = w.gain t (i+a) := by
  obtain ⟨l,r,h,hl,hr⟩ := v.cover t i
  have h' : LineRun (w.x t) (l+a) (r+a) := by
    constructor
    · simpa only [hx, show l-1+a=l+a-1 by omega] using h.left
    · simpa only [hx, show r+1+a=r+a+1 by omega] using h.right
    · intro j hj hk
      simpa only [hx, sub_add_cancel, show j-a+1+a=j+1 by omega] using
        h.dec (j-a) (by omega) (by omega)
  rcases hr.eq_or_lt with he|he
  · subst i
    simp [gain,v.stable _ _ h.right,w.stable _ _ h'.right]
  rw [v.gain_of_run ht h hl he,w.gain_of_run ht h' (by omega) (by omega),hx,hx,hq]

theorem bounded_translate (v w : ThresholdLine) (a : ℤ)
    (hx : ∀ t j, v.x t j = w.x t (j+a)) (hq : v.q = w.q) :
    v.Bounded 0 ↔ w.Bounded 0 := by
  have e : w.Bounded 0 ↔ w.Bounded (0+a) :=
    ⟨fun h => w.bounded_at h _, fun h => w.bounded_at h _⟩
  rw [e, bounded_iff_saturated, bounded_iff_saturated]
  apply eventually_congr
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [v.gain_translate w a hx hq ht, v.gain_translate w a hx hq (Nat.le_add_left 1 t)]

theorem gain_eq_meas {Ω : Type*} [MeasurableSpace Ω] (w : Ω → ThresholdLine) (q : ℝ)
    (hm : ∀ t i, Measurable (fun ω => (w ω).x t i)) (hq : ∀ ω, (w ω).q = q)
    {t : ℕ} (ht : 1 ≤ t) (i b : ℤ) :
    MeasurableSet {ω | (w ω).gain t i = b} := by
  have e : {ω | (w ω).gain t i = b} = {ω | ∃ l r, LineRun ((w ω).x t) l r ∧ l ≤ i ∧ i ≤ r ∧
      (if i = r then (0:ℤ) else
        (if (w ω).x t r ≤ q then 1 else 0) - (if (w ω).x t l ≤ q then 1 else 0)) = b} := by
    ext ω
    have f (l r : ℤ) (h : LineRun ((w ω).x t) l r) (hl : l ≤ i) (hr : i ≤ r) :
        (w ω).gain t i = (if i = r then (0:ℤ) else
          (if (w ω).x t r ≤ q then 1 else 0) - (if (w ω).x t l ≤ q then 1 else 0)) := by
      rcases hr.eq_or_lt with he|he
      · subst r
        simp [gain,(w ω).stable _ _ h.right]
      rw [ite_eq_right he.ne,(w ω).gain_of_run ht h hl he,hq ω]
    constructor
    · intro hb
      obtain ⟨l,r,h,hl,hr⟩ := (w ω).cover t i
      exact ⟨l,r,h,hl,hr,(f l r h hl hr).symm.trans hb⟩
    · rintro ⟨l,r,h,hl,hr,hb⟩
      exact (f l r h hl hr).trans hb
  rw [e]
  have bitMeas (j : ℤ) : Measurable (fun ω => if (w ω).x t j ≤ q then (1:ℤ) else 0) :=
    Measurable.ite (measurableSet_le (hm t _) measurable_const) measurable_const measurable_const
  refine someMeas (fun l => someMeas (fun r => ?_))
  change MeasurableSet ({ω | LineRun ((w ω).x t) l r} ∩ ({_ω : Ω | l ≤ i} ∩ ({_ω : Ω | i ≤ r} ∩
    {ω | (if i = r then (0:ℤ) else (if (w ω).x t r ≤ q then 1 else 0) - (if (w ω).x t l ≤ q then 1 else 0)) = b})))
  refine (run_meas (hm t) l r).inter ((MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ?_))
  by_cases h : i = r
  · simp only [ite_eq_left h]
    exact MeasurableSet.const _
  · simp only [ite_eq_right h]
    exact measurableSet_eq_fun ((bitMeas r).sub (bitMeas l)) measurable_const

theorem bounded_meas {Ω : Type*} [MeasurableSpace Ω] (w : Ω → ThresholdLine) (q : ℝ)
    (hm : ∀ t i, Measurable (fun ω => (w ω).x t i)) (hq : ∀ ω, (w ω).q = q)
    (i : ℤ) : MeasurableSet {ω | (w ω).Bounded i} := by
  have e : {ω | (w ω).Bounded i} =
      {ω | ∃ k : ℕ, ∀ t : ℕ, ∃ b : ℤ, (w ω).gain (k+t+1) i = b ∧
        (w ω).gain (k+t+1+1) i = 1-b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, bounded_iff_saturated, eventually_atTop]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,fun t => ⟨_,rfl,?_⟩⟩
      have := hk (k+t+1) (by omega)
      omega
    · rintro ⟨k,hk⟩
      refine ⟨k+1,fun t ht => ?_⟩
      obtain ⟨b,hb,hb'⟩ := hk (t-k-1)
      rw [show k+(t-k-1)+1 = t by omega] at hb hb'
      omega
  rw [e]
  exact someMeas (fun k => allMeas (fun t => someMeas (fun b =>
    (gain_eq_meas w q hm hq (show 1 ≤ k+t+1 by omega) i b).inter
    (gain_eq_meas w q hm hq (show 1 ≤ k+t+1+1 by omega) i (1-b)))))
end ThresholdLine

namespace IID

def sample (q : ℝ) (ω : Ω) : ThresholdLine := line (x ω) q

theorem sample_meas (q : ℝ) (t : ℕ) (i : ℤ) : Measurable fun ω => (sample q ω).x t i :=
  history_meas (x := x) (fun j => (measurable_pi_apply j).comp measurable_snd) t i

theorem sample_start (q : ℝ) : ∀ᵐ ω ∂μ, (sample q ω).x 0 = x ω := by
  filter_upwards [ae_regular] with ω h
  change start (x ω) = x ω
  simp [start,show Regular (x ω) from h]

def law : LineLaw μ where
  line := sample
  threshold _ _ := rfl
  same _ _ := rfl
  lowMeas := low_meas (sample_meas 0)
  reflect := IID.reflect (sample_meas 0) (sample_start 0)
  band := IID.band (sample_meas 0) (sample_start 0)
  drift q h u := IID.drift (sample_start q) q (fun _ => rfl) h u 0

theorem shift_bounded (q : ℝ) (a : ℤ) :
    ∀ᵐ ω ∂μ, (sample q (shift a ω)).Bounded 0 ↔ (sample q ω).Bounded 0 := by
  filter_upwards [ae_shift (sample_start q) a] with ω h
  exact ThresholdLine.bounded_translate _ _ a h rfl

theorem mirror_bounded (q : ℝ) :
    ∀ᵐ ω ∂μ, (sample (1-q) (mirror ω)).Bounded 0 ↔ (sample q ω).Bounded 0 := by
  filter_upwards [ae_mirror (sample_start q), sample_start q, ae_avoid q] with ω h h0 hav
  let w := sample q ω
  have avoid : ∀ i, w.x 0 i ≠ w.q := by
    change ∀ i, (sample q ω).x 0 i ≠ q
    rwa [h0]
  have ht : ∀ t i, (sample (1-q) (mirror ω)).x t i = (w.reflect avoid).x t (i+0) := by
    intro t i
    rw [add_zero]
    exact h t i
  rw [ThresholdLine.bounded_translate _ _ 0 ht rfl, w.reflect_bounded]
  exact ⟨fun hb => w.bounded_at hb _, fun hb => w.bounded_at hb _⟩

theorem plateau (h : ¬ law.NoPlateau) : ∃ a, law.Plateau a := by
  refine plateau_of_not_noPlateau law (sample_start 0) (sample_meas 0) ?_ ?_ h
  · intro q _ _
    exact zero_one_x (P := fun u => (line u q).Bounded 0)
      (ThresholdLine.bounded_meas (fun u => line u q) q
        (history_meas (x := fun u => u) measurable_pi_apply) (fun _ => rfl) 0)
      (shift_bounded q)
  · intro q _ _
    constructor
    · intro hb
      have hh := mirror_preserving.quasiMeasurePreserving.ae ((mirror_bounded q).and hb)
      filter_upwards [hh] with ω he
      have eq : mirror (mirror ω) = ω := by
        unfold mirror x
        simp
      rw [eq] at he
      exact he.1.mpr he.2
    · intro hb
      filter_upwards [mirror_bounded q,mirror_preserving.quasiMeasurePreserving.ae hb] with ω he hb'
      exact he.mp hb'

theorem sparse_of_no_interval (h : ∀ a, ¬ law.Plateau a) : SparsePivots := by
  apply sparse law (sample_start 0)
  by_contra hn
  obtain ⟨a,ha⟩ := plateau hn
  exact h a ha

end IID
end PopStack
end
end
