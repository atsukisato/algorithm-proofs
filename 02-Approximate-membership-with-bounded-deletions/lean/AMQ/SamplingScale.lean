module

public import AMQ.Guards
public import AMQ.Cover
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Choosing the sampling parameters

Use a subuniverse on the scale of n/ε and a threshold on the scale of n.
The total reservoir per stage grows faster than the initial entropy deficit
and the cost of recording any fixed number of blocks, yet occupies o(n) keys.
-/

namespace AMQ

open Filter Topology Real

variable {ι : Type*} {l : Filter ι} {u n d : ι → ℕ} {ε : ι → ℝ}

private theorem select_levels (k : ℕ) (P₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P H₀ K₀ : ℝ, 0 < H₀ ∧ 0 < K₀ ∧ 0 ≤ P ∧ P₀ < P ∧
      log (K₀ / H₀) < P ∧ H₀⁻¹ + ((k : ℝ) + 1) * (P + 1) * (1 + H₀) / K₀ < δ := by
  let H₀ := 2 / δ
  have hH : 0 < H₀ := by unfold H₀; positivity
  have h₁ : Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h₀ : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h : Tendsto (fun x : ℝ =>
      ((k : ℝ) + 1) * (x + 1 + 1) * (1 + H₀) / (H₀ * exp x)) atTop (𝓝 0) := by
    have g := (h₁.add (h₀.const_mul 2)).const_mul (((k : ℝ) + 1) * (1 + H₀) / H₀)
    simp only [mul_zero, add_zero] at g
    refine g.congr fun x => ?_
    rw [exp_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  obtain ⟨x,hx,hg⟩ :=
    ((eventually_gt_atTop (max P₀ 0)).and (h.eventually_lt_const (half_pos hδ))).exists
  obtain ⟨hP,hx'⟩ := max_lt_iff.mp hx
  refine ⟨x + 1, H₀, H₀ * exp x, hH, by positivity, by linarith, by linarith, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ hH.ne', log_exp]
    linarith
  · have he : H₀⁻¹ = δ / 2 := inv_div _ _
    rw [he]
    linarith only [hg]

private theorem ceil_scale {z a : ι → ℝ} {a₀ : ℝ}
    (hz : Tendsto z l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < z i)
    (ha : Tendsto a l (𝓝 a₀)) (ha' : ∀ᶠ i in l, 0 ≤ a i) :
    Tendsto (fun i => (⌈a i / z i⌉₊ : ℝ) * z i) l (𝓝 a₀) := by
  have hu := ha.add hz
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hu ?_ ?_
  · filter_upwards [hp] with i hi
    exact (div_le_iff₀ hi).mp (Nat.le_ceil _)
  · filter_upwards [hp, ha'] with i hi hia
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hia hi.le)).le hi.le
    rwa [add_mul, div_mul_cancel₀ _ hi.ne', one_mul] at h

private theorem small_log {z : ι → ℝ} (hz : Tendsto z l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < z i) :
    Tendsto (fun i => z i * log (1 / z i)) l (𝓝 0) := by
  have hz' : Tendsto z l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hz,hp⟩
  simpa only [Function.comp_def, pow_one, one_mul, mul_one, add_zero, div_inv_eq_mul,
    one_div, mul_comm] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_inv_nhdsGT_zero.comp hz')

private theorem choose_interval {N n d : ℕ} (hn : 0 < (n : ℝ)) (hd : 0 < (d : ℝ))
    (hle : (d : ℝ) / n ≤ 1) (B : ℕ) :
    0 ≤ log (N.choose (B * d)) ∧
    log (N.choose (B * d)) / n ≤
      B * ((d : ℝ) / n * log (1 / ((d : ℝ) / n))) + ((N : ℝ) / n) * (d / n : ℝ) := by
  have hx : 0 < (d : ℝ) / n := div_pos hd hn
  have hl : 0 ≤ log (1 / ((d : ℝ) / n)) :=
    log_nonneg ((one_le_div hx).mpr hle)
  by_cases hb : B * d ≤ N
  · have h := AMQ.weighted_log_choose hb (log (1 / ((d : ℝ) / n)))
    rw [Nat.cast_mul, exp_neg, exp_log (by positivity), one_div, inv_inv] at h
    refine ⟨log_nonneg (by exact_mod_cast Nat.choose_pos hb),
      (div_le_div_of_nonneg_right h hn.le).trans_eq ?_⟩
    simp only [one_div]
    ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hb), Nat.cast_zero, log_zero, zero_div]
    exact ⟨le_rfl, by positivity⟩

private theorem small_choose {b N : ι → ℕ} {C : ℝ}
    (hn : ∀ᶠ i in l, 0 < (n i : ℝ)) (hd : ∀ᶠ i in l, 0 < (d i : ℝ))
    (hz : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 C))
    (h₁ : Tendsto (fun i => ((d i : ℝ) / n i) / (b i * d i / n i : ℝ)) l (𝓝 0))
    (h₂ : Tendsto (fun i => ((d i : ℝ) / n i * log (1 / ((d i : ℝ) / n i))) /
        (b i * d i / n i : ℝ)) l (𝓝 0)) (B : ℕ) :
    Tendsto (fun i => log ((N i).choose (B * d i)) / (b i * d i : ℝ)) l (𝓝 0) := by
  have h := (h₂.const_mul (B : ℝ)).add (hN.mul h₁)
  simp only [mul_zero, add_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hn,hd,hz.eventually_lt_const one_pos] with i hni hdi hi
    exact div_nonneg (choose_interval (N := N i) hni hdi hi.le B).1 (by positivity)
  · filter_upwards [hn,hd,hz.eventually_lt_const one_pos] with i hni hdi hi
    have hh := (choose_interval (N := N i) hni hdi hi.le B).2
    have hg := div_le_div_of_nonneg_right hh
      (by positivity : 0 ≤ (b i * d i / n i : ℝ))
    rw [div_div_div_cancel_right₀ hni.ne', add_div, mul_div_assoc, mul_div_assoc
      ((N i : ℝ) / n i)] at hg
    exact hg

/-- The square root of the sum of three normalized costs dominates each of
them, even after rounding the number of branches up to an integer. -/
private theorem reservoir_scale {r : ι → ℝ}
    (hn : ∀ᶠ i in l, 0 < (n i : ℝ)) (hd : ∀ᶠ i in l, 0 < d i)
    (hz : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hr : Tendsto (fun i => r i / n i) l (𝓝 0)) (hr' : ∀ᶠ i in l, 0 ≤ r i) :
    ∃ b : ι → ℕ, (∀ᶠ i in l, 0 < b i) ∧
      Tendsto (fun i => (b i * d i / n i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => 1 / (b i * d i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => (d i : ℝ) / (b i * d i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => r i / (b i * d i : ℝ)) l (𝓝 0) ∧
      ∀ (N : ι → ℕ) (C : ℝ), Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 C) →
        ∀ B : ℕ, Tendsto (fun i => log ((N i).choose (B * d i)) / (b i * d i : ℝ)) l (𝓝 0) := by
  let z := fun i => (d i : ℝ) / n i
  let s := fun i => r i / n i
  let y := fun i => z i * log (1 / z i)
  let a := fun i => √(z i + s i + y i)
  let b := fun i => ⌈a i / z i⌉₊
  let q := fun i => (b i * d i / n i : ℝ)
  have hd' : ∀ᶠ i in l, 0 < (d i : ℝ) := hd.mono fun _ h => Nat.cast_pos.mpr h
  have hp : ∀ᶠ i in l, 0 < z i := (hd'.and hn).mono fun _ h => div_pos h.1 h.2
  have hy : Tendsto y l (𝓝 0) := small_log hz hp
  have ha : Tendsto a l (𝓝 0) := by
    simpa [a,z,s] using ((hz.add hr).add hy).sqrt
  have hp' : ∀ᶠ i in l, 0 < z i ∧ 0 ≤ s i ∧ 0 ≤ y i ∧ 0 < a i ∧
      a i ^ 2 = z i + s i + y i := by
    filter_upwards [hp,hr',hz.eventually_lt_const one_pos] with i hzi hri hzi'
    have hs : 0 ≤ s i := div_nonneg hri (Nat.cast_nonneg _)
    have hyi : 0 ≤ y i := mul_nonneg hzi.le (log_nonneg ((one_le_div hzi).mpr hzi'.le))
    have hi : 0 < z i + s i + y i := by positivity
    exact ⟨hzi,hs,hyi,sqrt_pos.mpr hi,sq_sqrt hi.le⟩
  have hq : Tendsto q l (𝓝 0) := by
    simpa only [q,b,z,mul_div_assoc] using
      ceil_scale hz hp ha (hp'.mono fun _ h => h.2.2.2.1.le)
  have hqa : ∀ᶠ i in l, a i ≤ q i := by
    filter_upwards [hp] with i hi
    rw [show q i = b i * z i from mul_div_assoc _ _ _]
    exact (div_le_iff₀ hi).mp (Nat.le_ceil _)
  have hbound (w : ι → ℝ) (hw : ∀ᶠ i in l, 0 ≤ w i ∧ w i ≤ a i ^ 2) :
      Tendsto (fun i => w i / q i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ha
    · filter_upwards [hw] with i hi
      exact div_nonneg hi.1 (by unfold q; positivity)
    · filter_upwards [hw,hqa,hp'] with i hi hi' h
      have hai := h.2.2.2.1
      rw [div_le_iff₀ (hai.trans_le hi')]
      exact hi.2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left hi' hai.le)
  have h₁ := hbound z (by
    filter_upwards [hp'] with i h
    obtain ⟨hi,hs,hy',_,he⟩ := h
    exact ⟨hi.le, by linarith only [he,hs,hy']⟩)
  have h₂ := hbound y (by
    filter_upwards [hp'] with i h
    obtain ⟨hi,hs,hy',_,he⟩ := h
    exact ⟨hy', by linarith only [he,hs,hi]⟩)
  have h₃ := hbound s (by
    filter_upwards [hp'] with i h
    obtain ⟨hi,hs,hy',_,he⟩ := h
    exact ⟨hs, by linarith only [he,hy',hi]⟩)
  have hsmall : Tendsto (fun i => (d i : ℝ) / (b i * d i : ℝ)) l (𝓝 0) := by
    refine h₁.congr' ?_
    filter_upwards [hn] with i hni
    exact div_div_div_cancel_right₀ hni.ne' _ _
  refine ⟨b, ?_, hq, ?_, hsmall, ?_, fun N _ hN => small_choose hn hd' hz hN h₁ h₂⟩
  · exact hp'.mono fun _ h => Nat.ceil_pos.mpr (div_pos h.2.2.2.1 h.1)
  · refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hsmall
    filter_upwards [hd] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) (by positivity)
  · refine h₃.congr' ?_
    filter_upwards [hn] with i hni
    exact div_div_div_cancel_right₀ hni.ne' _ _

private theorem universe_scale (H : Regime l u n ε)
    {H₀ K₀ : ℝ} (hH : 0 < H₀) (hK : 0 < K₀) :
    ∃ v K : ι → ℕ,
      Tendsto (fun i => ε i * v i / n i) l (𝓝 H₀) ∧
      Tendsto (fun i => (K i : ℝ) / n i) l (𝓝 K₀) ∧
      Tendsto (fun i => (n i : ℝ) / v i) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 < v i ∧ v i ≤ u i ∧ 0 < K i := by
  let v := fun i => ⌈H₀ / (ε i / n i)⌉₊
  let K := fun i => ⌈K₀ / (1 / (n i : ℝ))⌉₊
  have hn : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp H.capacity
  have hn' : ∀ᶠ i in l, 0 < (n i : ℝ) := hn.eventually (eventually_gt_atTop 0)
  have hp := (H.positive.and hn').mono fun _ h => div_pos h.1 h.2
  have hp' := hn'.mono fun _ h => one_div_pos.mpr h
  have hv : Tendsto (fun i => ε i * v i / n i) l (𝓝 H₀) := by
    have h := ceil_scale (H.vanishes.div_atTop hn) hp
      tendsto_const_nhds (Eventually.of_forall fun _ => hH.le)
    refine h.congr fun i => ?_
    rw [← mul_div_assoc, mul_comm]
  have hK' : Tendsto (fun i => (K i : ℝ) / n i) l (𝓝 K₀) := by
    have h := ceil_scale (tendsto_const_nhds.div_atTop hn) hp'
      tendsto_const_nhds (Eventually.of_forall fun _ => hK.le)
    simpa only [← mul_div_assoc, mul_one] using h
  have hvp : ∀ᶠ i in l, 0 < v i := hp.mono fun _ hi => Nat.ceil_pos.mpr (div_pos hH hi)
  have hKp : ∀ᶠ i in l, 0 < K i := hp'.mono fun _ hi => Nat.ceil_pos.mpr (div_pos hK hi)
  refine ⟨v,K,hv,hK',?_,?_⟩
  · have h := H.vanishes.div hv hH.ne'
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [H.positive] with i hi
    rw [Pi.div_apply, div_div_eq_mul_div, mul_div_mul_left _ _ hi.ne']
  · have h := hv.mul H.sparse
    rw [mul_zero] at h
    filter_upwards [hn',H.positive,H.inhabited,hvp,hKp,h.eventually_lt_const one_pos]
      with i hni hei hui hvi hKi hi
    have hu : (0 : ℝ) < u i := Nat.cast_pos.mpr hui
    rw [div_mul_div_cancel₀ hni.ne', mul_div_mul_left _ _ hei.ne', div_lt_one hu] at hi
    exact ⟨hvi, Nat.cast_le.mp hi.le,hKi⟩

private theorem initial_scale {v : ι → ℕ} (k : ℕ)
    (hn : ∀ᶠ i in l, 0 < (n i : ℝ))
    (hv : Tendsto (fun i => (n i : ℝ) / v i) l (𝓝 0))
    (hd : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0)) :
    Tendsto (fun i => (2 * ((n i : ℝ) + k * (d i : ℝ)) ^ 2 / v i) / n i) l (𝓝 0) ∧
    Tendsto (fun i => 2 * ((n i : ℝ) + k * (d i : ℝ)) / v i) l (𝓝 0) := by
  have h := (hd.const_mul (k : ℝ)).const_add 1
  constructor
  · have h' := ((h.pow 2).const_mul 2).mul hv
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hn] with i hni
    rw [← mul_div_assoc (k : ℝ), ← div_self hni.ne',
      ← add_div, div_pow, ← mul_div_assoc 2, sq (n i : ℝ), ← div_div,
      div_mul_div_cancel₀ hni.ne', div_right_comm]
  · have h' := (h.const_mul 2).mul hv
    rw [mul_zero] at h'
    refine h'.congr' ?_
    filter_upwards [hn] with i hni
    rw [← mul_div_assoc (k : ℝ), ← div_self hni.ne',
      ← add_div, ← mul_div_assoc 2, div_mul_div_cancel₀ hni.ne']

/-- Simultaneous choice of the subuniverse, the acceptance threshold and
the number of branches. The same parameters allow recording B blocks for
every fixed B. -/
theorem Regime.samplingScale (H : Regime l u n ε) (k : ℕ)
    (hd : ∀ᶠ i in l, 0 < d i) (hz : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) (P₀ : ℝ) :
    ∃ (v K b : ι → ℕ) (P H₀ K₀ : ℝ),
      0 < H₀ ∧ 0 < K₀ ∧ 0 ≤ P ∧ P₀ < P ∧
      Tendsto (fun i => ε i * v i / n i) l (𝓝 H₀) ∧
      Tendsto (fun i => (K i : ℝ) / n i) l (𝓝 K₀) ∧
      Tendsto (fun i => (b i * d i / n i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => 1 / (b i * d i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => (d i : ℝ) / (b i * d i : ℝ)) l (𝓝 0) ∧
      Tendsto (fun i => (2 * ((n i : ℝ) + k * (d i : ℝ)) ^ 2 / v i) /
        (b i * d i : ℝ)) l (𝓝 0) ∧
      (∀ B : ℕ,
        Tendsto (fun i => log ((K i).choose (B * d i)) / (b i * d i : ℝ)) l (𝓝 0) ∧
        Tendsto (fun i => log ((n i).choose (B * d i)) / (b i * d i : ℝ)) l (𝓝 0)) ∧
      ∀ᶠ i in l, 0 < v i ∧ v i ≤ u i ∧ 0 < K i ∧ 0 < b i ∧
        log (K i) - log (ε i * v i) ≤ P ∧ 2 * (n i + k * d i) ≤ v i ∧
        k * (b i * d i) ≤ n i ∧
        n i / (ε i * v i) + ((k : ℝ) + 1) * (P + 1) * (n i + ε i * v i) / K i ≤ δ := by
  obtain ⟨P,H₀,K₀,hH,hK,hP,hP',hlog,hscore⟩ := select_levels k P₀ hδ
  obtain ⟨v,K,hv,hK',hnv,hsize⟩ := universe_scale H hH hK
  have hn : ∀ᶠ i in l, 0 < (n i : ℝ) :=
    (H.capacity.eventually (eventually_gt_atTop 0)).mono fun _ hi => Nat.cast_pos.mpr hi
  obtain ⟨hr,hn'⟩ := initial_scale k hn hnv hz
  obtain ⟨b,hb,hq,h₁,h₂,h₃,hchoose⟩ :=
    reservoir_scale hn hd hz hr (Eventually.of_forall fun _ => by positivity)
  refine ⟨v,K,b,P,H₀,K₀,hH,hK,hP,hP',hv,hK',hq,h₁,h₂,h₃,?_,?_⟩
  · have hnn : Tendsto (fun i => (n i : ℝ) / n i) l (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with i hi
      exact (div_self hi.ne').symm
    exact fun B => ⟨hchoose K K₀ hK' B, hchoose n 1 hnn B⟩
  · have hlog' := ((hK'.div hv hH.ne').log (div_pos hK hH).ne').eventually_lt_const hlog
    have hq' := hq.const_mul (k : ℝ)
    rw [mul_zero] at hq'
    have hscore' := ((hv.inv₀ hH.ne').add
      (((hv.const_add 1).const_mul (((k : ℝ) + 1) * (P + 1))).div hK' hK.ne')).eventually_lt_const
        hscore
    filter_upwards [hsize,hb,H.positive,hn,hlog',hn'.eventually_lt_const one_pos,
      hq'.eventually_lt_const one_pos,hscore'] with i hi hbi hei hni hl hnvi hqi hs
    obtain ⟨hvi,hui,hKi⟩ := hi
    have hvip : (0 : ℝ) < v i := Nat.cast_pos.mpr hvi
    have hKip : (0 : ℝ) < K i := Nat.cast_pos.mpr hKi
    refine ⟨hvi,hui,hKi,hbi,?_,?_,?_,?_⟩
    · rw [Pi.div_apply, div_div_div_cancel_right₀ hni.ne',
        log_div hKip.ne' (mul_pos hei hvip).ne'] at hl
      exact hl.le
    · rw [div_lt_one hvip] at hnvi
      exact_mod_cast hnvi.le
    · rw [← mul_div_assoc, div_lt_one hni] at hqi
      exact_mod_cast hqi.le
    · rw [Pi.div_apply, inv_div, ← div_self hni.ne', ← add_div, ← mul_div_assoc,
        div_div_div_cancel_right₀ hni.ne', div_self hni.ne'] at hs
      exact hs.le

end AMQ
