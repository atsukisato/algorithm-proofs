module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AMQ.Upper
public import AMQ.CountingBound
public import AMQ.Limit

@[expose] public section

/-!
# Approximate membership with bounded deletions

The proof measures excess space in nats per key. The final theorem
`main_theorem` states the bounds in bits for every deletion budget.
-/
namespace AMQ
open Filter Topology Real

variable {ι : Type*} {l : Filter ι} {n u D : ι → ℕ} {ε : ι → ℝ}

theorem Regime.static (H : Regime l u n ε) (D : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, -δ ≤ excess (u i) (n i) (D i) (ε i) := by
  filter_upwards [H.capacity.eventually (eventually_gt_atTop 0), H.inhabited, H.positive,
    H.sparse.eventually_lt_const hδ] with i hn hu hp h
  have hn' : (0:ℝ) < n i := by exact_mod_cast hn
  unfold excess redundancy
  rw [le_sub_iff_add_le, le_div_iff₀ hn']
  linarith only [static_lower (D := D i) hn hu hp, mul_lt_mul_of_pos_left h hn']

theorem Regime.upper (H : Regime l u n ε) (D : ι → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, excess (u i) (n i) (D i) (ε i) ≤ min (budget (n i) (D i) (ε i)) 1 + δ := by
  filter_upwards [H.capacity.eventually (eventually_gt_atTop 0),
    upper_eventually u D H.capacity H.vanishes H.positive hδ] with i hn hi
  have hn' : (0:ℝ) < n i := by exact_mod_cast hn
  unfold excess redundancy budget
  rw [sub_le_iff_le_add, div_le_iff₀ hn', add_mul, add_mul, min_mul_of_nonneg _ _ hn'.le,
    div_mul_cancel₀ _ hn'.ne', one_mul]
  linarith only [hi]

/-- The subcritical regime, including insertion only. -/
theorem small_budget (H : Regime l u n ε)
    (hD : Tendsto (fun i => budget (n i) (D i) (ε i)) l (𝓝 0)) :
    Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hh := half_pos hδ
  filter_upwards [H.static D hh, H.upper D hh, hD.eventually_lt_const hh] with i hlo hhi hd
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [min_le_left (budget (n i) (D i) (ε i)) 1]

/-- Both bounds in Theorem 1 in natural logarithms.
Here b = c ln 2, and the excess in nats is ln 2 times the excess in bits. -/
theorem bounds (H : Regime l u n ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, 1 - exp (-budget (n i) (D i) (ε i)) - δ ≤
      excess (u i) (n i) (D i) (ε i) ∧
      excess (u i) (n i) (D i) (ε i) ≤ min (budget (n i) (D i) (ε i)) 1 + δ := by
  have hb : ∀ᶠ i in l, 0 ≤ budget (n i) (D i) (ε i) := by
    filter_upwards [H.positive, H.vanishes.eventually_lt_const one_pos] with i hp he
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg
      ((one_le_div hp).mpr he.le))) (Nat.cast_nonneg _)
  have hl := lower_eventually (D := D) H hb
    (fun _ h => H.static D h) hδ
  filter_upwards [hl,H.upper D hδ] with i hi hu
  exact ⟨sub_le_iff_le_add.mpr hi,hu⟩

/-- The threshold assertion in the abstract also covers oscillating budgets. -/
theorem threshold (H : Regime l u n ε) :
    Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 0) ↔
      Tendsto (fun i => budget (n i) (D i) (ε i)) l (𝓝 0) := by
  refine ⟨?_, small_budget H⟩
  intro h
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have he : 0 < (1 - exp (-δ)) / 2 :=
    half_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  filter_upwards [H.positive, H.vanishes.eventually_lt_const one_pos,
    bounds (D := D) H he, h.eventually_lt_const he] with i hp hi hlow hr
  have hb : 0 ≤ budget (n i) (D i) (ε i) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg
      ((one_le_div hp).mpr hi.le))) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb]
  by_contra! hge
  linarith [exp_le_exp.mpr (neg_le_neg hge),hlow.1]

/-- At the critical scale the excess lies between two positive constants. -/
theorem critical (H : Regime l u n ε)
    {a : ℝ} (ha : 0 < a)
    (hD : ∀ᶠ i in l, a ≤ budget (n i) (D i) (ε i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      excess (u i) (n i) (D i) (ε i) ∈ Set.Icc C 2 := by
  have h : 0 < (1 - exp (-a)) / 2 :=
    half_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  refine ⟨_,h,?_⟩
  filter_upwards [hD,bounds (D := D) H h] with i hi hi'
  constructor
  · linarith [exp_le_exp.mpr (neg_le_neg hi),hi'.1]
  · linarith [exp_pos (-a),min_le_right (budget (n i) (D i) (ε i)) 1,hi'.2]

theorem large (H : Regime l u n ε)
    (hD : Tendsto (fun i => budget (n i) (D i) (ε i)) l atTop) :
    Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hh := half_pos hδ
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hD)
  filter_upwards [bounds (D := D) H hh, he.eventually_lt_const hh] with i hi hd
  rw [Real.dist_eq, abs_lt]
  change exp (-budget (n i) (D i) (ε i)) < δ / 2 at hd
  constructor <;> linarith [hi.1,hi.2,min_le_right (budget (n i) (D i) (ε i)) 1]

/-- Theorem 1 in base two, with tolerance `δ` in bits per key. -/
theorem main_theorem (H : Regime l u n ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l,
      let L := log (1 / ε i) / log 2
      let c := D i * L / n i
      let a := 1 / log 2
      let R := ((optimalBits (u i) (n i) (D i) (ε i) : ℝ) - n i * L) / n i
      a * (1 - (2 : ℝ) ^ (-c)) - δ ≤ R ∧ R ≤ min c a + δ := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  filter_upwards [bounds (D := D) H (mul_pos hδ ht),
    H.capacity.eventually (eventually_gt_atTop 0)] with i hi hn
  let L := log (1 / ε i) / log 2
  let c := D i * L / n i
  let R := ((optimalBits (u i) (n i) (D i) (ε i) : ℝ) - n i * L) / n i
  have hn' : (0:ℝ) < n i := by exact_mod_cast hn
  have hc : c * log 2 = budget (n i) (D i) (ε i) := by
    unfold c L budget
    rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ ht.ne']
  have hr : R * log 2 = excess (u i) (n i) (D i) (ε i) := by
    unfold R L excess redundancy
    rw [div_mul_eq_mul_div, sub_mul, mul_assoc, div_mul_cancel₀ _ ht.ne', sub_div,
      mul_div_cancel_left₀ _ hn'.ne']
  have he : (2 : ℝ)^(-c) = exp (-budget (n i) (D i) (ε i)) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, mul_comm, hc]
  change 1 / log 2 * (1 - (2 : ℝ) ^ (-c)) - δ ≤ R ∧ R ≤ min c (1 / log 2) + δ
  constructor
  · rw [← mul_le_mul_iff_left₀ ht, hr, sub_mul, he, mul_right_comm (1 / log 2),
      div_mul_cancel₀ _ ht.ne', one_mul]
    exact hi.1
  · rw [← mul_le_mul_iff_left₀ ht, hr, add_mul, min_mul_of_nonneg _ _ ht.le, hc,
      div_mul_cancel₀ _ ht.ne']
    exact hi.2

/-- The threshold, the positive linear term and the limiting large-budget
coefficient in bits per key. -/
theorem main_cases (H : Regime l u n ε) :
    let L := fun i => log (1 / ε i) / log 2
    let c := fun i => D i * L i / n i
    let R := fun i => ((optimalBits (u i) (n i) (D i) (ε i) : ℝ) - n i * L i) / n i
    (Tendsto R l (𝓝 0) ↔ Tendsto c l (𝓝 0)) ∧
    (∀ a : ℝ, 0 < a → (∀ᶠ i in l, a ≤ c i) →
      ∃ A B : ℝ, 0 < A ∧ ∀ᶠ i in l, R i ∈ Set.Icc A B) ∧
    (Tendsto c l atTop → Tendsto R l (𝓝 (1 / log 2))) := by
  intro L c R
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hc : ∀ᶠ i in l, c i * log 2 = budget (n i) (D i) (ε i) := by
    refine Eventually.of_forall fun i => ?_
    unfold c L budget
    rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ ht.ne']
  have hr : ∀ᶠ i in l, R i * log 2 = excess (u i) (n i) (D i) (ε i) := by
    filter_upwards [H.capacity.eventually (eventually_gt_atTop 0)] with i hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    unfold R L excess redundancy
    rw [div_mul_eq_mul_div, sub_mul, mul_assoc, div_mul_cancel₀ _ ht.ne', sub_div,
      mul_div_cancel_left₀ _ hn'.ne']
  have conv {x y : ι → ℝ} (h : ∀ᶠ i in l, x i * log 2 = y i) :
      Tendsto x l (𝓝 0) ↔ Tendsto y l (𝓝 0) := by
    constructor
    · intro hx
      simpa using (hx.mul_const (log 2)).congr' h
    · intro hy
      have hh := hy.div_const (log 2)
      rw [zero_div] at hh
      exact hh.congr' (h.mono fun _ hi => (div_eq_iff ht.ne').mpr hi.symm)
  refine ⟨(conv hr).trans ((threshold H).trans (conv hc).symm), ?_, ?_⟩
  · intro a ha hD
    obtain ⟨C,hC,hb⟩ := critical (D := D) H (mul_pos ha ht) (by
      filter_upwards [hD,hc] with i hi he
      rw [← he]
      exact mul_le_mul_of_nonneg_right hi ht.le)
    refine ⟨C / log 2, 2 / log 2, div_pos hC ht, ?_⟩
    filter_upwards [hb,hr] with i hi he
    rw [Set.mem_Icc, div_le_iff₀ ht, le_div_iff₀ ht, he]
    exact hi
  · intro hD
    have h := large H ((hD.atTop_mul_const ht).congr' hc)
    exact (h.div_const (log 2)).congr' (hr.mono fun _ hi => (div_eq_iff ht.ne').mpr hi.symm)

end AMQ
