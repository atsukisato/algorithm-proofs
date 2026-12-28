module

public import PopStack.LineLaw
public import PopStack.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distribution under a hypothetical interval of bounded deficits

The hypotheses quantify over one fixed threshold and site at a time.
The endpoint estimates are one-sided limits of numerical inequalities,
so the proof never takes an uncountable intersection of full-measure sets.
-/
@[expose] public section
namespace PopStack.LineLaw
open Filter Topology MeasureTheory
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Additional assumptions on the one-site laws in the proof by contradiction.
The two drift conditions are used only for thresholds outside the interval. -/
structure Plateau (L : LineLaw μ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  small : a < 1/2
  measurable : ∀ t i, Measurable (fun ω => (L.line 0 ω).x t i)
  uniform : ∀ t i (b c : ℝ), 0 ≤ b → b ≤ c → c ≤ 1 →
    μ.real {ω | (L.line 0 ω).x t i ∈ Set.Ioc b c} = c-b
  inside : ∀ q, a < q → q < 1-a → ∀ᵐ ω ∂μ, (L.line q ω).Bounded 0
  left : ∀ q, 0 < q → q < a → ∀ i : ℤ, ∀ᵐ ω ∂μ,
    ¬ (L.line q ω).Bounded 0 ∧ ∃ K, (L.line q ω).GoodCut K i
  right : ∀ q, 1-a < q → q < 1 → ∀ i : ℤ, ∀ᵐ ω ∂μ,
    ¬ (L.line q ω).Bounded 0 ∧
      ∃ h K, ((L.line q ω).reflect h).GoodCut K (-i)

variable (L : LineLaw μ) {a b c : ℝ}

/-- A spatial site eventually holds a fixed label belonging to S. -/
def settledIn (i : ℤ) (S : Set ℝ) : Set Ω :=
  {ω | ∃ y, (L.line 0 ω).Settles i y ∧ y ∈ S}

def rowIn (t : ℕ) (i : ℤ) (S : Set ℝ) : Set Ω :=
  {ω | (L.line 0 ω).x t i ∈ S}

omit [IsProbabilityMeasure μ] in
private theorem rowIn_meas (H : L.Plateau a) (t : ℕ) (i : ℤ) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet (L.rowIn t i S) :=
  hS.preimage (H.measurable t i)

omit [IsProbabilityMeasure μ] in
theorem settledIn_meas (H : L.Plateau a) (i : ℤ) {S : Set ℝ}
    (hS : MeasurableSet S) : MeasurableSet (L.settledIn i S) := by
  have eq : L.settledIn i S =
      ⋃ t : ℕ, L.rowIn t i S ∩
        ⋂ s : ℕ, {ω | (L.line 0 ω).x (t+s) i = (L.line 0 ω).x t i} := by
    ext ω
    simp only [settledIn, rowIn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, ThresholdLine.Settles, eventually_atTop]
    constructor
    · rintro ⟨y, ⟨t,h⟩, hS'⟩
      exact ⟨t, by rwa [h t le_rfl], fun s => (h _ (by omega)).trans (h t le_rfl).symm⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨_, ⟨t, fun s hs => by rw [← Nat.add_sub_of_le hs]; exact h _⟩, ht⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro t
  exact (L.rowIn_meas H t i hS).inter (MeasurableSet.iInter (fun s =>
    measurableSet_eq_fun (H.measurable (t+s) i) (H.measurable t i)))

private theorem event_limit (A : ℕ → Set Ω) (B : Set Ω)
    (ha : ∀ t, MeasurableSet (A t)) (hb : MeasurableSet B)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ω ∈ A t ↔ ω ∈ B) :
    Tendsto (fun t => μ.real (A t)) atTop (𝓝 (μ.real B)) := by
  let f (t : ℕ) := (A t).indicator (1 : Ω → ℝ)
  let g := B.indicator (1 : Ω → ℝ)
  have h₁ (t : ℕ) : AEStronglyMeasurable (f t) μ :=
    (measurable_const.indicator (ha t)).aestronglyMeasurable
  have h₂ (t : ℕ) : ∀ᵐ ω ∂μ, ‖f t ω‖ ≤ (1:ℝ) := by
    apply Eventually.of_forall
    intro ω
    by_cases he : ω ∈ A t <;> simp [f, he]
  have h₃ : ∀ᵐ ω ∂μ, Tendsto (fun t => f t ω) atTop (𝓝 (g ω)) := by
    filter_upwards [h] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with t ht
    by_cases he : ω ∈ B <;> simp [f, g, ht, he]
  have lim := tendsto_integral_of_dominated_convergence (μ := μ) (F := f)
    (f := g) (fun _ => (1:ℝ)) h₁ (integrable_const _) h₂ h₃
  have hf (t : ℕ) : ∫ ω, f t ω ∂μ = μ.real (A t) := integral_indicator_one (ha t)
  have hg : ∫ ω, g ω ∂μ = μ.real B := integral_indicator_one hb
  simpa only [hf, hg] using lim

private theorem band_upper (H : L.Plateau a) (i : ℤ) (hb : 0 ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) :
    μ.real (L.settledIn i (Set.Ioc b c)) ≤ c-b := by
  let B := L.settledIn i (Set.Ioc b c)
  let A := fun t => L.rowIn t i (Set.Ioc b c) ∩ B
  have mb : MeasurableSet B := L.settledIn_meas H i measurableSet_Ioc
  have ma (t : ℕ) : MeasurableSet (A t) := (L.rowIn_meas H t i measurableSet_Ioc).inter mb
  have ev : ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ω ∈ A t ↔ ω ∈ B := by
    apply Eventually.of_forall
    intro ω
    by_cases h : ω ∈ B
    · obtain ⟨y, hy, hy'⟩ := h
      filter_upwards [show ∀ᶠ t : ℕ in atTop, (L.line 0 ω).x t i = y from hy] with t ht
      exact ⟨fun e => e.2, fun e => ⟨show (L.line 0 ω).x t i ∈ _ from ht.symm ▸ hy',e⟩⟩
    · exact Eventually.of_forall (fun _ => ⟨fun e => e.2,fun e => (h e).elim⟩)
  apply le_of_tendsto (event_limit A B ma mb ev)
  exact Eventually.of_forall fun t =>
    (measureReal_mono Set.inter_subset_left).trans (H.uniform t i b c hb hbc hc).le

private theorem band_open (H : L.Plateau a) (i : ℤ) (hb : a < b)
    (hbc : b ≤ c) (hc : c < 1-a) :
    μ.real (L.settledIn i (Set.Ioc b c)) = c-b := by
  let A := fun t => L.rowIn t i (Set.Ioc b c)
  let B := L.settledIn i (Set.Ioc b c)
  have mb : MeasurableSet B := L.settledIn_meas H i measurableSet_Ioc
  have ma (t : ℕ) : MeasurableSet (A t) := L.rowIn_meas H t i measurableSet_Ioc
  have ev : ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ω ∈ A t ↔ ω ∈ B := by
    filter_upwards [H.inside b hb (hbc.trans_lt hc), H.inside c (hb.trans_le hbc) hc]
      with ω hw hv
    have he := (L.line b ω).band_site (L.line c ω)
      ((L.same c ω).trans (L.same b ω).symm) hw hv i
    simpa only [A, B, rowIn, settledIn, Set.mem_ofPred_eq, Set.mem_Ioc,
      ThresholdLine.Settles, L.same, L.threshold] using he
  have eq (t : ℕ) : μ.real (A t) = c-b :=
    H.uniform t i b c (H.nonneg.trans hb.le) hbc (by linarith [H.nonneg])
  have lim := event_limit A B ma mb ev
  simp_rw [eq] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

/-- The stationary law on every subinterval, allowing either endpoint
to equal an endpoint of the open plateau. -/
theorem band_mass (H : L.Plateau a) (i : ℤ) (hb : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1-a) :
    μ.real (L.settledIn i (Set.Ioc b c)) = c-b := by
  refine le_antisymm (L.band_upper H i (H.nonneg.trans hb) hbc (by linarith [H.nonneg])) ?_
  by_contra bad
  let x := μ.real (L.settledIn i (Set.Ioc b c))
  have hx : 0 ≤ x := measureReal_nonneg
  have hl : x < c-b := lt_of_not_ge bad
  let ε := (c-b-x)/4
  have he : 0 < ε := by dsimp [ε]; linarith
  have hsub : L.settledIn i (Set.Ioc (b+ε) (c-ε)) ⊆ L.settledIn i (Set.Ioc b c) := by
    rintro ω ⟨y,hy,lo,hi⟩
    exact ⟨y,hy,by linarith,by linarith⟩
  have hle : μ.real (L.settledIn i (Set.Ioc (b+ε) (c-ε))) ≤ x := measureReal_mono hsub
  rw [L.band_open H i (by linarith) (by unfold ε; linarith) (by linarith)] at hle
  unfold ε at hle
  linarith


/-- Two adjacent sites cannot both carry permanent labels. -/
theorem quarter (H : L.Plateau a) : 1/4 ≤ a := by
  let A := L.settledIn 0 (Set.Ioc a (1-a))
  let B := L.settledIn 1 (Set.Ioc a (1-a))
  have d : AEDisjoint μ A B := by
    have aux : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ B := by
      filter_upwards [H.inside (1/2) H.small (by linarith [H.small])] with ω hω
      rintro ⟨y,hy,_⟩ ⟨z,hz,_⟩
      have e₀ : (L.line (1/2) ω).Stationary 0 :=
        ((L.line 0 ω).stationary_common _ (L.same _ ω) 0).mpr ⟨y,hy⟩
      have e₁ : (L.line (1/2) ω).Stationary 1 :=
        ((L.line 0 ω).stationary_common _ (L.same _ ω) 1).mpr ⟨z,hz⟩
      exact (L.line (1/2) ω).excludes_adjacent hω 0 e₀ e₁
    unfold AEDisjoint
    rw [ae_iff] at aux
    simpa only [not_imp, not_not, Set.ofPred_and, Set.ofPred_mem_eq] using aux
  have mb : MeasurableSet B := L.settledIn_meas H 1 measurableSet_Ioc
  have h := measureReal_mono (μ := μ) (Set.subset_univ (A ∪ B))
  rw [measureReal_union₀ mb.nullMeasurableSet d, probReal_univ] at h
  have ma : μ.real A = 1-a-a := L.band_mass H 0 le_rfl (by linarith [H.small]) le_rfl
  have mb' : μ.real B = 1-a-a := L.band_mass H 1 le_rfl (by linarith [H.small]) le_rfl
  linarith

private theorem to_sub {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    μ.real A ≤ μ.real B := by
  have eq : A =ᵐ[μ] (A ∩ B) := by
    filter_upwards [h] with ω hω
    exact ⟨fun m => ⟨m,hω m⟩, fun m => m.1⟩
  rw [measureReal_congr eq]
  exact measureReal_mono Set.inter_subset_right

theorem low_mass (H : L.Plateau a) (i : ℤ) (hb : a ≤ b) (hb' : b ≤ 1-a) :
    μ.real (L.settledIn i (Set.Iic b)) = b-a := by
  have aq := L.quarter H
  apply le_antisymm
  · have upper (s : ℝ) (hs : 0 < s) (hs' : s < a) :
        μ.real (L.settledIn i (Set.Iic b)) ≤ b-s := by
      refine le_trans ?_ (L.band_upper H i hs.le (hs'.le.trans hb) (by linarith))
      apply to_sub
      filter_upwards [H.left s hs hs' i] with ω hw
      rintro ⟨y, hy, hy'⟩
      have h : (L.line s ω).Settles i y := by
        simpa only [ThresholdLine.Settles, L.same] using hy
      have h' := (L.line s ω).excludes_low h hw.1 hw.2
      rw [L.threshold] at h'
      exact ⟨y,hy,h',hy'⟩
    by_contra bad
    let ε := min (a/2) ((μ.real (L.settledIn i (Set.Iic b))-(b-a))/2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have h₁ : ε ≤ a/2 := min_le_left _ _
    have h₂ : ε ≤ (μ.real (L.settledIn i (Set.Iic b))-(b-a))/2 := min_le_right _ _
    linarith only [h₂,bad,upper (a-ε) (by linarith) (by linarith)]
  · rw [← L.band_mass H i le_rfl hb hb']
    exact measureReal_mono (fun _ ⟨y,hy,_,hi⟩ => ⟨y,hy,hi⟩)

theorem high_mass (H : L.Plateau a) (i : ℤ) (hb : a ≤ b) (hb' : b ≤ 1-a) :
    μ.real (L.settledIn i (Set.Ioi b)) = (1-a)-b := by
  have aq := L.quarter H
  apply le_antisymm
  · have upper (s : ℝ) (hs : 1-a < s) (hs' : s < 1) :
        μ.real (L.settledIn i (Set.Ioi b)) ≤ s-b := by
      refine le_trans ?_ (L.band_upper H i (H.nonneg.trans hb) (hb'.trans hs.le) hs'.le)
      apply to_sub
      filter_upwards [H.right s hs hs' i] with ω hw
      rintro ⟨y, hy, hy'⟩
      have h : (L.line s ω).Settles i y := by
        simpa only [ThresholdLine.Settles, L.same] using hy
      obtain ⟨hn, avoid, hg⟩ := hw
      have h' := (L.line s ω).excludes_high h hn avoid hg
      rw [L.threshold] at h'
      exact ⟨y,hy,hy',h'.le⟩
    by_contra bad
    let ε := min (a/2) ((μ.real (L.settledIn i (Set.Ioi b))-(1-a-b))/2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have h₁ : ε ≤ a/2 := min_le_left _ _
    have h₂ : ε ≤ (μ.real (L.settledIn i (Set.Ioi b))-(1-a-b))/2 := min_le_right _ _
    linarith only [h₂,bad,upper (1-a+ε) (by linarith) (by linarith)]
  · rw [← L.band_mass H i hb hb' le_rfl]
    exact measureReal_mono (fun _ ⟨y,hy,lo,_⟩ => ⟨y,hy,lo⟩)

/-- Number of sites in W at which event A occurs, cast to the reals. -/
noncomputable def tally (W : Finset ℤ) (A : ℤ → Set Ω) (ω : Ω) : ℝ :=
  ∑ i ∈ W, (A i).indicator (1 : Ω → ℝ) ω

omit [MeasurableSpace Ω] in
theorem tally_card (W : Finset ℤ) (A : ℤ → Set Ω) (ω : Ω) :
    tally W A ω = ((W.filter fun i => ω ∈ A i).card : ℝ) := by
  simp only [tally, Set.indicator, Pi.one_apply, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem tally_int (W : Finset ℤ) (A : ℤ → Set Ω) (hm : ∀ i, MeasurableSet (A i)) :
    Integrable (tally W A) μ :=
  integrable_finsetSum W (fun i _ => (integrable_const (1:ℝ)).indicator (hm i))

theorem tally_mean (W : Finset ℤ) (A : ℤ → Set Ω) (hm : ∀ i, MeasurableSet (A i))
    (hmass : ∀ i, μ.real (A i) = b) :
    ∫ ω, tally W A ω ∂μ = W.card * b := by
  unfold tally
  rw [integral_finsetSum W (f := fun i => (A i).indicator (1 : Ω → ℝ)) (fun i _ => (integrable_const (1:ℝ)).indicator (hm i))]
  have hh (i : ℤ) : ∫ ω, (A i).indicator (1 : Ω → ℝ) ω ∂μ = b :=
    (integral_indicator_one (hm i)).trans (hmass i)
  simp_rw [hh]
  rw [Finset.sum_const, nsmul_eq_mul]

noncomputable def settledCount (W : Finset ℤ) (S : Set ℝ) : Ω → ℝ :=
  tally W (fun i => L.settledIn i S)

noncomputable def initialCount (W : Finset ℤ) (S : Set ℝ) : Ω → ℝ :=
  tally W (fun i => L.rowIn 0 i S)

noncomputable def strip (W : Finset ℤ) (b c : ℝ) (ω : Ω) : ℝ :=
  L.initialCount W (Set.Ioc b c) ω + L.settledCount W (Set.Ioc b c) ω

theorem initial_integrable (H : L.Plateau a) (W : Finset ℤ)
    {S : Set ℝ} (hs : MeasurableSet S) : Integrable (L.initialCount W S) μ :=
  tally_int _ _ (fun i => L.rowIn_meas H 0 i hs)

theorem settled_integrable (H : L.Plateau a) (W : Finset ℤ)
    {S : Set ℝ} (hs : MeasurableSet S) : Integrable (L.settledCount W S) μ :=
  tally_int _ _ (fun i => L.settledIn_meas H i hs)

/-- In particular this gives the anchor counts their exact means. -/
theorem settled_mean (H : L.Plateau a) (W : Finset ℤ) (hb : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1-a) :
    ∫ ω, L.settledCount W (Set.Ioc b c) ω ∂μ = W.card * (c-b) :=
  tally_mean _ _ (fun i => L.settledIn_meas H i measurableSet_Ioc)
    (fun i => L.band_mass H i hb hbc hc)

theorem initial_mean (H : L.Plateau a) (W : Finset ℤ) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) :
    ∫ ω, L.initialCount W (Set.Ioc b c) ω ∂μ = W.card * (c-b) :=
  tally_mean _ _ (fun i => L.rowIn_meas H 0 i measurableSet_Ioc)
    (fun i => H.uniform 0 i b c hb hbc hc)

theorem strip_mean (H : L.Plateau a) (W : Finset ℤ) (hb : a ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1-a) :
    ∫ ω, L.strip W b c ω ∂μ = 2 * W.card * (c-b) := by
  unfold strip
  rw [integral_add (L.initial_integrable H W measurableSet_Ioc)
      (L.settled_integrable H W measurableSet_Ioc),
      L.initial_mean H W (H.nonneg.trans hb) hbc (by linarith [H.nonneg]),
      L.settled_mean H W hb hbc hc]
  ring

/-- The asymptotic even-time descent phase, set to zero if alternation
fails. This makes sense measurably off the full-probability event as well. -/
def lateDown (i : ℤ) : Set Ω :=
  {ω | ∀ᶠ s : ℕ in atTop, (L.line 0 ω).down (2*s) i}

noncomputable def lateBit (i : ℤ) : Ω → ℝ :=
  (L.lateDown i).indicator (1 : Ω → ℝ)

omit [IsProbabilityMeasure μ] in
theorem lateDown_meas (H : L.Plateau a) (i : ℤ) : MeasurableSet (L.lateDown i) := by
  have eq : L.lateDown i =
      ⋃ r : ℕ, ⋂ s : ℕ, {ω | (L.line 0 ω).down (2*(r+s)) i} := by
    ext ω
    simp only [lateDown, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, eventually_atTop]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, fun s => hr _ (by omega)⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, fun s hs => by rw [← Nat.add_sub_of_le hs]; exact hr _⟩
  rw [eq]
  exact MeasurableSet.iUnion (fun _ => MeasurableSet.iInter (fun _ =>
    measurableSet_lt (H.measurable _ _) (H.measurable _ _)))

theorem lateBit_integrable (H : L.Plateau a) (i : ℤ) : Integrable (L.lateBit i) μ :=
  (integrable_const _).indicator (L.lateDown_meas H i)

omit [IsProbabilityMeasure μ] in
theorem lateBit_range (i : ℤ) (ω : Ω) : L.lateBit i ω ∈ Set.Icc (0:ℝ) 1 := by
  by_cases he : ω ∈ L.lateDown i <;> simp [lateBit, he]

omit [IsProbabilityMeasure μ] in
private theorem phase (ω : Ω) (i : ℤ) (h : (L.line b ω).Bounded 0) :
    ∀ᶠ s : ℕ in atTop, ((L.line b ω).bit (2*s) i : ℝ) = L.lateBit i ω := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp
    ((L.line b ω).alternating ((L.line b ω).bounded_at h i))
  have steady (s : ℕ) (hs : r ≤ s) :
      (L.line b ω).down (2*s) i ↔ (L.line b ω).down (2*r) i := by
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rw [show 2*(s+1) = 2*s+1+1 by omega, (hr _ (by omega)).1, (hr _ (by omega)).1,
        not_not]
      exact ih
  have he : ω ∈ L.lateDown i ↔ (L.line b ω).down (2*r) i := by
    have hh (s : ℕ) (hs : r ≤ s) : (L.line 0 ω).down (2*s) i ↔ (L.line b ω).down (2*r) i := by
      rw [← steady s hs]
      simp only [ThresholdLine.down, L.same]
    constructor
    · intro e
      obtain ⟨s, hs⟩ := eventually_atTop.mp e
      exact (hh (s+r) (by omega)).mp (hs _ (by omega))
    · exact fun e => eventually_atTop.mpr ⟨r, fun s hs => (hh s hs).mpr e⟩
  filter_upwards [eventually_ge_atTop r] with s hs
  simp only [ThresholdLine.bit, steady s hs, lateBit, Set.indicator, Pi.one_apply, he,
    Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Signed low-minus-high imbalance in the limiting even rows. -/
noncomputable def finalImbalance (l r : ℤ) (b c : ℝ) (ω : Ω) : ℝ :=
  (L.lateBit l ω - L.lateBit r ω) +
    L.settledCount (Finset.Ioc l r) (Set.Iic b) ω -
    L.settledCount (Finset.Ioc l r) (Set.Ioi c) ω

theorem final_integrable (H : L.Plateau a) (l r : ℤ) (b c : ℝ) :
    Integrable (L.finalImbalance l r b c) μ :=
  (((L.lateBit_integrable H l).sub (L.lateBit_integrable H r)).add
    (L.settled_integrable H _ measurableSet_Iic)).sub
      (L.settled_integrable H _ measurableSet_Ioi)

omit [IsProbabilityMeasure μ] in
private theorem low_count (l r : ℤ) (q : ℝ) (ω : Ω) :
    ((L.line q ω).stationaryLow l r : ℝ) =
      L.settledCount (Finset.Ioc l r) (Set.Iic q) ω := by
  rw [settledCount, tally_card]
  unfold ThresholdLine.stationaryLow
  apply congrArg (fun s : Finset ℤ => (s.card : ℝ))
  apply Finset.filter_congr
  intro i _
  simp only [ThresholdLine.LowStationary, settledIn,
    Set.mem_ofPred_eq, Set.mem_Iic, ThresholdLine.Settles, L.same, L.threshold]

omit [IsProbabilityMeasure μ] in
private theorem high_count (l r : ℤ) (q : ℝ) (ω : Ω) :
    ((L.line q ω).stationaryHigh l r : ℝ) =
      L.settledCount (Finset.Ioc l r) (Set.Ioi q) ω := by
  rw [settledCount, tally_card]
  unfold ThresholdLine.stationaryHigh
  apply congrArg (fun s : Finset ℤ => (s.card : ℝ))
  apply Finset.filter_congr
  intro i _
  simp only [ThresholdLine.HighStationary, settledIn,
    Set.mem_ofPred_eq, Set.mem_Ioi, ThresholdLine.Settles, L.same, L.threshold]

omit [IsProbabilityMeasure μ] in
/-- The formula defining the final imbalance agrees with the actual
threshold counts in every sufficiently late even row. -/
theorem final_agrees (H : L.Plateau a) (l r : ℤ) (hlr : l ≤ r)
    (hb : a < b) (hbc : b ≤ c) (hc : c < 1-a) :
    ∀ᵐ ω ∂μ, ∀ᶠ s : ℕ in atTop,
      ((L.line b ω).lowCount (2*s) l r : ℝ) + (L.line c ω).lowCount (2*s) l r -
        ((r:ℝ)-l) = L.finalImbalance l r b c ω := by
  filter_upwards [H.inside b hb (hbc.trans_lt hc), H.inside c (hb.trans_le hbc) hc]
      with ω hw hv
  have he := (L.line b ω).signed_balance (L.line c ω)
    ((L.same c ω).trans (L.same b ω).symm) hw hv (by simpa only [L.threshold] using hbc) l r hlr
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop k, L.phase ω l hw, L.phase ω r hw] with s hs h₁ h₂
  have e := congrArg (fun z : ℤ => (z : ℝ)) (hk (2*s) (by omega))
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast, h₁, h₂, L.low_count,
    L.high_count, finalImbalance] using e

omit [IsProbabilityMeasure μ] in
/-- An exact balance used after normalization, with one term per boundary
and threshold. -/
theorem initial_agrees (H : L.Plateau a) (l r : ℤ) (hlr : l ≤ r)
    (hb : a < b) (hbc : b ≤ c) (hc : c < 1-a) :
    ∀ᵐ ω ∂μ, ∀ᶠ s : ℕ in atTop,
      ((L.line b ω).lowCount 0 l r : ℝ) + (L.line c ω).lowCount 0 l r -
        ((r:ℝ)-l) = L.finalImbalance l r b c ω +
          (((L.line b ω).evenShortfall s r : ℝ) - (L.line b ω).evenShortfall s l) +
          (((L.line c ω).evenShortfall s r : ℝ) - (L.line c ω).evenShortfall s l) := by
  filter_upwards [L.final_agrees H l r hlr hb hbc hc] with ω hω
  filter_upwards [hω] with s hs
  have e := congrArg (fun z : ℤ => (z : ℝ)) ((L.line b ω).cut_balance s hlr)
  have f := congrArg (fun z : ℤ => (z : ℝ)) ((L.line c ω).cut_balance s hlr)
  simp only [Int.cast_sub, Int.cast_natCast] at e f
  linarith only [hs, e, f]

/-- Expected absolute final imbalance for the symmetric thresholds
b = a + δ and 1−b. The signed contribution of movers is at most one. -/
theorem final_mean (H : L.Plateau a) (l r : ℤ) (hb : a ≤ b) (hb' : b ≤ 1/2) :
    ∫ ω, |L.finalImbalance l r b (1-b) ω| ∂μ ≤
      1 + 2*(Finset.Ioc l r).card*(b-a) := by
  let W := Finset.Ioc l r
  let X := L.settledCount W (Set.Iic b)
  let Y := L.settledCount W (Set.Ioi (1-b))
  have bx : Integrable X μ := L.settled_integrable H W measurableSet_Iic
  have by' : Integrable Y μ := L.settled_integrable H W measurableSet_Ioi
  have eqx : ∫ ω, X ω ∂μ = W.card * (b-a) :=
    tally_mean _ _ (fun i => L.settledIn_meas H i measurableSet_Iic)
      (fun i => L.low_mass H i hb (by linarith))
  have eqy : ∫ ω, Y ω ∂μ = W.card * (1-a-(1-b)) :=
    tally_mean _ _ (fun i => L.settledIn_meas H i measurableSet_Ioi)
      (fun i => L.high_mass H i (by linarith) (by linarith))
  have bound (ω : Ω) : |L.finalImbalance l r b (1-b) ω| ≤ 1 + X ω + Y ω := by
    have hx : 0 ≤ X ω := by unfold X settledCount; rw [tally_card]; positivity
    have hy : 0 ≤ Y ω := by unfold Y settledCount; rw [tally_card]; positivity
    obtain ⟨l₁,l₂⟩ := L.lateBit_range l ω
    obtain ⟨r₁,r₂⟩ := L.lateBit_range r ω
    change |(L.lateBit l ω - L.lateBit r ω) + X ω - Y ω| ≤ _
    rw [abs_le]
    constructor <;> linarith
  calc
    _ ≤ ∫ ω, 1 + X ω + Y ω ∂μ :=
      integral_mono (L.final_integrable H l r b (1-b)).abs
        (((integrable_const _).add bx).add by') bound
    _ = _ := by
      rw [integral_add (f := fun ω => 1 + X ω) ((integrable_const 1).add bx) by',
        integral_add (integrable_const _) bx, eqx, eqy, integral_const]
      simp only [W, probReal_univ, one_smul]
      ring

/-! ## Bounds from the two anchors -/

omit [IsProbabilityMeasure μ] in
theorem anchor {i : ℤ} {K : ℕ} {ω : Ω} (hs : ω ∈ L.settledIn i (Set.Ioc a b))
    (hbc : b ≤ c) (hg : (L.line c ω).GoodCut K i) : (L.line c ω).Anchor K i := by
  obtain ⟨y, hy, _, hb⟩ := hs
  apply (L.line c ω).anchor_of_settles (y := y) _ _ hg
  · simpa only [ThresholdLine.Settles, L.same] using hy
  · rw [L.threshold]
    exact hb.trans hbc

omit [IsProbabilityMeasure μ] in
theorem initial_difference (l r : ℤ) (hbc : b ≤ c) (ω : Ω) :
    L.initialCount (Finset.Ioc l r) (Set.Ioc b c) ω + ((L.line b ω).lowCount 0 l r : ℝ) =
      ((L.line c ω).lowCount 0 l r : ℝ) := by
  rw [initialCount, tally_card]
  simp only [ThresholdLine.lowCount, Finset.card_filter, rowIn, Set.mem_ofPred_eq, Set.mem_Ioc,
    L.same, L.threshold, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : (L.line 0 ω).x 0 i ≤ b
  · simp [he, he.trans hbc, not_lt_of_ge he]
  · simp [he, lt_of_not_ge he]

omit [IsProbabilityMeasure μ] in
theorem settled_difference (l r : ℤ) (hbc : b ≤ c) {ω : Ω}
    (hb : (L.line b ω).Bounded 0) (hc : (L.line c ω).Bounded 0) :
    ∀ᶠ s : ℕ in atTop,
      L.settledCount (Finset.Ioc l r) (Set.Ioc b c) ω +
        ((L.line b ω).lowCount (2*s) l r : ℝ) = ((L.line c ω).lowCount (2*s) l r : ℝ) := by
  have h := (L.line b ω).band_count (L.line c ω)
    ((L.same c ω).trans (L.same b ω).symm) hb hc (by simpa only [L.threshold] using hbc) l r
  have he : L.settledCount (Finset.Ioc l r) (Set.Ioc b c) ω =
      (((L.line b ω).stationaryBand (L.line c ω) l r).card : ℝ) := by
    rw [settledCount, tally_card]
    apply congrArg (fun s : Finset ℤ => (s.card : ℝ))
    apply Finset.filter_congr
    intro i _
    simp only [settledIn, Set.mem_ofPred_eq, Set.mem_Ioc,
      ThresholdLine.Settles, L.same, L.threshold]
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop n] with s hs
  rw [he, ← Nat.cast_add, hn (2*s) (by omega)]

omit [IsProbabilityMeasure μ] in
private theorem near_bound {c : ℝ} {ω : Ω} {K : ℕ} {l j : ℤ} (hk : 1 ≤ K)
    (hj : l < j) (ha : (L.line c ω).Anchor K j) (s : ℕ) :
    |((L.line c ω).evenShortfall s l : ℝ)| ≤ 2*(K:ℝ) + (j:ℝ)-l := by
  let v := L.line c ω
  have he := v.cut_balance s hj.le
  have h₁ := v.shortfall_bound hk ha s
  have h₂ (t : ℕ) : v.lowCount t l j ≤ (j-l).toNat := by
    unfold ThresholdLine.lowCount
    rw [← Int.card_Ioc]
    exact Finset.card_filter_le _ _
  have hb : |v.evenShortfall s l| ≤ 2*(K:ℤ) + j-l := by
    have := h₂ 0
    have := h₂ (2*s)
    rw [abs_le]
    constructor <;> omega
  exact_mod_cast hb

omit [IsProbabilityMeasure μ] in
private theorem far_bound {ω : Ω} {K : ℕ} {l i : ℤ} (hk : 1 ≤ K)
    (hi : l < i) (hbc : b ≤ c) (hb : (L.line b ω).Bounded 0)
    (hc : (L.line c ω).Bounded 0) (ha : (L.line b ω).Anchor K i)
    (ha' : (L.line c ω).Anchor K i) :
    ∀ᶠ s : ℕ in atTop,
      |((L.line b ω).evenShortfall s l : ℝ) - (L.line c ω).evenShortfall s l| ≤
        4*(K:ℝ) + L.strip (Finset.Ioc l i) b c ω := by
  filter_upwards [L.settled_difference l i hbc hb hc] with s hs
  have hi' := L.initial_difference l i hbc ω
  have aux (q : ℝ) (haq : (L.line q ω).Anchor K i) :
      -2 * (K:ℝ) ≤ ((L.line q ω).evenShortfall s i : ℝ) ∧
      ((L.line q ω).evenShortfall s i : ℝ) ≤ 2 * (K:ℝ) := by
    exact_mod_cast ((L.line q ω).shortfall_bound hk haq s)
  have eq (q : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) ((L.line q ω).cut_balance s hi.le)
  simp only [Int.cast_sub, Int.cast_natCast] at eq
  have h₀ : 0 ≤ L.initialCount (Finset.Ioc l i) (Set.Ioc b c) ω := by
    rw [initialCount, tally_card]; positivity
  have h₁ : 0 ≤ L.settledCount (Finset.Ioc l i) (Set.Ioc b c) ω := by
    rw [settledCount, tally_card]; positivity
  rw [abs_le, strip]
  constructor <;> linarith only [hs, hi', h₀, h₁, aux b ha, aux c ha', eq b, eq c]

omit [IsProbabilityMeasure μ] in
theorem strip_mono {W V : Finset ℤ} (h : W ⊆ V) (b c : ℝ) (ω : Ω) :
    L.strip W b c ω ≤ L.strip V b c ω := by
  unfold strip settledCount initialCount
  simp only [tally_card]
  exact add_le_add
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ h)))
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ h)))

omit [IsProbabilityMeasure μ] in
/-- Two stationary labels suffice. The shorter window controls the
higher threshold directly, and only the strip counts on the larger
window enter the comparison with the lower threshold. -/
theorem two_anchors {ω : Ω} {K R S : ℕ} {l i j : ℤ}
    (hk : 1 ≤ K) (hi : i ∈ Finset.Ioc l (l+R)) (hj : j ∈ Finset.Ioc l (l+S))
    (hbc : b ≤ c) (hb : (L.line b ω).Bounded 0) (hc : (L.line c ω).Bounded 0)
    (ha : (L.line b ω).Anchor K i) (ha' : (L.line c ω).Anchor K i)
    (ha'' : (L.line c ω).Anchor K j) :
    ∀ᶠ s : ℕ in atTop,
      |((L.line b ω).evenShortfall s l : ℝ)| ≤
        6*(K:ℝ) + S + L.strip (Finset.Ioc l (l+R)) b c ω := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ioc.mp hj
  filter_upwards [L.far_bound hk hi₁ hbc hb hc ha ha'] with s hs
  have hj' : (j:ℝ) ≤ l + (S:ℝ) := by exact_mod_cast hj₂
  have hst := L.strip_mono (Finset.Ioc_subset_Ioc (le_refl l) hi₂) b c ω
  have hh := abs_sub_abs_le_abs_sub ((L.line b ω).evenShortfall s l : ℝ)
    ((L.line c ω).evenShortfall s l : ℝ)
  linarith only [hs, hj', hst, hh, L.near_bound hk hj₁ ha'' s]

end PopStack.LineLaw
end
