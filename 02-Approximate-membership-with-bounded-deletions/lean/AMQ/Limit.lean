module

public import AMQ.Scales

@[expose] public section

/-!
# From finite resampling estimates to the asymptotic lower bound

An ultrafilter of counterexamples forces the normalized budget to diverge
or converge to a finite limit. In the positive finite case, the deletion
count either diverges or is eventually constant along that ultrafilter.
-/
namespace AMQ
open Filter Topology Real Finset

variable {ι : Type*}

private theorem compact_limit {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsCompact s) (f : Ultrafilter ι) (x : ι → α)
    (hx : ∀ᶠ i in (f : Filter ι), x i ∈ s) :
    ∃ y ∈ s, Tendsto x (f : Filter ι) (𝓝 y) := by
  obtain ⟨y,hy,ht⟩ := hs.ultrafilter_le_nhds' (Ultrafilter.map x f) hx
  rw [Ultrafilter.coe_map] at ht
  exact ⟨y,hy,ht⟩

private theorem budget_limit {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [CompactIccSpace α] (f : Ultrafilter ι) (x : ι → α) {a : α}
    (ha : ∀ᶠ i in (f : Filter ι), a ≤ x i) :
    Tendsto x (f : Filter ι) atTop ∨ ∃ y, a ≤ y ∧ Tendsto x (f : Filter ι) (𝓝 y) := by
  by_cases ht : Tendsto x (f : Filter ι) atTop
  · exact Or.inl ht
  rw [tendsto_atTop] at ht
  obtain ⟨t,ht⟩ := not_forall.mp ht
  have hb := Ultrafilter.eventually_not.mpr ht
  obtain ⟨y,hy,hlim⟩ := compact_limit (isCompact_Icc (a := a) (b := t)) f x
    (by filter_upwards [ha,hb] with i hl hr using ⟨hl, le_of_not_ge hr⟩)
  exact Or.inr ⟨y,hy.1,hlim⟩

/-- All deletion budgets, including ones that oscillate between regimes. -/
theorem lower_eventually {l : Filter ι} {D u n : ι → ℕ} {ε : ι → ℝ}
    (H : Regime l u n ε)
    (hb : ∀ᶠ i in l, 0 ≤ budget (n i) (D i) (ε i))
    (hstatic : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, -δ ≤ excess (u i) (n i) (D i) (ε i))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, 1 - exp (-budget (n i) (D i) (ε i)) ≤
      excess (u i) (n i) (D i) (ε i) + δ := by
  let b := fun i => budget (n i) (D i) (ε i)
  let R := fun i => excess (u i) (n i) (D i) (ε i)
  have hzero (i) (hi : D i = 0) : b i = 0 := by simp [b,budget,hi]
  by_contra h
  let bad := fun i => ¬1 - exp (-b i) ≤ R i + δ
  have hbad : ∃ᶠ i in l, bad i := not_eventually.mp h
  let := frequently_iff_neBot.mp hbad
  let f := Ultrafilter.of (l ⊓ 𝓟 {i | bad i})
  have hf : (f : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have H' : Regime (f : Filter ι) u n ε :=
    ⟨H.capacity.mono_left hf, H.vanishes.mono_left hf, H.positive.filter_mono hf,
      H.inhabited.filter_mono hf, H.sparse.mono_left hf⟩
  have hv : ∀ᶠ i in (f : Filter ι), R i + δ < 1 - exp (-b i) := by
    refine Eventually.filter_mono (Ultrafilter.of_le _) (eventually_inf_principal.mpr ?_)
    exact Eventually.of_forall fun _ hi => lt_of_not_ge hi
  obtain ⟨r,_,hR⟩ := compact_limit (isCompact_Icc (a := (-1:ℝ)) (b := 1)) f R (by
    filter_upwards [(hstatic 1 one_pos).filter_mono hf, hv] with i hl hi
    exact ⟨hl, by linarith [exp_pos (-b i)]⟩)
  have hr' : 0 ≤ r := by
    apply le_of_forall_pos_le_add
    intro ε hε
    linarith [ge_of_tendsto hR ((hstatic ε hε).filter_mono hf)]
  rcases budget_limit f b (hb.filter_mono hf) with htop | ⟨B,hB,hb'⟩
  · have hl := large_limit (D := D) H' hr' htop hR
    have hu : r + δ ≤ 1 := le_of_tendsto (hR.add_const δ) (by
      filter_upwards [hv] with i hi
      linarith [exp_pos (-b i)])
    linarith
  have hv' := le_of_tendsto_of_tendsto (hR.add_const δ)
    (hb'.neg.rexp.const_sub 1) (hv.mono fun _ hi => hi.le)
  rcases hB.eq_or_lt with hB | hB
  · simp only [← hB, neg_zero, exp_zero] at hv'
    linarith
  suffices 1 - exp (-B) ≤ r by linarith
  rcases budget_limit f D (a := 0) (Eventually.of_forall fun _ => Nat.zero_le _)
    with hd | ⟨h,_,hd⟩
  · exact growing_limit H' hB hr' hb' hR hd
  rw [nhds_discrete, tendsto_pure] at hd
  have hh : 0 < h := by
    by_contra! he
    have h0 : Tendsto b (f : Filter ι) (𝓝 0) :=
      tendsto_nhds_of_eventually_eq (hd.mono fun i hi => hzero i (by omega))
    exact hB.ne' (tendsto_nhds_unique hb' h0)
  exact fixed_limit H' hB hr' hb' hR hh hd

end AMQ
