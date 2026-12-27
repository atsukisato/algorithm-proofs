module

public import AMQ.Initial
public import AMQ.StepData
public import AMQ.SamplingScale
public import AMQ.Select

@[expose] public section

/-!
# Starting the iteration

The initial score bound is an average. Keeping the rows of score at most
δ has a uniform positive probability, so the conditional entropy deficit
remains negligible compared with the number of labels per stage.
-/

namespace AMQ
open Filter Topology Real Finset
open scoped Classical

/-- A law on valid initial rows satisfying the pointwise score bound. -/
def Seed (u n m k b d K : ℕ) (H ε P r δ : ℝ) : Prop :=
  ∃ (τ : Type) (a : Arena τ u m k b d),
    a.n = n ∧ a.K = K ∧ a.H = H ∧ a.ε = ε ∧ a.P = P ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Law Ω) (x : Ω → a.Row k),
      (∀ i, (x i).Valid (le_refl k) n) ∧ Arena.Rich p x n r ∧
      ∀ i, (x i).score (le_refl k) ≤ δ

private theorem select_seed {u n m k b d K : ℕ} {H ε P r δ : ℝ}
    {τ Ω : Type} [Fintype Ω] {a : Arena τ u m k b d}
    (han : a.n = n) (haK : a.K = K) (haH : a.H = H) (hae : a.ε = ε) (haP : a.P = P)
    {p : Law Ω} {x : Ω → a.Row k}
    (hx : ∀ i, (x i).Valid (le_refl k) n) (hr : Arena.Rich p x n r) (hr' : 0 ≤ r)
    (hδ : 0 < δ) (havg : p.avg (fun i => (x i).score (le_refl k)) ≤ δ / 2) :
    Seed u n m k b d K H ε P ((r + log 2) / (δ / 2 / (δ + 1))) δ := by
  let E := fun i => (x i).score (le_refl k) ≤ δ
  have hp : δ / 2 / (δ + 1) ≤ p.prob E :=
    p.prob_low (fun i => (x i).score (le_refl k))
      (fun i => ((x i).floor _).trans ((x i).low_le _)) (by linarith) (by linarith only [havg])
  have hq : 0 < δ / 2 / (δ + 1) := by positivity
  have hz := hq.trans_le hp
  have h := hr.restrict hx hz
  have hw := div_le_div_of_nonneg_left (add_nonneg hr' (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    hq hp
  exact ⟨τ,a,han,haK,haH,hae,haP,{i // E i},inferInstance,p.restrict E hz,
    fun i => x i,fun i => hx i,⟨(sub_le_sub_left hw _).trans h.source,
      (sub_le_sub_left hw _).trans h.labels⟩,fun i => i.property⟩

/-- Every feasible family yields a seed with a negligible deficit for
any fixed positive score threshold. -/
theorem Regime.seed {ι : Type*} {l : Filter ι} {u n : ι → ℕ} {ε : ι → ℝ}
    (H : Regime l u n ε) {D m d : ι → ℕ} (k : ℕ)
    (hd : ∀ᶠ i in l, 0 < d i ∧ k * d i ≤ D i)
    (hz : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hm : ∀ᶠ i in l, Feasible (u i) (n i) (D i) (ε i) (m i))
    {δ : ℝ} (hδ : 0 < δ) (P₀ : ℝ) :
    ∃ (b K : ι → ℕ) (A r : ι → ℝ) (P H₀ K₀ : ℝ),
      P₀ < P ∧ Sizes l n b d K A H₀ K₀ ∧
      Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0) ∧
      ∀ᶠ i in l, 0 ≤ r i ∧ Seed (u i) (n i) (m i) k (b i) (d i) (K i) (A i) (ε i) P (r i) δ := by
  obtain ⟨v,K,b,P,H₀,K₀,hH,hK,hP,hP₀,hv,hK',hbd,h1,hd',hr,hchoose,hgood⟩ :=
    H.samplingScale k (hd.mono fun _ h => h.1) hz (half_pos hδ) P₀
  let A := fun i => ε i * v i
  let r₀ := fun i => 2 * ((n i : ℝ) + k * (d i : ℝ)) ^ 2 / v i
  let q := δ / 2 / (δ + 1)
  let r := fun i => (r₀ i + log 2) / q
  have hb := hgood.mono fun _ h => h.2.2.2.1
  refine ⟨b,K,A,r,P,H₀,K₀,hP₀,⟨H.capacity,(hd.mono fun _ h => h.1).and hb,
    hH,hK,hv,hK',hbd,h1,hd',hchoose⟩,?_,?_⟩
  · have ht := (hr.add (h1.const_mul (log 2))).div_const q
    simp only [mul_zero, add_zero, zero_div] at ht
    refine ht.congr fun i => ?_
    unfold r r₀
    rw [mul_one_div, ← add_div, div_right_comm _ q]
  · filter_upwards [hm,hgood,hd,H.positive,H.capacity.eventually (eventually_gt_atTop 0)]
      with i hmi hi hdi hei hni
    obtain ⟨hvi,hui,hKi,hbi,hlog,hsize,hres,hscore⟩ := hi
    obtain ⟨τ,_,μ,M,hc⟩ := hmi
    obtain ⟨V,_,hV⟩ := exists_subset_card_eq
      (show v i ≤ (univ : Finset (Fin (u i))).card by simpa using hui)
    obtain ⟨a,han,haK,hav,hae,haP,Ω,_,p,x,hx,hrich,havg⟩ :=
      hc.initial V hV hni hvi hei hbi hdi.1 hKi hP hlog hdi.2 hsize hres
    have haH : a.H = A i := by rw [Arena.H,hav,hae]
    have hr₀ : 0 ≤ r₀ i := by unfold r₀; positivity
    refine ⟨?_,select_seed han haK haH hae haP hx hrich hr₀ hδ (havg.trans hscore)⟩
    exact div_nonneg (add_nonneg hr₀ (log_nonneg (by norm_num))) (by unfold q; positivity)

end AMQ
