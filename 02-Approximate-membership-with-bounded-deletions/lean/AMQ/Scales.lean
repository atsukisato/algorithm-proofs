module

public import AMQ.Induction
public import AMQ.OneStep
public import AMQ.GateScale
public import AMQ.Seed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# Applying the finite resampling proof to optimal machines

All parameters of the experiment are chosen after the target accuracy
and number of stages. The construction only uses feasible state counts.
-/
namespace AMQ
open Filter Topology Real

noncomputable def redundancy (m n : ℕ) (ε : ℝ) : ℝ :=
  m * log 2 / n - log (1/ε)

noncomputable def excess (u n D : ℕ) (ε : ℝ) : ℝ :=
  redundancy (optimalBits u n D ε) n ε

private theorem rate_start {τ : Type} {u m k b d : ℕ} (a : Arena τ u m k b d) :
    a.rate k a.n = redundancy m a.n a.ε := by
  have h : (a.n:ℝ) ≠ 0 := by exact_mod_cast a.hn.ne'
  simp only [Arena.rate,redundancy,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
  rw [sub_div,mul_div_cancel_left₀ _ h]

variable {ι : Type*} {l : Filter ι} {u n D d : ι → ℕ} {ε : ι → ℝ} {b r : ℝ}

private theorem tiny_blocks (hn : Tendsto n l atTop)
    (hd : ∀ T : ℕ, ∀ᶠ i in l, T*d i ≤ n i) :
    Tendsto (fun i => (d i:ℝ)/n i) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T,hT⟩ := exists_nat_gt (1/δ)
  filter_upwards [hd T,hn.eventually (eventually_gt_atTop 0)] with i hi hn'
  have ht : (0:ℝ) < T := lt_trans (by positivity) hT
  have hn'' : (0:ℝ) < n i := by exact_mod_cast hn'
  have hc : (T:ℝ)*d i ≤ n i := by exact_mod_cast hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hn'']
  apply lt_of_mul_lt_mul_left _ ht.le
  exact hc.trans_lt (by
    rw [← mul_assoc]
    exact lt_mul_of_one_lt_left hn'' ((div_lt_iff₀ hδ).mp hT))

private theorem Regime.feasible (H : Regime l u n ε) (D : ι → ℕ) :
    ∀ᶠ i in l, Feasible (u i) (n i) (D i) (ε i) (optimalBits (u i) (n i) (D i) (ε i)) :=
  H.positive.mono fun i hi => optimalBits_feasible (u i) (n i) (D i) hi.le

private theorem unit_ratio (hn : Tendsto n l atTop) :
    Tendsto (fun i => (n i:ℝ)/n i) l (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (div_self (by positivity : (n i:ℝ) ≠ 0)).symm

variable [l.NeBot]


private theorem block_limit (H : Regime l u n ε) {k : ℕ} (single : Bool)
    (hb : 0 < b) (hr : 0 ≤ r)
    (hB : Tendsto (fun i => budget (n i) (d i) (ε i)) l (𝓝 b))
    (hR : Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 r))
    (hsize : ∀ T : ℕ, ∀ᶠ i in l, 0 < d i ∧ k*d i ≤ D i ∧ T*d i ≤ n i)
    (hone : ∀ᶠ i in l, single = true → d i = 1) :
    target single k b ≤ r := by
  have hT : Tendsto (fun i => target single k (budget (n i) (d i) (ε i))) l
      (𝓝 (target single k b)) := by
    cases single
    · exact (((hB.const_add 1).pow k).inv₀ (by positivity)).const_sub 1
    · exact (hB.const_mul (-(k:ℝ))).rexp.const_sub 1
  by_contra! h
  let δ := min 1 ((target single k b-r)/3)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hgap : r+δ < target single k b-δ := by
    unfold δ
    linarith only [h,min_le_right (1:ℝ) ((target single k b-r)/3)]
  let C := 2+(k+1)*(b+1)
  have hC : 1 ≤ C := by
    unfold C
    linarith [show 0 ≤ ((k:ℝ)+1)*(b+1) by positivity]
  have hz := tiny_blocks (d := d) H.capacity (fun T => (hsize T).mono fun _ hi => hi.2.2)
  obtain ⟨B,K,A,t,P,H₀,K₀,hP,hσ,ht,hseed⟩ := H.seed k
    ((hsize 0).mono fun _ hi => ⟨hi.1,hi.2.1⟩) hz (H.feasible D) hδ (C+1)
  have hgate := hσ.gate k k (unit_ratio H.capacity) (Eventually.of_forall fun _ => le_rfl)
    ht (b/2) hC hδ
  suffices ∀ᶠ _ in l, False from this.exists.choose_spec
  filter_upwards [hseed,hgate,hone,hB.eventually_const_lt (show b/2 < b by linarith),
    hB.eventually_lt_const (show b < b+1 by linarith),
    hR.eventually_const_lt (show -1 < r by linarith),
    ((hR.add_const δ).sub (hT.sub_const δ)).eventually_lt_const (sub_neg.mpr hgap)]
    with i ht' hg ho hl hu hlo hbad
  obtain ⟨ht',τ,a,han,haK,haH,hae,haP,Ω,inst,p,x,hx,hrx,hscore⟩ := ht'
  have hs : budget (n i) (d i) (ε i) ≤ C := by
    unfold C
    linarith only [hu,show (0:ℝ) ≤ k*(b+1) by positivity]
  have hstart : -C + k * budget (n i) (d i) (ε i) ≤ excess (u i) (n i) (D i) (ε i) := by
    unfold C
    linarith only [hlo,mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg k),hb]
  have hra : a.rate k (n i) = excess (u i) (n i) (D i) (ε i) :=
    (congrArg (a.rate k) han.symm).trans ((rate_start a).trans (by rw [han,hae]; rfl))
  have Hs := Arena.bounded (single := single) hx hrx ht' hscore han.ge hδ hδ'
    (show C+1 < a.P by rw [haP]; exact hP) hC (half_pos hb) (by rw [han,hae]; exact hl.le)
    (by rw [han,hae]; exact hs) ho (by rw [hra,han,hae]; exact hstart)
    (by rw [han,haK,haH]; exact hg)
  rw [hra,han,hae] at Hs
  exact (sub_neg.mp hbad).not_ge Hs.le

/-- A fixed positive number of deletions uses the integer jump bound. -/
theorem fixed_limit (H : Regime l u n ε) (hb : 0 < b) (hr : 0 ≤ r)
    (hB : Tendsto (fun i => budget (n i) (D i) (ε i)) l (𝓝 b))
    (hR : Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 r))
    {h : ℕ} (hh : 0 < h) (hd : ∀ᶠ i in l, D i = h) : 1 - exp (-b) ≤ r := by
  have hsize : ∀ T : ℕ, ∀ᶠ i in l, 0 < (1:ℕ) ∧ h*1 ≤ D i ∧ T*1 ≤ n i := by
    intro T
    filter_upwards [hd,H.capacity.eventually (eventually_ge_atTop T)] with i hi ht
    simp [hi,ht]
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hs : Tendsto (fun i => budget (n i) 1 (ε i)) l (𝓝 (b/h)) := by
    refine (hB.div_const h).congr' ?_
    filter_upwards [hd] with i hi
    simp only [budget,hi,Nat.cast_one,one_mul,mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']
  have h₁ := block_limit (d := fun _ => 1) H true (div_pos hb hp) hr hs hR hsize
    (Eventually.of_forall fun _ _ => rfl)
  simpa only [target,ite_true,neg_mul,mul_div_cancel₀ _ hp.ne'] using h₁

/-- For many deletions, take the input limit at fixed k before sending
the number of stages to infinity. -/
theorem growing_limit (H : Regime l u n ε) (hb : 0 < b) (hr : 0 ≤ r)
    (hB : Tendsto (fun i => budget (n i) (D i) (ε i)) l (𝓝 b))
    (hR : Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 r))
    (hd : Tendsto D l atTop) : 1 - exp (-b) ≤ r := by
  rw [exp_neg]
  have he := (Real.tendsto_one_add_div_pow_exp b).inv₀ (Real.exp_pos b).ne'
  apply le_of_tendsto (he.const_sub 1)
  filter_upwards [eventually_gt_atTop 0] with k hk
  obtain ⟨d,hs,hsize⟩ := growing_scale H.capacity H.vanishes H.positive hB hd hk
  exact block_limit H false (by positivity) hr hs hR hsize
    (Eventually.of_forall fun _ h => by contradiction)


/-- For an unbounded normalized budget a single block suffices. Its step
size can be arbitrarily large even when a block contains only one key. -/
theorem large_limit (H : Regime l u n ε) (hr : 0 ≤ r)
    (hB : Tendsto (fun i => budget (n i) (D i) (ε i)) l atTop)
    (hR : Tendsto (fun i => excess (u i) (n i) (D i) (ε i)) l (𝓝 r)) :
    1 ≤ r := by
  by_contra! h
  let δ := (1-r)/4
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ ≤ 1 := by unfold δ; linarith
  let P₀ := (largeCap δ:ℝ)+3
  obtain ⟨d,hd⟩ := large_scale H.capacity H.vanishes H.positive hB
    (show 0 < 4*P₀/δ by unfold P₀; positivity)
  have hz := tiny_blocks (d := d) H.capacity (fun T => (hd T).mono fun _ hi => hi.2.2.1)
  obtain ⟨B,K,A,t,P,H₀,K₀,hP,hσ,ht,hseed⟩ := H.seed (d := d) 1
    ((hd 0).mono fun _ hi => ⟨hi.1,by simpa using hi.2.1⟩) hz (H.feasible D) hδ P₀
  suffices ∀ᶠ _ in l, False from this.exists.choose_spec
  filter_upwards [hseed,hσ.oneGate ht hδ,hd 1,
    hR.eventually_lt_const (show r < r+δ by linarith),
    hR.eventually_const_lt (show -1 < r by linarith)] with i hi hg hs hu hl
  obtain ⟨ht',τ,a,han,haK,haH,hae,haP,Ω,inst,p,x,hx,hrx,hscore⟩ := hi
  have he : a.rate 1 a.n = excess (u i) (n i) (D i) (ε i) := by
    rw [rate_start,han,hae]; rfl
  have hv : ∀ j, (x j).Valid (le_refl 1) a.n := by rw [han]; exact hx
  have ha : Arena.Rich p x a.n (t i) := by rw [han]; exact hrx
  have hi := Arena.one_step hv ha ht' hscore hδ hδ' (by rw [haP]; exact hP)
    (by rw [he]; exact hl.le) (by rw [han,hae]; exact hs.2.2.2)
    (by rw [han,haK,haH]; exact hg)
  rw [he] at hi
  unfold δ at hi hu
  linarith
end AMQ
