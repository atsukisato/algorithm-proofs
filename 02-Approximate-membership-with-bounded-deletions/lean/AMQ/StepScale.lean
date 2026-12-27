module

public import AMQ.StepData
public import AMQ.PrefixScale
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Feasibility of the finite step estimates

After deleting the reservoir and the next block, the remaining
population still has size asymptotic to n. The entropy deficit per
reservoir label goes to zero. An inverse square root of this deficit,
regularized by the reciprocal reservoir size, allows the score and
the deficit of one selected block to be controlled simultaneously.
-/

namespace AMQ.Sizes

open Filter Topology Real

variable {ι : Type*} {l : Filter ι} {n b d K : ι → ℕ} {H : ι → ℝ} {H₀ K₀ : ℝ}

private theorem block_ratio (hs : Sizes l n b d K H H₀ K₀) :
    Tendsto (fun i => (d i:ℝ)/n i) l (𝓝 0) := by
  have ht := hs.small.mul hs.bd
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs.pos] with i hi
  obtain ⟨hd,hb⟩ := hi
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

private theorem shrink {X Y : ι → ℕ} (hn : Tendsto n l atTop)
    (hx : Tendsto (fun i => (X i:ℝ)/n i) l (𝓝 1))
    (hy : Tendsto (fun i => (Y i:ℝ)/n i) l (𝓝 0)) :
    (∀ᶠ i in l, Y i < X i) ∧
      Tendsto (fun i => ((X i-Y i : ℕ):ℝ)/n i) l (𝓝 1) := by
  have hlt : ∀ᶠ i in l, Y i < X i := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hx.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
      hy.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi h₁ h₂
    have hn' : (0:ℝ) < n i := by exact_mod_cast hi
    exact_mod_cast (div_lt_div_iff_of_pos_right hn').mp (h₂.trans h₁)
  have ht := hx.sub hy
  rw [sub_zero] at ht
  refine ⟨hlt, ht.congr' ?_⟩
  filter_upwards [hlt] with i hi
  rw [Nat.cast_sub hi.le,sub_div]

private theorem spread_zero {X Y : ι → ℕ} (hn : Tendsto n l atTop)
    (hx : Tendsto (fun i => (X i:ℝ)/n i) l (𝓝 1))
    (hy : Tendsto (fun i => (Y i:ℝ)/n i) l (𝓝 1)) :
    Tendsto (fun i => log (X i) - log (Y i)) l (𝓝 0) := by
  have hh := (hx.log one_ne_zero).sub (hy.log one_ne_zero)
  rw [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hx.eventually_const_lt zero_lt_one, hy.eventually_const_lt zero_lt_one] with i hi hi₁ hi₂
  have hn' : (0:ℝ) < n i := by exact_mod_cast hi
  have hx' : (0:ℝ) < X i := by simpa using (lt_div_iff₀ hn').mp hi₁
  have hy' : (0:ℝ) < Y i := by simpa using (lt_div_iff₀ hn').mp hi₂
  rw [log_div hx'.ne' hn'.ne',log_div hy'.ne' hn'.ne',sub_sub_sub_cancel_right]

private theorem scale_div {f g : ι → ℝ} {a c : ℝ} (hn : Tendsto n l atTop)
    (hf : Tendsto (fun i => f i/n i) l (𝓝 a))
    (hg : Tendsto (fun i => g i/n i) l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i => f i/g i) l (𝓝 (a/c)) := by
  refine (hf.div hg hc.ne').congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  change f i/n i / (g i/n i) = f i/g i
  rw [div_div_div_cancel_right₀ (by positivity)]

private theorem deficit_ratio (hs : Sizes l n b d K H H₀ K₀) {r : ι → ℝ}
    (hr : Tendsto (fun i => r i/(b i*(d i:ℝ))) l (𝓝 0)) :
    Tendsto (fun i => r i/n i) l (𝓝 0) := by
  have ht := hr.mul hs.bd
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs.pos] with i hi
  obtain ⟨hd,hb⟩ := hi
  rw [← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

private theorem cert_ratio (hs : Sizes l n b d K H H₀ K₀) :
    Tendsto (fun i => log ((K i).choose (d i))/(b i*(d i:ℝ))) l (𝓝 0) := by
  simpa only [one_mul] using (hs.code 1).1

private theorem waste_zero (hs : Sizes l n b d K H H₀ K₀) (k h : ℕ)
    {M : ι → ℕ} {r ρ : ι → ℝ}
    (hM : Tendsto (fun i => (M i:ℝ)/n i) l (𝓝 1))
    (hr : Tendsto (fun i => r i/(b i*(d i:ℝ))) l (𝓝 0))
    (hρ : Tendsto ρ l (𝓝 0)) :
    Tendsto (fun i => Arena.waste (n i) k (b i) (d i) h (M i) (K i) (H i) (r i) (ρ i))
      l (𝓝 0) := by
  have hd := block_ratio hs
  have hn : Tendsto (fun i => (n i:ℝ)/n i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.cap.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (by positivity : (n i:ℝ) ≠ 0)).symm
  have hratio := scale_div (f := fun i => (K i:ℝ)) hs.cap hs.Kratio hs.Hratio hs.hH
  have hlog := hratio.log (div_pos hs.hK hs.hH).ne'
  have hdH := scale_div (f := fun i => (d i:ℝ)) hs.cap hd hs.Hratio hs.hH
  have h₁ := hM.mul (hdH.const_mul ((h+1:ℕ):ℝ))
  have h₂ := (((hs.bd.const_mul (h:ℝ)).add hd).add
    (hd.const_mul ((k-(h+1):ℕ):ℝ))).mul hlog
  have h₃ := (deficit_ratio hs (cert_ratio hs)).const_mul (2*((h+1:ℕ):ℝ))
  have h₄ := (deficit_ratio hs hr).const_mul 2
  have h₅ := hd.mul hρ
  have ht := (((((hn.sub hM).add h₁).add h₂).add h₃).add h₄).add h₅
  simp only [zero_div,mul_zero,zero_mul,add_zero,sub_self] at ht
  refine ht.congr fun i => ?_
  simp only [Arena.waste, Nat.cast_mul, div_eq_mul_inv]
  ring

private theorem penalties (hs : Sizes l n b d K H H₀ K₀) {w : ι → ℝ}
    (hw : Tendsto w l (𝓝 0)) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ L ρ : ι → ℝ, Tendsto ρ l (𝓝 0) ∧
      ∀ᶠ i in l, 0 < L i ∧ L i*w i ≤ η ∧ (C+2)/L i+w i ≤ ρ i := by
  let a := fun i => √(|w i| + 1/(b i*(d i:ℝ)))
  have ha : Tendsto a l (𝓝 0) := by
    simpa only [abs_zero,add_zero,sqrt_zero] using (hw.abs.add hs.inv).sqrt
  refine ⟨fun i => (a i)⁻¹,fun i => (C+2)*a i+w i,?_,?_⟩
  · simpa only [mul_zero, add_zero] using (ha.const_mul (C+2)).add hw
  filter_upwards [hs.pos, ha.eventually_lt_const hη] with i hi hi'
  obtain ⟨hd,hb⟩ := hi
  have hpos : 0 < a i := by unfold a; positivity
  refine ⟨inv_pos.mpr hpos, le_trans ?_ hi'.le, by rw [div_inv_eq_mul]⟩
  rw [← div_eq_inv_mul, div_le_iff₀ hpos]
  unfold a
  rw [Real.mul_self_sqrt (by positivity)]
  exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))

/-- The finite constraints of the resampling step hold eventually,
uniformly over the prefix lengths up to the chosen cutoff. -/
theorem step (hs : Sizes l n b d K H H₀ K₀) (k h : ℕ) {N : ι → ℕ} {r : ι → ℝ}
    (hN : Tendsto (fun i => (N i:ℝ)/n i) l (𝓝 1)) (hle : ∀ᶠ i in l, N i ≤ n i)
    (hr : Tendsto (fun i => r i/(b i*(d i:ℝ))) l (𝓝 0))
    (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, Arena.StepOK (n i) k (b i) (d i) h (N i) (K i) (H i) (r i) C η := by
  let P := fun i => N i - h*(b i*d i)
  let M := fun i => P i - d i
  have hbd : Tendsto (fun i => ((b i*d i:ℕ):ℝ)/n i) l (𝓝 0) := by
    simpa only [Nat.cast_mul] using hs.bd
  have hcnt : Tendsto (fun i => ((h*(b i*d i):ℕ):ℝ)/n i) l (𝓝 0) := by
    simpa only [Nat.cast_mul,mul_zero,← mul_div_assoc] using hs.bd.const_mul (h:ℝ)
  obtain ⟨hp,hP⟩ := shrink hs.cap hN hcnt
  obtain ⟨hm,hM⟩ := shrink hs.cap hP (block_ratio hs)
  obtain ⟨hsz,hrest⟩ := shrink hs.cap hP hbd
  have hspread : Tendsto (fun i => Arena.spread (N i) h (b i) (d i)) l (𝓝 0) :=
    spread_zero hs.cap hP hrest
  let w (i : ι) := r i/(b i*(d i:ℝ)) +
    ((h+1:ℕ):ℝ)*(log ((K i).choose (d i))/(b i*(d i:ℝ))) + Arena.spread (N i) h (b i) (d i)
  have hw : Tendsto w l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hr.add ((cert_ratio hs).const_mul ((h+1:ℕ):ℝ))).add hspread
  obtain ⟨L,ρ,hρ,hL⟩ := penalties hs hw C hη
  have hβ := waste_zero hs k h hM hr hρ
  have hpar := prefix_scale hs.cap hM (block_ratio hs) hs.Kratio hs.hK hβ hρ
    (hs.pos.mono (fun _ hi => hi.1)) (half_pos hη)
  filter_upwards [hp,hm,hsz,hle,hs.pos,hL,hpar] with i hi hi' hi'' hni hpos hLi hpar'
  obtain ⟨J,t,scale,θ,ξ,hJ⟩ := hpar'
  refine ⟨M i,J,L i,w i,ρ i,t,scale,θ,ξ,?_,?_,?_,hLi.1,?_,hLi.2.1,hLi.2.2,hJ⟩
  · unfold M P
    omega
  · unfold M P
    omega
  · omega
  · obtain ⟨hd,hb⟩ := hpos
    have hnz : b i*(d i:ℝ) ≠ 0 := by positivity
    unfold w
    rw [mul_add, mul_add, mul_div_cancel₀ _ hnz,
      mul_left_comm (b i*(d i:ℝ)) ((h+1:ℕ):ℝ), mul_div_cancel₀ _ hnz]

end AMQ.Sizes
