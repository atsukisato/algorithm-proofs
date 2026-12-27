module

public import AMQ.StepData

@[expose] public section

/-!
# Scale estimates for restriction and trimming

The information deficits are measured relative to b*d. At the terminal
stage only the weaker scale n is needed. The estimates allow the number
of discarded labels to be any integer bounded by B*d.
-/

namespace AMQ

open Filter Topology Real

/-- Deficit after a restriction, a certificate, and a second restriction
followed by trimming. The two probability thresholds are τ and φ. -/
noncomputable def nextErr (r τ : ℝ) (h K N d e : ℕ) (φ : ℝ) :=
  (((r + log 2) / τ + ((h+1 : ℕ) : ℝ) * log (K.choose d) + log 2) / φ
    + log (N.choose e) + log (K.choose d))

namespace Sizes

variable {ι : Type*} {l : Filter ι} {n b d K N e : ι → ℕ} {H r : ι → ℝ}
  {H₀ K₀ τ φ δ : ℝ} (hs : Sizes l n b d K H H₀ K₀)

include hs

private theorem transfer_scale
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0)) :
    Tendsto (fun i => r i / n i) l (𝓝 0) := by
  have ht := hr.mul hs.bd
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs.pos] with i hi
  have hd : (0 : ℝ) < d i := by exact_mod_cast hi.1
  have hb : (0 : ℝ) < b i := by exact_mod_cast hi.2
  exact div_mul_div_cancel₀ (mul_pos hb hd).ne'

theorem dr : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0) :=
  hs.transfer_scale (r := fun i => d i) hs.small

theorem logratio : Tendsto (fun i => log ((K i : ℝ) / H i)) l (𝓝 (log (K₀/H₀))) := by
  have ht := (hs.Kratio.div hs.Hratio hs.hH.ne').log (div_pos hs.hK hs.hH).ne'
  refine ht.congr' ?_
  filter_upwards [hs.cap.eventually (eventually_gt_atTop 0)] with i hi
  have hn : (0 : ℝ) < n i := by exact_mod_cast hi
  exact congrArg log (div_div_div_cancel_right₀ hn.ne' _ _)

/-- A strictly negative limiting charge contradicts the terminal
entropy inequality, uniformly in the rate and the terminal score. -/
theorem endgame (k : ℕ) (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1))
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0)) (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ R z : ℝ, -1 ≤ z → N i ≤ n i → R + z ≤ -δ →
      ¬ 0 ≤ n i * R + N i * z + k * (d i : ℝ) * log ((K i : ℝ) / H i) + r i := by
  have ht := (((tendsto_const_nhds (x := (1 : ℝ))).sub hN).add
    ((hs.dr.const_mul (k : ℝ)).mul hs.logratio)).add (hs.transfer_scale hr)
  simp only [sub_self,mul_zero,zero_mul,add_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ,
    hs.cap.eventually (eventually_gt_atTop 0)] with i h hi
  intro R z hz hle ha hbad
  have hn : (0 : ℝ) < n i := by exact_mod_cast hi
  have hN' : (N i : ℝ) ≤ n i := by exact_mod_cast hle
  change 1 - (N i : ℝ)/n i + (k : ℝ) * (d i / (n i : ℝ)) *
    log ((K i : ℝ)/H i) + r i / n i < δ at h
  have hcost := mul_lt_mul_of_pos_right h hn
  rw [add_mul,add_mul,sub_mul,one_mul,div_mul_cancel₀ _ hn.ne',
    mul_right_comm _ (log _), mul_assoc (k : ℝ) _ (n i : ℝ), div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne'] at hcost
  linarith only [hbad,hcost,mul_le_mul_of_nonneg_left ha hn.le,
    mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hN')]

/-- The next reservoir and any fixed multiple of the deletion block
fit in the remaining population. -/
theorem remove (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1)) (B h : ℕ) :
    ∀ᶠ i in l, B*d i + h*(b i*d i) ≤ N i := by
  have ht := (hs.dr.const_mul (B : ℝ)).add (hs.bd.const_mul (h : ℝ))
  simp only [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    hN.eventually_const_lt (by norm_num : (1 : ℝ)/2 < 1),
    hs.cap.eventually (eventually_gt_atTop 0)] with i ha hb hn
  have hpos : (0 : ℝ) < n i := by exact_mod_cast hn
  have hc := (ha.trans hb).le
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hpos] at hc
  exact_mod_cast hc

/-- Removing a bounded multiple of d does not change the limiting
population fraction. -/
theorem remain (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1)) (B : ℕ)
    (he : ∀ᶠ i in l, e i ≤ B*d i) :
    Tendsto (fun i => ((N i - e i : ℕ) : ℝ) / n i) l (𝓝 1) := by
  have ht := hs.dr.const_mul (B : ℝ)
  rw [mul_zero] at ht
  have hsmall : Tendsto (fun i => (e i : ℝ) / n i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ ht
    filter_upwards [he] with i hi
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity)
  have hlim := hN.sub hsmall
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [he, hs.remove hN B 0] with i hi hn
  rw [Nat.cast_sub (show e i ≤ N i by omega),sub_div]


omit hs in
private theorem choose_increasing {x y n : ℕ} (hxy : x ≤ y) (hy : y ≤ n/2) :
    n.choose x ≤ n.choose y := by
  induction y, hxy using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left hy)

private theorem trim_cost (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1))
    (hle : ∀ᶠ i in l, N i ≤ n i) (B : ℕ) (he : ∀ᶠ i in l, e i ≤ B*d i) :
    Tendsto (fun i => log ((N i).choose (e i)) / (b i * (d i : ℝ))) l (𝓝 0) := by
  have hsmall := hs.remove hN (2*B) 0
  simp only [zero_mul, add_zero, mul_assoc] at hsmall
  refine squeeze_zero' ?_ ?_ (hs.code B).2
  · filter_upwards [he,hsmall] with i hi h
    have hc : (1 : ℝ) ≤ (N i).choose (e i) := by
      exact_mod_cast (Nat.choose_pos (show e i ≤ N i by omega) : 1 ≤ (N i).choose (e i))
    exact div_nonneg (log_nonneg hc) (by positivity)
  · filter_upwards [he,hsmall,hle] with i hi h hn
    refine div_le_div_of_nonneg_right (log_le_log ?_ ?_) (by positivity)
    · exact_mod_cast Nat.choose_pos (show e i ≤ N i by omega)
    · have hc := (Nat.choose_le_choose (e i) hn).trans
        (choose_increasing hi (show B*d i ≤ n i/2 by omega))
      exact_mod_cast hc

/-- Restricting twice, recording a certificate and trimming a bounded
number of blocks still incurs a negligible cost relative to b*d. -/
theorem nextErr (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1))
    (hle : ∀ᶠ i in l, N i ≤ n i)
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0))
    (B h : ℕ) (he : ∀ᶠ i in l, e i ≤ B*d i) (ht : 0 < τ) (hp : 0 < φ) :
    Tendsto (fun i => AMQ.nextErr (r i) τ h (K i) (N i) (d i) (e i) φ /
      (b i * (d i : ℝ))) l (𝓝 0) := by
  have hc : Tendsto (fun i => log 2 / (b i * (d i : ℝ))) l (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using hs.inv.const_mul (log 2)
  have hk : Tendsto (fun i => log ((K i).choose (d i)) / (b i * (d i : ℝ))) l (𝓝 0) := by
    simpa only [one_mul] using (hs.code 1).1
  have ht₁ := (hr.add hc).div tendsto_const_nhds ht.ne'
  have ht₂ := ((ht₁.add (hk.const_mul ((h+1 : ℕ) : ℝ))).add hc).div tendsto_const_nhds hp.ne'
  have hlim := (ht₂.add (hs.trim_cost hN hle B he)).add hk
  simp only [add_zero, zero_div, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards with i
  simp only [Pi.div_apply, AMQ.nextErr, add_div,
    div_right_comm _ (b i * (d i : ℝ)), ← mul_div_assoc]

end Sizes
end AMQ
