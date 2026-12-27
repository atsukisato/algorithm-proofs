module

public import AMQ.BlockComparison
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# A simultaneous choice of parameters for the prefix estimate

Keep at least κn/2 labels unexposed, take both the reference tolerance
and the loss coefficient equal to κ, and choose the smoothing scale as
a constant multiple of n. The constants are fixed before taking limits.
-/

namespace AMQ

open Filter Topology Real

private theorem prefix_parameters {κ K₀ : ℝ} (hκ : 0 < κ) (hK : 0 < K₀) :
    ∃ C t : ℝ, 0 < C ∧ 0 < t ∧ 2*t ≤ 1 ∧ K₀+1 ≤ C*(κ/4) ∧
      17*t*(3+C) ≤ κ^2/8 := by
  let C := (K₀+1)/(κ/4)
  have hC : 0 < C := by unfold C; positivity
  let t := min (1/2) (κ^2/8 / (17*(3+C)))
  refine ⟨C,t,hC,by unfold t; positivity,?_,?_,?_⟩
  · have ht : t ≤ 1/2 := min_le_left _ _
    linarith
  · exact (div_mul_cancel₀ _ (by positivity : κ/4 ≠ 0)).symm.le
  · have ht : t ≤ κ^2/8 / (17*(3+C)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at ht
    linarith

/-- A deterministic estimate valid over the entire interval of prefixes. -/
private theorem prefix_charge {n m d K C t κ ρ : ℝ}
    (hn : 0 < n) (hκ : 0 < κ) (hC : 0 < C) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hpar : 17*t*(3+C) ≤ κ^2/8) (hm : κ/2*n ≤ m) (hm' : m ≤ 2*n)
    (hd : 0 ≤ d) (hd' : d ≤ n) (hsmall : d ≤ (t*κ/8)*(κ/2)*n)
    (hexp : d*exp 1 ≤ κ*(κ/2)*n) (hK : K ≤ C*(κ/4)*n) (hρ : ρ ≤ t*κ/8) :
    ρ + d/m + ((d + 17*t^2*(m+d+C*n))/m + t*(K/(C*n))) ≤ t*κ ∧
      ρ + d/m ≤ κ ∧ d*(exp 1 - 1)/(m+d) ≤ κ := by
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hdm : d/m ≤ t*κ/8 := by
    rw [div_le_iff₀ hm₀]
    rw [mul_assoc] at hsmall
    exact hsmall.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have hterm : 17*t^2*(m+d+C*n)/m ≤ t*κ/4 := by
    rw [div_le_iff₀ hm₀]
    calc
      _ ≤ 17*t^2*((3+C)*n) :=
        mul_le_mul_of_nonneg_left (by linarith only [hm',hd']) (by positivity)
      _ = t*n*(17*t*(3+C)) := by ring
      _ ≤ t*n*(κ^2/8) := mul_le_mul_of_nonneg_left hpar (by positivity)
      _ = t*κ/4*(κ/2*n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have hratio : K/(C*n) ≤ κ/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hK])
  refine ⟨?_,?_,?_⟩
  · rw [add_div]
    linarith only [hρ,hdm,hterm,mul_le_mul_of_nonneg_left hratio ht.le,mul_pos ht hκ]
  · linarith only [hρ,hdm,mul_le_mul_of_nonneg_right ht' hκ.le,hκ]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hexp,mul_le_mul_of_nonneg_left hm hκ.le,hd,mul_nonneg hκ.le hd]

private theorem prefix_closure {n M d J K κ η β : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hκ : 0 < κ) (hsmall : κ ≤ 1/8) (htol : 24*κ ≤ η)
    (hJ : (1-2*κ)*n ≤ J) (hM : M ≤ 2*n) (hK : log K ≤ κ*n) (hβ : β ≤ κ)
    (D L : ℝ) (hD : D ≤ 2) (hL : 0 ≤ L)
    (h : J*((1-κ)*L) ≤ d*(n*(D+β)+log K+2*M*κ)) : L/d ≤ D+η := by
  have he : (1-3*κ)*n ≤ J*(1-κ) := by
    have hh := mul_le_mul_of_nonneg_right hJ (show 0 ≤ 1-κ by linarith)
    linarith only [hh,mul_nonneg (sq_nonneg κ) hn.le]
  have hraw : ((1-3*κ)*L)*n ≤ (d*(D+6*κ))*n := by
    have hr : n*(D+β)+log K+2*M*κ ≤ (D+6*κ)*n := by
      linarith only [hK,mul_le_mul_of_nonneg_left hβ hn.le,mul_le_mul_of_nonneg_right hM hκ.le]
    linarith only [h,mul_le_mul_of_nonneg_right he hL,mul_le_mul_of_nonneg_left hr hd.le]
  have hstep := le_of_mul_le_mul_right hraw hn
  have ht : D + 6*κ ≤ (1-3*κ)*(D+η) := by
    have hh : 0 ≤ 1-3*κ := by linarith
    linarith only [mul_le_mul_of_nonneg_left htol hh,
      mul_le_mul_of_nonneg_left hsmall hκ.le, mul_le_mul_of_nonneg_left hD hκ.le,hκ]
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < 1-3*κ by linarith)
  linarith only [hstep,mul_le_mul_of_nonneg_left ht hd.le]

private theorem prefix_cut {M : ℕ} {n κ : ℝ} (hn : 0 < n)
    (hκ : 0 < κ) (hsmall : κ ≤ 1/8) (hround : 1 ≤ κ*n)
    (hM : (1-κ/2)*n ≤ M) :
    ∃ J : ℕ, 0 < J ∧ J < M ∧ (1-2*κ)*n ≤ J ∧
      ∀ j ≤ J, κ/2*n ≤ ((M-j : ℕ) : ℝ) := by
  let J := ⌊(1-κ)*n⌋₊
  have hupper : (J:ℝ) ≤ (1-κ)*n :=
    Nat.floor_le (mul_nonneg (by linarith) hn.le)
  have hlower : (1-2*κ)*n ≤ J := by
    have h : (1-κ)*n < J + (1:ℝ) := Nat.lt_floor_add_one _
    linarith only [h,hround]
  have hpos : (0:ℝ) < J := lt_of_lt_of_le (mul_pos (by linarith) hn) hlower
  have hlt : (J:ℝ) < M := by linarith only [hupper,hM,mul_pos hκ hn]
  have hj : J < M := by exact_mod_cast hlt
  refine ⟨J,by exact_mod_cast hpos,hj,hlower,fun j hj' => ?_⟩
  rw [Nat.cast_sub (hj'.trans hj.le)]
  linarith only [hupper,hM,(Nat.cast_le.mpr hj' : (j:ℝ) ≤ J)]

variable {ι : Type*} {l : Filter ι} {n M d K : ι → ℕ} {β ρ : ι → ℝ} {K₀ : ℝ}

private theorem prefix_log (hn : Tendsto (fun i => (n i:ℝ)) l atTop)
    (hK : Tendsto (fun i => (K i:ℝ)/n i) l (𝓝 K₀))
    (hK₀ : 0 < K₀) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i in l, log (K i) ≤ κ*n i := by
  have h₁ : Tendsto (fun i => log (K₀+1)/n i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have h₂ : Tendsto (fun i => log (n i)/n i) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hn
  have h := h₁.add h₂
  rw [add_zero] at h
  filter_upwards [hn.eventually (eventually_gt_atTop 0),h.eventually_lt_const hκ,
    hK.eventually_const_lt hK₀,hK.eventually_lt_const (show K₀ < K₀+1 by linarith)]
    with i hi hh hk hk'
  change 0 < (n i:ℝ) at hi
  rw [← add_div, div_lt_iff₀ hi] at hh
  have hpos : (0:ℝ) < K i := by simpa only [zero_mul] using (lt_div_iff₀ hi).mp hk
  have hm := log_le_log hpos ((div_lt_iff₀ hi).mp hk').le
  rw [log_mul (by positivity) hi.ne'] at hm
  exact hm.trans hh.le

/-- An admissible prefix and a uniform conversion from the finite entropy
estimate to a loss per deleted key, with any prescribed tolerance. -/
theorem prefix_scale (hn : Tendsto n l atTop)
    (hM : Tendsto (fun i => (M i:ℝ)/n i) l (𝓝 1))
    (hd : Tendsto (fun i => (d i:ℝ)/n i) l (𝓝 0))
    (hK : Tendsto (fun i => (K i:ℝ)/n i) l (𝓝 K₀)) (hK₀ : 0 < K₀)
    (hβ : Tendsto β l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 0))
    (hdpos : ∀ᶠ i in l, 0 < d i) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∃ (J : ℕ) (t scale θ ξ : ℝ),
      0 < J ∧ J < M i ∧ 0 ≤ ξ ∧ 0 < scale ∧ 0 < t ∧ 2*t ≤ 1 ∧
      (∀ j ≤ J, ρ i + (d i:ℝ)/((M i-j : ℕ):ℝ) +
          Law.charge (M i-j) (d i) (K i) scale t ≤ t*ξ ∧
        ρ i + (d i:ℝ)/((M i-j : ℕ):ℝ) ≤ ξ ∧
        d i*(exp 1-1)/((M i:ℝ)+d i-j) ≤ θ) ∧
      ∀ D L : ℝ, D ≤ 2 → 0 ≤ L →
        J*((1-θ)*L) ≤ d i*(n i*(D+β i)+log (K i)+2*M i*ξ) → L/d i ≤ D+η := by
  let κ := min (1/8) (η/24)
  have hκ : 0 < κ := by unfold κ; positivity
  have hsmall : κ ≤ 1/8 := min_le_left _ _
  have htol : 24*κ ≤ η := by
    have ht : κ ≤ η/24 := min_le_right _ _
    linarith
  obtain ⟨C,t,hC,ht,ht',hscale,hpar⟩ := prefix_parameters hκ hK₀
  have hn' : Tendsto (fun i => (n i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hex : Tendsto (fun i => (d i:ℝ)/n i * exp 1) l (𝓝 0) := by
    simpa only [zero_mul] using hd.mul_const (exp 1)
  filter_upwards [hn'.eventually (eventually_gt_atTop 0),
    hn'.eventually (eventually_ge_atTop (1/κ)),
    hM.eventually_const_lt (show 1-κ/2 < 1 by linarith),
    hM.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    hd.eventually_lt_const zero_lt_one,
    hd.eventually_lt_const (show 0 < t*κ/8*(κ/2) by positivity),
    hex.eventually_lt_const (show 0 < κ*(κ/2) by positivity),
    hK.eventually_lt_const (show K₀ < K₀+1 by linarith),
    prefix_log hn' hK hK₀ hκ, hβ.eventually_lt_const hκ,
    hρ.eventually_lt_const (show 0 < t*κ/8 by positivity),hdpos]
    with i hn₀ hn₁ hM₀ hM₁ hd₁ hd₂ hexp hK₁ hlog hb hr hpos
  change (0:ℝ) < n i at hn₀
  have hround : 1 ≤ κ*n i := by
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp hn₁
  obtain ⟨J,hJ,hJM,hj,hleft⟩ :=
    prefix_cut hn₀ hκ hsmall hround ((lt_div_iff₀ hn₀).mp hM₀).le
  have hM' := ((div_lt_iff₀ hn₀).mp hM₁).le
  have hd' : (0:ℝ) < d i := by exact_mod_cast hpos
  refine ⟨J,t,C*n i,κ,κ,hJ,hJM,hκ.le,by positivity,ht,ht',fun j h => ?_,
    prefix_closure hn₀ hd' hκ hsmall htol hj hM' hlog hb.le⟩
  have hm : ((M i-j : ℕ) : ℝ) ≤ 2*n i :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hM'
  have hK' : (K i : ℝ) ≤ C*(κ/4)*n i :=
    ((div_lt_iff₀ hn₀).mp hK₁).le.trans (mul_le_mul_of_nonneg_right hscale hn₀.le)
  rw [div_mul_eq_mul_div] at hexp
  have hh := prefix_charge hn₀ hκ hC ht ht' hpar (hleft j h) hm hd'.le
    ((div_lt_one hn₀).mp hd₁).le ((div_lt_iff₀ hn₀).mp hd₂).le
    ((div_lt_iff₀ hn₀).mp hexp).le hK' hr.le
  unfold Law.charge
  rw [Nat.cast_add, show (M i:ℝ) + d i - j = ((M i-j : ℕ):ℝ) + d i by
    rw [Nat.cast_sub (h.trans hJM.le)]
    ring]
  exact hh

end AMQ
