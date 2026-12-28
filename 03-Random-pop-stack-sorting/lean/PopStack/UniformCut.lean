module

public import PopStack.RandomLine
public import PopStack.Deviation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Uniform almost sure estimates in linear windows

The exponential estimates on the initial data apply to every cut of
the growing window by a union bound and Borel–Cantelli. The left-tail
test at the far endpoint of an interval also bounds its initial count.
-/
@[expose] public section
noncomputable section
namespace PopStack.IID
open Filter MeasureTheory Finset Topology Deviation

theorem ae_avoid_eventually {E : ℕ → Set Ω}
    (h : Tendsto (fun n : ℕ => (n:ℝ)^2 * μ.real (E n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  have hs : Summable (fun n => μ.real (E n)) := by
    apply Summable.of_norm_bounded_eventually_nat
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    filter_upwards [h.eventually_lt_const zero_lt_one, eventually_gt_atTop 0] with n hn hn'
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, le_div_iff₀' (by positivity)]
    exact hn.le
  have he (n : ℕ) : ENNReal.ofReal (μ.real (E n)) = μ (E n) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  apply ae_eventually_notMem
  have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp_rw [he] at eq
  rw [← eq]
  exact ENNReal.ofReal_ne_top

private theorem many_cuts (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, (Icc (-((D:ℤ)*m)) ((D:ℤ)*m)).card ≤ m^2 := by
  filter_upwards [eventually_ge_atTop (2*D+1)] with m hm
  rw [Int.card_Icc, sq]
  have h := Nat.mul_le_mul_right m hm
  rw [add_mul, one_mul, mul_assoc] at h
  omega

private theorem local_uniform {q ρ : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (C k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, 8 ≤ ρ * ((t/k:ℕ):ℝ) ∧
      ∀ i : ℤ, |i| ≤ (C:ℤ)*t → ω ∉ localBad q ρ (t/k) i := by
  let D := C*(2*k)
  have hg := ae_avoid_eventually (local_limit 2 2 hq hu hp hp' (many_cuts D))
  have tend : Tendsto (fun t : ℕ => t/k) atTop atTop := by
    rw [tendsto_atTop]
    exact fun b => (eventually_ge_atTop (b*k)).mono fun _ h => (Nat.le_div_iff_mul_le hk).mpr h
  filter_upwards [hg] with ω h
  filter_upwards [tend.eventually h, tend.eventually (eventually_ge_atTop 1),
    tend.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (8/ρ)))]
    with t ht h1 h2
  refine ⟨(div_le_iff₀' hp).mp h2,fun i hi he => ht ?_⟩
  have e : t ≤ 2*k*(t/k) := by
    have e₁ := Nat.lt_mul_div_succ t hk
    have e₂ := Nat.mul_le_mul_left k h1
    rw [Nat.mul_add, Nat.mul_one] at e₁
    rw [Nat.mul_one] at e₂
    rw [Nat.mul_assoc, two_mul]
    omega
  have f : C*t ≤ D*(t/k) := by unfold D; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ e
  have g : |i| ≤ (D:ℤ)*(↑(t/k):ℤ) := hi.trans (by exact_mod_cast f)
  exact Set.mem_iUnion₂.mpr ⟨i,mem_Icc.mpr (abs_le.mp g),he⟩

/-- All maximal decreasing runs meeting a linear window in the initial
row have sublinear length, simultaneously in the window. -/
theorem short_first (C k : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ i l r : ℤ, |i| ≤ (C:ℤ)*t →
      LineRun ((sample 0 ω).x 0) l r → l ≤ i → i ≤ r → (k:ℤ)*(r-l) ≤ (t:ℤ) := by
  by_cases hk : k = 0
  · simp [hk]
  have hp : 0 < k := Nat.pos_of_ne_zero hk
  filter_upwards [sample_start 0, local_uniform (le_refl (0:ℝ)) zero_lt_one
    (show (0:ℝ)<1 by norm_num) le_rfl C k hp] with ω h0 h
  filter_upwards [h] with t ht
  intro i l r hi hr hl hu
  rw [h0] at hr
  let n := halfBlock 1 (t/k)
  have h₁ : ω ∉ noRise i n := fun e => ht.2 _ hi (Or.inr (Or.inl e))
  have h₂ : ω ∉ noRise (i-2*n) n := fun e => ht.2 _ hi (Or.inr (Or.inr e))
  obtain ⟨a,ha,ha',ea⟩ := of_not_not h₁
  obtain ⟨b,hb,hb',eb⟩ := of_not_not h₂
  have hleft : b < l := by
    by_contra hn
    exact not_lt_of_ge eb.le (hr.dec _ (by omega) (by omega))
  have hright : r ≤ a := by
    by_contra hn
    exact not_lt_of_ge ea.le (hr.dec _ (by omega) (by omega))
  have hn : 4 * (n:ℤ) ≤ (↑(t/k):ℤ) := by
    have h' : 4 * (n:ℝ) ≤ ((t/k:ℕ):ℝ) := by
      unfold n halfBlock
      linarith only [Nat.floor_le (show 0 ≤ 1 * ((t/k:ℕ):ℝ)/4 by positivity)]
    exact_mod_cast h'
  exact (mul_le_mul_of_nonneg_left (show r-l ≤ (↑(t/k):ℤ) by omega)
    (by positivity : 0 ≤ (k:ℤ))).trans (by exact_mod_cast Nat.mul_div_le t k)

private theorem count_bound {q ρ : ℝ} (hu : q < 1/2) (hp : ρ ≤ 1) (t k : ℕ)
    (hr : ρ ≤ 1/k) :
    (q+ρ)*((t/k + t : ℕ):ℝ) ≤ (q+3/k)*t := by
  rw [Nat.cast_add, mul_add]
  have h₁ := mul_le_mul_of_nonneg_right (show q+ρ ≤ 2 by linarith)
    (Nat.cast_nonneg (α:=ℝ) (t/k))
  have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) t)
  have h₃ : ((t/k:ℕ):ℝ) ≤ (t:ℝ)/k := Nat.cast_div_le
  have h₄ : 3/(k:ℝ) * t = ((1/(k:ℝ))*t) + 2*((t:ℝ)/k) := by ring
  linarith only [h₁,h₂,h₃,h₄]

theorem uniform_cut (q : ℝ) (hq : 0 < q) (hq' : q < 1/2) (C k : ℕ) (hk : 0 < k) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ i ∈ Finset.Icc (-((C:ℤ)*t)) ((C:ℤ)*t),
      (sample q ω).GoodCut (t/k) i ∧
      (((sample q ω).lowCount 0 i (i + t + ↑(t/k))) : ℝ) ≤ (q + 3/k) * t := by
  let ρ := min (1/(k:ℝ)) ((1/2-q)/2)
  have hp : 0 < ρ := lt_min (by positivity) (by linarith)
  have hr : ρ ≤ 1/k := min_le_left _ _
  have hs : q+2*ρ ≤ 1/2 := by
    linarith only [show ρ ≤ (1/2-q)/2 from min_le_right _ _]
  have hp' : ρ ≤ 1 := by linarith
  filter_upwards [sample_start q,local_uniform hq.le (by linarith) hp hp' (C+2) k hk]
    with ω h0 h
  filter_upwards [h] with t ht
  intro i hi
  obtain ⟨il,iu⟩ := mem_Icc.mp hi
  have le := Nat.div_le_self t k
  have e : ((↑(C+2:ℕ):ℤ)*t) = (C:ℤ)*t + 2*t := by push_cast; ring
  have h₁ := ht.2 i (by rw [abs_le,e]; omega)
  refine ⟨(Deviation.good_cut hp hp' hs ht.1 h₁ _ h0 le_rfl).1, ?_⟩
  let j := i + t + (↑(t/k) : ℤ)
  have nonneg : (0:ℤ) ≤ ↑(t/k) := by positivity
  have h₂ := ht.2 j (by rw [abs_le,e]; unfold j; omega)
  have hd : ω ∉ driftFailure q ρ j (t/k) := fun h => h₂ (Or.inl h)
  have hu : hits (Set.Iic q) (Ioc (j-((t/k+t:ℕ):ℤ)) j) ω <
      (q+ρ)*((t/k+t:ℕ):ℝ) := lt_of_not_ge (fun p => hd (Set.mem_iUnion.mpr ⟨t,p⟩))
  rw [show j-((t/k+t:ℕ):ℤ)=i by unfold j; omega, hits_eq_card] at hu
  rw [ThresholdLine.lowCount,h0]
  exact hu.le.trans (count_bound hq' hp' _ _ hr)

end PopStack.IID
end
end
