module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Selecting a deletion block

With finite limiting budget, dividing the number of deletions into k
blocks loses at most k-1 deletions. With unbounded budget, a single
block can meet any prescribed finite target and still have size o(n).
-/

namespace AMQ

open Filter Topology Real

/-- Normalized deletion budget in nats per unit capacity. -/
noncomputable def budget (n D : ℕ) (ε : ℝ) : ℝ := D * log (1/ε) / n

variable {ι : Type*} {l : Filter ι} {n D : ι → ℕ} {ε : ι → ℝ}

private theorem log_scale (he : Tendsto ε l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < ε i) :
    Tendsto (fun i => log (1/ε i)) l atTop := by
  have h : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩
  simpa only [Function.comp_def, one_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- Rounding the block size down is negligible when the number of
deletions tends to infinity and the normalized budget stays bounded. -/
theorem growing_scale {B : ℝ} (hn : Tendsto n l atTop)
    (he : Tendsto ε l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < ε i)
    (hb : Tendsto (fun i => budget (n i) (D i) (ε i)) l (𝓝 B))
    (hd : Tendsto D l atTop) {k : ℕ} (hk : 0 < k) :
    ∃ d : ι → ℕ, Tendsto (fun i => budget (n i) (d i) (ε i)) l (𝓝 (B/k)) ∧
      ∀ T : ℕ, ∀ᶠ i in l, 0 < d i ∧ k * d i ≤ D i ∧ T * d i ≤ n i := by
  have hℓ := log_scale he hp
  have hd' : Tendsto (fun i => (D i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have hrem : Tendsto (fun i => ((D i % k):ℝ)/D i) l (𝓝 0) := by
    exact squeeze_zero (fun i => by positivity)
      (fun i => div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_lt (D i) hk).le) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop hd')
  have hratio : Tendsto (fun i => (D i:ℝ)/n i) l (𝓝 0) := by
    refine (hb.div_atTop hℓ).congr' ?_
    filter_upwards [hℓ.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < log (1/ε i) at hi
    rw [budget, div_right_comm, mul_div_cancel_right₀ _ hi.ne']
  refine ⟨fun i => D i / k, ?_, ?_⟩
  · have h := (((tendsto_const_nhds (x := (1:ℝ))).sub hrem).mul hb).div_const (k:ℝ)
    simp only [sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [hd'.eventually (eventually_gt_atTop 0)] with i hi
    change (0:ℝ) < D i at hi
    have mid : (1 - ((D i % k):ℝ)/D i)*D i = (k:ℝ)*(D i / k : ℕ) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hi.ne', sub_eq_iff_eq_add]
      exact_mod_cast (Nat.div_add_mod (D i) k).symm
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [budget, budget, ← mul_div_assoc, ← mul_assoc, mid,
      div_right_comm, mul_assoc, mul_div_cancel_left₀ _ hk'.ne']
  · intro T
    have hT := (tendsto_const_nhds (x := (T:ℝ))).mul hratio
    rw [mul_zero] at hT
    filter_upwards [hd.eventually (eventually_ge_atTop k),
      hn.eventually (eventually_gt_atTop 0), hT.eventually_lt_const zero_lt_one] with i hi hn' ht
    refine ⟨Nat.div_pos hi hk, Nat.mul_div_le _ _, le_trans
      (Nat.mul_le_mul_left T (Nat.div_le_self _ _)) ?_⟩
    rw [← mul_div_assoc, div_lt_one (by exact_mod_cast hn')] at ht
    exact_mod_cast ht.le

/-- For unbounded normalized budgets the rounded-up target fits in the
available deletion count. The extra one key does not affect sparsity. -/
theorem large_scale (hn : Tendsto n l atTop)
    (he : Tendsto ε l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < ε i)
    (hb : Tendsto (fun i => budget (n i) (D i) (ε i)) l atTop)
    {M : ℝ} (hM : 0 < M) :
    ∃ d : ι → ℕ, ∀ T : ℕ, ∀ᶠ i in l,
      0 < d i ∧ d i ≤ D i ∧ T * d i ≤ n i ∧ M ≤ budget (n i) (d i) (ε i) := by
  have hℓ := log_scale he hp
  refine ⟨fun i => ⌈M*n i/log (1/ε i)⌉₊, fun T => ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    hn.eventually (eventually_ge_atTop (2*T)), hℓ.eventually (eventually_gt_atTop 0),
    hℓ.eventually (eventually_ge_atTop (2*T*M)), hb.eventually (eventually_ge_atTop M)]
    with i h₀ h₁ h₂ h₃ h₄
  have hn' : (0:ℝ) < n i := by exact_mod_cast h₀
  have ht : 2*(T:ℝ) ≤ n i := by exact_mod_cast h₁
  change 0 < log (1/ε i) at h₂
  have hx : 0 < M*n i/log (1/ε i) := by positivity
  refine ⟨Nat.ceil_pos.mpr hx, ?_, ?_, ?_⟩
  · rw [Nat.ceil_le, div_le_iff₀ h₂]
    exact (le_div_iff₀ hn').mp h₄
  · have hhalf : (T:ℝ)*(M*n i/log (1/ε i)) ≤ n i / (2:ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ h₂]
      linarith only [mul_le_mul_of_nonneg_left h₃ hn'.le]
    have hceil := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hx.le).le
      (Nat.cast_nonneg (α := ℝ) T)
    have he' : (T:ℝ)*⌈M*n i/log (1/ε i)⌉₊ ≤ n i := by
      rw [mul_add, mul_one] at hceil
      linarith only [hceil, hhalf, ht]
    exact_mod_cast he'
  · rw [budget, le_div_iff₀ hn', ← div_le_iff₀ h₂]
    exact Nat.le_ceil _

end AMQ
