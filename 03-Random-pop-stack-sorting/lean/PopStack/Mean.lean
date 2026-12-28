module

public import PopStack.Averaging
public import PopStack.RecordsFinite
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # A finite criterion for Defant's limit

The time bound R may depend on the desired accuracy. The choice of
the row in [1,R] may even depend on the size, but not on the input. -/
@[expose] public section
namespace PopStack
open Filter Topology Finset

/-- Uniform expectation of the number of passes, divided by n. -/
noncomputable def normalizedMean (n : ℕ) : ℝ :=
  (∑ π : Perms n, passes π : ℕ) / ((Fintype.card (Perms n) : ℝ) * n)

def SparseScores (V : {n : ℕ} → Perms n → ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ c * (∑ π : Perms n, V π r) ≤ Fintype.card (Perms n) * n

theorem gaps_of_local (h : SparseScores localCount) : SparseScores gapCount := by
  intro c hc
  obtain ⟨R, hR⟩ := h c hc
  refine ⟨R, ?_⟩
  filter_upwards [hR] with n hn
  obtain ⟨r, hr, hs, hV⟩ := hn
  exact ⟨r, hr, hs, (Nat.mul_le_mul_left c
    (Finset.sum_le_sum (fun π _ => gapCount_le_local π r))).trans hV⟩

theorem total_bound (n r c : ℕ) (hr : 1 ≤ r) (hn : 2 * (c + 1) < n) :
    c * (Fintype.card (Perms n) * n) ≤
      2 * (n * Fintype.card (Perms n)) +
        c * (Fintype.card (Perms n) * (1 + 2*(c+1) + 2*r) +
          (∑ π : Perms n, passes π) + (∑ π : Perms n, gapCount π r)) :=
  average_bound r c hn passes (fun π => gapCount π r) (fun π => finite_prefix π r hr)

theorem normalizedMean_le (n : ℕ) (hn : 0 < n) : normalizedMean n ≤ 1 := by
  have hp : 0 < Fintype.card (Perms n) := Fintype.card_pos
  apply (div_le_iff₀ (by positivity : 0 < (Fintype.card (Perms n) : ℝ) * n)).mpr
  rw [one_mul]
  have h := sum_le_card_nsmul univ (fun π : Perms n => passes π) n
    (fun π _ => (passes_le π).trans (Nat.sub_le n 1))
  simp only [card_univ, nsmul_eq_mul, Nat.cast_id] at h
  exact_mod_cast h

/-- An error at most 4/c once both finite size thresholds hold. -/
theorem normalizedMean_lower (n r c : ℕ) (hc : 0 < c) (hr : 1 ≤ r)
    (hn : 2 * (c+1) < n) (hn' : c * (1 + 2*(c+1) + 2*r) ≤ n)
    (hV : c * (∑ π : Perms n, gapCount π r) ≤ Fintype.card (Perms n) * n) :
    1 - 4 / (c : ℝ) ≤ normalizedMean n := by
  have h : c * (Fintype.card (Perms n) * n) ≤
      4 * (Fintype.card (Perms n) * n) + c * (∑ π : Perms n, passes π) := by
    linarith only [total_bound n r c hr hn, hV, Nat.mul_le_mul_left (Fintype.card (Perms n)) hn']
  have hp : 0 < Fintype.card (Perms n) := Fintype.card_pos
  have hn₀ : 0 < n := by omega
  have h' : (c : ℝ) * (Fintype.card (Perms n) * (n:ℝ)) ≤
      4 * (Fintype.card (Perms n) * (n:ℝ)) + c * ((∑ π : Perms n, passes π : ℕ) : ℝ) := by
    exact_mod_cast h
  unfold normalizedMean
  field_simp
  linarith only [h']

theorem limit_of_gaps (h : SparseScores gapCount) :
    Tendsto normalizedMean atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro x hx
    obtain ⟨c, hc⟩ := exists_nat_gt (4 / (1-x))
    have hc₀ : 0 < c := Nat.cast_pos (α := ℝ) |>.mp
      ((div_pos (by norm_num) (by linarith : 0 < 1-x)).trans hc)
    have hcx : x < 1 - 4 / (c:ℝ) := by
      rw [lt_sub_comm, div_lt_iff₀ (by positivity : 0 < (c:ℝ))]
      linarith [(div_lt_iff₀ (by linarith : 0 < 1-x)).mp hc]
    obtain ⟨R, hR⟩ := h c hc₀
    filter_upwards [hR, eventually_gt_atTop (2*(c+1)),
        eventually_ge_atTop (c*(1+2*(c+1)+2*R))] with n hn h₁ h₂
    obtain ⟨r, hr, hr', hV⟩ := hn
    exact hcx.trans_le (normalizedMean_lower n r c hc₀ hr h₁
      ((Nat.mul_le_mul_left c (by omega)).trans h₂) hV)
  · intro x hx
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact lt_of_le_of_lt (normalizedMean_le n hn) hx

theorem limit_of_local (h : SparseScores localCount) :
    Tendsto normalizedMean atTop (𝓝 1) :=
  limit_of_gaps (gaps_of_local h)
end PopStack
end
