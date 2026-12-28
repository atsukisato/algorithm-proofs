module

public import PopStack.Main

/-! # Consequences of the mean limit on the finite probability spaces -/

@[expose] public section
namespace PopStack
open Filter Topology Finset
open scoped Classical

private theorem relative_error {n : ℕ} (hn : 0 < n) (π : Perms n) :
    |(passes π : ℝ)/n-1| = 1 - (passes π : ℝ)/n := by
  rw [abs_of_nonpos, neg_sub]
  apply sub_nonpos.mpr
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (passes_le π).trans (Nat.sub_le n 1)

private theorem mean_error {n : ℕ} (hn : 0 < n) :
    (∑ π : Perms n, |(passes π : ℝ)/n-1|) / Fintype.card (Perms n) =
       1-normalizedMean n := by
  have hp : 0 < Fintype.card (Perms n) := Fintype.card_pos
  simp_rw [relative_error hn, div_eq_mul_inv]
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul,
    normalizedMean, Nat.cast_sum]
  field_simp

theorem lp_of_mean (h : Tendsto normalizedMean atTop (𝓝 1)) (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ => (∑ π : Perms n, |(passes π : ℝ)/n-1| ^ p) /
      Fintype.card (Perms n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => 1 - normalizedMean n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => div_nonneg (sum_nonneg fun _ _ =>
      Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mean_error hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro π _
  apply Real.rpow_le_self_of_le_one (abs_nonneg _) _ hp
  rw [relative_error hn]
  exact sub_le_self _ (by positivity)

theorem in_probability_of_mean (h : Tendsto normalizedMean atTop (𝓝 1))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n : ℕ =>
      ((univ.filter fun π : Perms n => ε ≤ |(passes π : ℝ)/n-1|).card : ℝ) /
        Fintype.card (Perms n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (1 - normalizedMean n)/ε) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const ε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mean_error hn, le_div_iff₀ he, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun _ hi => (mem_filter.mp hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => abs_nonneg _))

end PopStack
end
