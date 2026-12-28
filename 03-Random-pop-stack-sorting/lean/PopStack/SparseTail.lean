module

public import PopStack.Tails
public import PopStack.Mean
public import PopStack.Concentration
public import PopStack.Oscillation

/-! # From sparse expected local counts to exponential probability bounds -/
@[expose] public section
namespace PopStack
open Finset Filter
open scoped Classical

private theorem local_tail_uniform
    (h : SparseScores localCount) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ localFraction n r η ≤ Real.exp (-c*n) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / η)
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : (0:ℝ)<4/η).trans hk)
  obtain ⟨R, hR⟩ := h k hk'
  obtain ⟨B, hB₀, hswap⟩ := score_swap R
  obtain ⟨c, hc, ht⟩ := Shuffle.tail η B hη (by positivity)
  refine ⟨R, c, hc, ?_⟩
  filter_upwards [hR] with n hn
  obtain ⟨r, hr, hr', hsum⟩ := hn
  refine ⟨r, hr, hr', ht n (fun π => localCount π r) ?_ ?_⟩
  · intro π a b
    have h₁ := hswap n r hr hr' π a b
    have h₂ := hswap n r hr hr' ((Equiv.swap a b).trans π) a b
    have he : (Equiv.swap a b).trans ((Equiv.swap a b).trans π) = π :=
      Equiv.ext (by intro i; simp)
    rw [he] at h₂
    change |(localCount ((Equiv.swap a b).trans π) r : ℝ) - localCount π r| ≤ B
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add, add_comm]
      exact_mod_cast h₁
    · rw [sub_le_iff_le_add, add_comm]
      exact_mod_cast h₂
  · rw [← Nat.cast_sum]
    have hs := Nat.cast_le (α := ℝ) |>.mpr hsum
    rw [Nat.cast_mul, Nat.cast_mul] at hs
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < k)
    refine hs.trans ?_
    have he := (div_lt_iff₀ hη).mp hk
    linarith only [mul_le_mul_of_nonneg_right he.le
      (by positivity : 0 ≤ (Fintype.card (Perms n) : ℝ)*n)]

/-- The reference row may vary with n in a fixed finite range. -/
theorem upper_tail_of_sparse
    (htail : SparseScores localCount) (ε : ℝ) (hε : 0 < ε) (h : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, fastFraction n ε ≤ Real.exp (-c*n) := by
  let η := ε/8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, c, hc, hloc⟩ := local_tail_uniform htail η hη
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd, hsum⟩ := three_exponentials (η/4*(η/4)) (η/4*Real.log 2) c
    (by positivity) (by positivity) hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [hloc, hsum, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (((R : ℝ) + 4) / η))] with n h₁ h₂ hn
  obtain ⟨r, hr, hr', h₁⟩ := h₁
  have hnr := (div_lt_iff₀' hη).mp hn
  have h₃ := fast_upper ε η h hη (by unfold η; linarith) r n hr (by linarith [Nat.cast_le (α := ℝ) |>.mpr hr'])
    (by linarith [Nat.cast_nonneg (α := ℝ) R])
  exact h₃.trans ((add_le_add_right h₁ _).trans h₂)

end PopStack
end
