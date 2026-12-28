module

public import Reversals.Basic

/-! # Self-delimiting natural numbers -/
@[expose] public section
namespace Reversals

def encNat (k : ℕ) : List Bool :=
  if h : k = 0 then [false]
  else true :: decide (k % 2 = 1) :: encNat (k / 2)
termination_by k
decreasing_by omega

theorem encNat_length (k : ℕ) : (encNat k).length ≤ 2*k.log2+3 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [encNat]
    split
    · simp
    · rename_i h
      have hi := ih (k / 2) (by omega)
      simp only [List.length_cons]
      by_cases hk : k = 1
      · subst k
        norm_num [show encNat 0 = [false] by rw [encNat]; simp]
      have hj : 1 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide) h).2 (by simp; omega)
      rw [Nat.log2_eq_log_two, Nat.log_div_base] at hi
      rw [Nat.log2_eq_log_two]
      omega

theorem encNat_inj {i j : ℕ} {a b : List Bool}
    (h : encNat i ++ a = encNat j ++ b) : i = j ∧ a = b := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind i ih =>
    conv at h => lhs; lhs; rw [encNat]
    conv at h => rhs; lhs; rw [encNat]
    split at h <;> split at h <;> simp at h
    · exact ⟨by omega,h⟩
    · obtain ⟨h₁,h₂⟩ := h
      obtain ⟨he,hb⟩ := ih (i/2) (by omega) h₂
      exact ⟨by omega,hb⟩

end Reversals
end
