module

public import Reversals.Fixed
public import Reversals.ProjectTail

/-!
# Sorting by length-weighted reversals for all exponents

The numerical comparison constants are intentionally loose. They do not
depend on n or a. The set of good inputs is chosen before the exponent.
-/
@[expose] public section
namespace Reversals

/-- Theorem 1. The worst case, uniform mean, and simultaneous typical cost. -/
theorem main_theorem :
    (∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 ≤ a →
      scale n a / 10000000000 ≤ mean a n ∧ mean a n ≤ worst a n ∧
      worst a n ≤ 100000 * scale n a) ∧
    (∀ n : ℕ, 122880 ≤ n → ∃ G : Finset (List ℕ), G ⊆ words (List.range n) ∧
      (words (List.range n) \ G).card * 2^(n/3840) ≤ (words (List.range n)).card ∧
      ∀ x ∈ G, ∀ a : ℝ, 0 ≤ a →
        scale n a / 10000000000 ≤ optimal a n x ∧ optimal a n x ≤ 100000 * scale n a) := by
  constructor
  · exact fun _ hn _ ha => ⟨uniform_lower hn ha, mean_le_worst _ _, uniform_upper hn ha⟩
  intro n hn
  have h2 : 2 ≤ n := by omega
  obtain ⟨G, hG, htail, hgood⟩ := typical_projection_large coding_lemma Dyad.logBound hn
  refine ⟨G,hG,htail,?_⟩
  intro x hx a ha
  have hw := hG hx
  obtain ⟨ls,hp,hopt⟩ := (optimal_spec ha hw).1
  obtain ⟨hl,hproj⟩ := hgood x hx ls hp
  exact ⟨(pointwise_lower h2 ha hp hl hproj).trans_eq hopt,
    le_trans ((worst_spec a n).2 ⟨x,hw,rfl⟩) (uniform_upper h2 ha)⟩

end Reversals
end
