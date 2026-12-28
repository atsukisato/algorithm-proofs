module
public import PopStack.SparseTail
public import PopStack.Pivots

/-! # The finite theorems for deterministic pop-stack sorting -/
@[expose] public section
namespace PopStack
open Filter Topology Finset
open scoped Classical

/-- Deterministic deadline and lower bound on the probability of a fractional saving. -/
theorem finite_bounds :
    (∀ n, ∀ π : Equiv.Perm (Fin n),
      IsLeast {t : ℕ | row (input π) t = List.range n} (passes π) ∧ passes π ≤ n-1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε) := by
  refine ⟨fun n π => ⟨⟨passes_spec π, ?_⟩, passes_le π⟩, lower_tail⟩
  intro t ht
  exact passes_min π ht

/-- The finite pivot criterion. The input is a one-row expectation estimate
as n tends to infinity first, then r. It requires no concentration hypothesis. -/
theorem pivot_criterion (hp : SparsePivots) :
    Tendsto normalizedMean atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε ∧
        fastFraction n ε ≤ Real.exp (-c*n)) := by
  have h := sparse_of_pivots hp
  refine ⟨limit_of_local h, ?_⟩
  intro ε he hu
  obtain ⟨C,hC,hl⟩ := lower_tail ε he hu
  obtain ⟨c,hc,hr⟩ := upper_tail_of_sparse h ε he hu
  exact ⟨c,C,hc,hC,hl.and hr⟩

end PopStack
end
