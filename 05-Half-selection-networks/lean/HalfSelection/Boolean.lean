module

public import HalfSelection.Compaction

/-! Assemble the balanced Boolean case, with a single absolute constant. -/

@[expose] public section
namespace HalfSelection

theorem boolean_half :
    ∃ C : ℕ, ∀ h : ℕ, ∃ f : (Fin h ⊕ Fin h → Bool) → (Fin h ⊕ Fin h) → Bool,
      Net (2*h * (Nat.log 2 (2*h) + C)) f ∧
      ∀ x, wt x = h → ∀ i, f x (.inl i) = false ∧ f x (.inr i) = true := by
  have build (t : ℕ) (ht : 1024 ≤ t) := compaction t ht
  have go (t : ℕ) (ht : 1024 ≤ t) :=
    finish (by positivity) (build t ht) (exists_matchings _ (by positivity))
  exact go 1024 le_rfl

end HalfSelection
