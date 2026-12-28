module

public import HalfSelection.Boolean
public import HalfSelection.Order

@[expose] public section
namespace HalfSelection

/-- Theorem 1. A fixed network separates the two halves for every linear
order. The bound concerns the actual number of comparators. -/
theorem main_theorem :
    ∃ C : ℕ, ∀ h : ℕ, ∃ (s : ℕ) (F : Circuit (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) s),
      F.cost ≤ 2*h * (Nat.log 2 (2*h) + C) ∧
      ∀ (τ : Type*) [LinearOrder τ] (x : Fin h ⊕ Fin h → τ),
        (∃ e : (Fin h ⊕ Fin h) ≃ (Fin h ⊕ Fin h), F.run τ x = x ∘ e) ∧
        ∀ i j : Fin h, F.run τ x (.inl i) ≤ F.run τ x (.inr j) := by
  obtain ⟨C, hc⟩ := ordered_of_boolean boolean_half
  refine ⟨C, fun h => ?_⟩
  obtain ⟨F,hF⟩ := hc h
  exact ⟨_, F, F.cost_le, fun τ _ x => ⟨F.permutes x, hF τ x⟩⟩

end HalfSelection
