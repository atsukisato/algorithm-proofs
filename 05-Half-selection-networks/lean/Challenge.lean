module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Bool.Basic

/-! Independent statement of Theorem 1 for Comparator.
The placeholder specifies the target. No solution file imports this module. -/

@[expose] public section
namespace HalfSelection

/-- A circuit from wires `α` to wires `β` with at most `s` comparators.
Neither the keys nor their order occur in the syntax. -/
inductive Circuit : Type → Type → ℕ → Type 1 where
  | relabel {α β : Type} (e : β ≃ α) : Circuit α β 0
  | cmp : Circuit Bool Bool 1
  | seq {α β γ : Type} {s t : ℕ} :
      Circuit α β s → Circuit β γ t → Circuit α γ (s + t)
  | par {α β γ δ : Type} {s t : ℕ} :
      Circuit α β s → Circuit γ δ t → Circuit (α ⊕ γ) (β ⊕ δ) (s + t)
  | copies {α β : Type} {s : ℕ} :
      Circuit α β s → (ι : Type) → [Fintype ι] → Circuit (ι × α) (ι × β) (Fintype.card ι * s)
  | weaken {α β : Type} {s t : ℕ} : Circuit α β s → s ≤ t → Circuit α β t

variable {α β : Type} {s : ℕ}

namespace Circuit

/-- The two output positions of a comparator receive the minimum and maximum. -/
def run {α β : Type} {s : ℕ} (F : Circuit α β s) (τ : Type*) [LinearOrder τ] (x : α → τ) : β → τ :=
  match F with
  | .relabel e => x ∘ e
  | .cmp => fun b => if b then max (x false) (x true) else min (x false) (x true)
  | .seq G H => run H τ (run G τ x)
  | .par G H => Sum.elim (run G τ (x ∘ Sum.inl)) (run H τ (x ∘ Sum.inr))
  | @Circuit.copies _ _ _ G _ _ => fun p => run G τ (fun a => x (p.1, a)) p.2
  | .weaken G _ => run G τ x

/-- Actual comparator count. Weakening the budget changes no gates. -/
def cost {α β : Type} {s : ℕ} (F : Circuit α β s) : ℕ :=
  match F with
  | .relabel _ => 0
  | .cmp => 1
  | .seq G H => G.cost + H.cost
  | .par G H => G.cost + H.cost
  | @Circuit.copies _ _ _ G ι _ => Fintype.card ι * G.cost
  | .weaken G _ => G.cost

end Circuit


/-- Theorem 1. A fixed network separates the two halves for every linear
order. The bound concerns the actual number of comparators. -/
theorem main_theorem :
    ∃ C : ℕ, ∀ h : ℕ, ∃ (s : ℕ) (F : Circuit (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) s),
      F.cost ≤ 2*h * (Nat.log 2 (2*h) + C) ∧
      ∀ (τ : Type*) [LinearOrder τ] (x : Fin h ⊕ Fin h → τ),
        (∃ e : (Fin h ⊕ Fin h) ≃ (Fin h ⊕ Fin h), F.run τ x = x ∘ e) ∧
        ∀ i j : Fin h, F.run τ x (.inl i) ≤ F.run τ x (.inr j) := by
  sorry

end HalfSelection
