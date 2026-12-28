module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Bool.Basic

/-!
# Comparator networks on finite sets of wires

`Net s f` certifies that a fixed network implementing `f` uses at most
`s` comparators. Bijections of wires are free. In particular, circuits do
not have access to input-dependent permutations, copies of individual
wires, or spare constant inputs.
-/

@[expose] public section
namespace HalfSelection

variable {α β γ δ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι]

/-- Number of wires carrying a one. -/
def wt (x : α → Bool) : ℕ := (Finset.univ.filter (fun i => x i = true)).card

theorem wt_le (x : α → Bool) : wt x ≤ Fintype.card α :=
  Finset.card_filter_le _ _

theorem wt_eq_sum (x : α → Bool) : wt x = ∑ i, if x i then 1 else 0 := by
  simp [wt, ← Finset.sum_filter]

theorem wt_sum (x : α ⊕ β → Bool) : wt x = wt (x ∘ Sum.inl) + wt (x ∘ Sum.inr) := by
  simp only [wt_eq_sum, Fintype.sum_sum_type, Function.comp_apply]

theorem wt_prod (x : ι × α → Bool) : wt x = ∑ i, wt (fun a => x (i, a)) := by
  simp only [wt_eq_sum, Fintype.sum_prod_type]

theorem wt_not (x : α → Bool) : wt (fun i => !(x i)) + wt x = Fintype.card α := by
  rw [add_comm]
  simpa [wt] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = true)

theorem wt_relabel (e : β ≃ α) (x : α → Bool) : wt (x ∘ e) = wt x := by
  rw [wt_eq_sum, wt_eq_sum]
  exact e.sum_comp (fun i => if x i then 1 else (0 : ℕ))

/-- A two-wire comparator, with its lower output at `false`. -/
def cmp (x : Bool → Bool) : Bool → Bool
  | false => x false && x true
  | true => x false || x true

/-- Bounded-size networks. A parallel copy acts on its own bundle of wires. -/
inductive Net : {α β : Type} → [Fintype α] → [Fintype β] →
    ℕ → ((α → Bool) → β → Bool) → Prop where
  | relabel {α β : Type} [Fintype α] [Fintype β] (e : β ≃ α) : Net 0 (fun x : α → Bool => x ∘ e)
  | cmp : Net 1 HalfSelection.cmp
  | seq {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      {s t : ℕ} {f : (α → Bool) → β → Bool} {g : (β → Bool) → γ → Bool} :
      Net s f → Net t g → Net (s + t) (fun x => g (f x))
  | par {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      {s t : ℕ} {f : (α → Bool) → β → Bool} {g : (γ → Bool) → δ → Bool} :
      Net s f → Net t g →
      Net (s + t) (fun x : α ⊕ γ → Bool => Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr)))
  | copies {α β : Type} [Fintype α] [Fintype β] {s : ℕ} {f : (α → Bool) → β → Bool} :
      Net s f → (ι : Type) → [Fintype ι] →
      Net (Fintype.card ι * s) (fun (x : ι × α → Bool) (p : ι × β) => f (fun a => x (p.1, a)) p.2)
  | weaken {α β : Type} [Fintype α] [Fintype β] {s t : ℕ} {f : (α → Bool) → β → Bool} : Net s f → s ≤ t → Net t f

variable {s t : ℕ} {f : (α → Bool) → β → Bool}

theorem Net.id (α : Type) [Fintype α] : Net 0 (fun x : α → Bool => x) :=
  Net.relabel (Equiv.refl α)

theorem Net.wt_eq (hf : Net s f) (x : α → Bool) : wt (f x) = wt x := by
  induction hf with
  | relabel e => exact wt_relabel e x
  | cmp =>
    simp only [wt_eq_sum, Fintype.sum_bool, HalfSelection.cmp]
    rcases Bool.eq_false_or_eq_true (x false) with hf|hf <;> rcases Bool.eq_false_or_eq_true (x true) with ht|ht <;> simp [hf, ht]
  | seq _ _ ih ig => rw [ig, ih]
  | par _ _ ih ig =>
    rw [wt_sum, wt_sum x]
    exact congrArg₂ (· + ·) (ih (x ∘ Sum.inl)) (ig (x ∘ Sum.inr))
  | copies _ _ ih =>
    rw [wt_prod, wt_prod x]
    exact Finset.sum_congr rfl fun i _ => ih (fun a => x (i, a))
  | weaken _ _ ih => exact ih x

/-- Exchanging the low and high outputs of every comparator realizes
the Boolean dual at the same cost. -/
theorem Net.dual (hf : Net s f) : Net s (fun x i => !(f (fun j => !(x j)) i)) := by
  induction hf with
  | relabel e =>
    simpa [Function.comp_def] using Net.relabel e
  | cmp =>
    let flip : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    have h : (fun (x : Bool → Bool) i => !(HalfSelection.cmp (fun j => !(x j)) i)) =
        (fun x => HalfSelection.cmp x ∘ flip) := by
      funext x i
      cases i <;> simp [flip, HalfSelection.cmp]
    rw [h]
    exact Net.cmp.seq (Net.relabel flip)
  | seq _ _ ih ig =>
    simpa using ih.seq ig
  | @par α β γ δ _ _ _ _ s t f g _ _ ih ig =>
    have h : (fun (x : α ⊕ γ → Bool) (i : β ⊕ δ) =>
        !(Sum.elim (f ((fun j => !(x j)) ∘ Sum.inl)) (g ((fun j => !(x j)) ∘ Sum.inr)) i)) =
        (fun x => Sum.elim (fun a => !(f (fun j => !(x (.inl j))) a))
          (fun b => !(g (fun j => !(x (.inr j))) b))) := by
      funext x i
      cases i <;> rfl
    rw [h]
    exact ih.par ig
  | copies _ ι ih => exact ih.copies ι
  | weaken _ h ih => exact ih.weaken h

end HalfSelection
