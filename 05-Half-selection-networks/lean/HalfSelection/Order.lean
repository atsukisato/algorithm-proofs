module

public import HalfSelection.Network
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Powerset

/-!
# A single circuit for all linear orders

The syntax of a circuit fixes every comparator and all wire bijections.
Its evaluation permutes the inputs and commutes with monotone maps. To
pass from the balanced Boolean guarantee to general keys, extend or
restrict each cut to a set containing exactly half the input positions.
-/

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

theorem cost_le (F : Circuit α β s) : F.cost ≤ s := by
  induction F with
  | relabel | cmp => exact le_rfl
  | seq _ _ ih ig | par _ _ ih ig => exact Nat.add_le_add ih ig
  | copies _ _ ih => exact Nat.mul_le_mul_left _ ih
  | weaken _ h ih => exact ih.trans h

variable (F : Circuit α β s) {τ σ : Type*} [LinearOrder τ] [LinearOrder σ]

/-- Even with ties, each input position supplies exactly one output position. -/
theorem permutes (x : α → τ) : ∃ e : β ≃ α, F.run τ x = x ∘ e := by
  induction F with
  | relabel e => exact ⟨e, rfl⟩
  | cmp =>
    rcases le_total (x false) (x true) with h | h
    · refine ⟨Equiv.refl _, ?_⟩
      funext i
      cases i <;> simp [run, min_eq_left h, max_eq_right h]
    · refine ⟨Equiv.swap false true, ?_⟩
      funext i
      cases i <;> simp [run, min_eq_right h, max_eq_left h]
  | seq G H ihG ihH =>
    obtain ⟨e, he⟩ := ihG x
    obtain ⟨f, hf⟩ := ihH (G.run τ x)
    refine ⟨f.trans e, ?_⟩
    rw [run, hf, he]
    rfl
  | par G H ihG ihH =>
    obtain ⟨e, he⟩ := ihG (x ∘ Sum.inl)
    obtain ⟨f, hf⟩ := ihH (x ∘ Sum.inr)
    refine ⟨e.sumCongr f, ?_⟩
    rw [run, he, hf]
    funext i
    cases i <;> rfl
  | copies G ι ih =>
    choose e he using fun i : ι => ih (fun a => x (i, a))
    refine ⟨Equiv.prodCongrRight e, ?_⟩
    funext p
    exact congrFun (he p.1) p.2
  | weaken G _ ih => exact ih x

/-- Increasing input keys cannot decrease any output key. -/
theorem mono : Monotone (F.run τ) := by
  induction F with
  | relabel e => exact fun _ _ h i => h (e i)
  | cmp =>
    intro x y h i
    cases i
    · exact min_le_min (h _) (h _)
    · exact max_le_max (h _) (h _)
  | seq G H ihG ihH => exact ihH.comp ihG
  | par G H ihG ihH =>
    intro x y h i
    cases i with
    | inl a => exact ihG (a := x ∘ Sum.inl) (b := y ∘ Sum.inl) (fun j => h (.inl j)) a
    | inr a => exact ihH (a := x ∘ Sum.inr) (b := y ∘ Sum.inr) (fun j => h (.inr j)) a
  | copies G ι ih =>
    exact fun x y h p => ih (a := fun a => x (p.1, a)) (b := fun a => y (p.1, a))
      (fun a => h (p.1, a)) p.2
  | weaken G _ ih => exact ih

/-- A monotone map, in particular a threshold test, can be applied before
the circuit or after it. -/
theorem map {g : τ → σ} (hg : Monotone g) (x : α → τ) :
    g ∘ F.run τ x = F.run σ (g ∘ x) := by
  induction F with
  | relabel e => rfl
  | cmp =>
    funext i
    cases i
    · exact hg.map_min
    · exact hg.map_max
  | seq G H ihG ihH => rw [run, ihH, ihG, run]
  | par G H ihG ihH =>
    funext i
    cases i with
    | inl a => exact congrFun (ihG (x ∘ Sum.inl)) a
    | inr a => exact congrFun (ihH (x ∘ Sum.inr)) a
  | copies G ι ih =>
    exact funext fun p => congrFun (ih (fun a => x (p.1, a))) p.2
  | weaken G _ ih => exact ih x

end Circuit

/-- Realize a Boolean network by a fixed circuit with the same cost bound. -/
theorem Net.realize [Fintype α] [Fintype β] {f : (α → Bool) → β → Bool}
    (h : Net s f) : ∃ F : Circuit α β s, F.run Bool = f := by
  induction h with
  | relabel e => exact ⟨.relabel e, rfl⟩
  | cmp =>
    refine ⟨.cmp, ?_⟩
    funext x i
    cases i <;> simp only [Circuit.run, HalfSelection.cmp] <;>
      cases x false <;> cases x true <;> decide
  | seq _ _ ihG ihH =>
    obtain ⟨G, rfl⟩ := ihG
    obtain ⟨H, rfl⟩ := ihH
    exact ⟨G.seq H, rfl⟩
  | par _ _ ihG ihH =>
    obtain ⟨G, rfl⟩ := ihG
    obtain ⟨H, rfl⟩ := ihH
    exact ⟨G.par H, rfl⟩
  | copies _ ι ih =>
    obtain ⟨G, rfl⟩ := ih
    exact ⟨G.copies ι, rfl⟩
  | weaken _ h ih =>
    obtain ⟨G, rfl⟩ := ih
    exact ⟨G.weaken h, rfl⟩

variable {n : ℕ}

open Finset

/-- Every Boolean input lies below or above a balanced input. -/
private theorem balance (x : Fin n ⊕ Fin n → Bool) :
    ∃ y : Fin n ⊕ Fin n → Bool, wt y = n ∧ (x ≤ y ∨ y ≤ x) := by
  let A := univ.filter fun i => x i = true
  let χ := fun (S : Finset (Fin n ⊕ Fin n)) i => decide (i ∈ S)
  have hw (S : Finset (Fin n ⊕ Fin n)) : wt (χ S) = S.card := by
    unfold wt
    congr 1
    ext i
    simp [χ]
  rcases le_total A.card n with h | h
  · obtain ⟨S, hS, hc⟩ := exists_superset_card_eq h (by simp)
    refine ⟨χ S, (hw S).trans hc, .inl ?_⟩
    exact fun i => Bool.le_iff_imp.mpr fun hi =>
      decide_eq_true (hS (mem_filter.mpr ⟨mem_univ _, hi⟩))
  · obtain ⟨S, hS, hc⟩ := exists_subset_card_eq h
    refine ⟨χ S, (hw S).trans hc, .inr ?_⟩
    exact fun i => Bool.le_iff_imp.mpr fun hi =>
      (mem_filter.mp (hS (of_decide_eq_true hi))).2

/-- Taking a cut at the right-hand key would detect any inversion. -/
theorem Circuit.selects (F : Circuit (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) s)
    (h : ∀ x, wt x = n → ∀ i,
      F.run Bool x (.inl i) = false ∧ F.run Bool x (.inr i) = true)
    (τ : Type*) [LinearOrder τ] (x : Fin n ⊕ Fin n → τ) (i j : Fin n) :
    F.run τ x (.inl i) ≤ F.run τ x (.inr j) := by
  by_contra! hinv
  let g := fun a : τ => decide (F.run τ x (.inr j) < a)
  have hg : Monotone g := fun _ _ hab => Bool.le_iff_imp.mpr fun ha =>
    decide_eq_true (lt_of_lt_of_le (of_decide_eq_true ha) hab)
  have hl : F.run Bool (g ∘ x) (.inl i) = true := by
    rw [← F.map hg, Function.comp_apply]
    exact decide_eq_true hinv
  have hr : F.run Bool (g ∘ x) (.inr j) = false := by
    rw [← F.map hg, Function.comp_apply]
    exact decide_eq_false (lt_irrefl _)
  obtain ⟨y, hy, hu | hd⟩ := balance (g ∘ x)
  · have he := Bool.le_iff_imp.mp (F.mono hu (.inl i)) hl
    rw [(h y hy i).1] at he
    contradiction
  · have he := Bool.le_iff_imp.mp (F.mono hd (.inr j)) (h y hy j).2
    rw [hr] at he
    contradiction

/-- The balanced Boolean condition at one size gives a single network
that separates the lower and upper halves for every linear order. -/
theorem Net.toCircuit {f : (Fin n ⊕ Fin n → Bool) → Fin n ⊕ Fin n → Bool}
    (hf : Net s f) (h : ∀ x, wt x = n → ∀ i,
      f x (.inl i) = false ∧ f x (.inr i) = true) :
    ∃ F : Circuit (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) s,
      ∀ (τ : Type*) [LinearOrder τ] (x : Fin n ⊕ Fin n → τ) (i j : Fin n),
        F.run τ x (.inl i) ≤ F.run τ x (.inr j) := by
  obtain ⟨F, rfl⟩ := hf.realize
  exact ⟨F, F.selects h⟩

/-- Lift a uniform Boolean size bound without changing its constant. -/
theorem ordered_of_boolean
    (h : ∃ C : ℕ, ∀ n : ℕ, ∃ f : (Fin n ⊕ Fin n → Bool) → Fin n ⊕ Fin n → Bool,
      Net ((2 * n) * (Nat.log 2 (2 * n) + C)) f ∧
        ∀ x, wt x = n → ∀ i, f x (.inl i) = false ∧ f x (.inr i) = true) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ F : Circuit (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)
      ((2 * n) * (Nat.log 2 (2 * n) + C)),
      ∀ (τ : Type*) [LinearOrder τ] (x : Fin n ⊕ Fin n → τ) (i j : Fin n),
        F.run τ x (.inl i) ≤ F.run τ x (.inr j) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, fun n => ?_⟩
  obtain ⟨f, hf, hsel⟩ := hc n
  exact hf.toCircuit hsel

end HalfSelection
