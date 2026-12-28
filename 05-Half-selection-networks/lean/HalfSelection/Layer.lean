module

public import HalfSelection.NetworkExtra
public import HalfSelection.Shuffle

/-!
# Assembling one layer

Shuffle all inputs, apply one block network per complete block, and retain
the designated outputs in bundles. The other outputs and unused inputs are
routed to a separate group of wires by a fixed bijection.
-/

@[expose] public section
namespace HalfSelection

open Finset

/-- A bundle is counted just once, even if it contains several ones. -/
def hit {P D : ℕ} (x : Fin P × Fin D → Bool) : ℕ :=
  (univ.filter fun i => ∃ a, x (i, a) = true).card

/-- Complete an injection to a bijection by numbering the remaining wires. -/
theorem exists_pack {α β : Type} [Fintype α] [Fintype β] {n : ℕ}
    (u : α → β) (hu : Function.Injective u) (hn : n = Fintype.card β - Fintype.card α) :
    ∃ e : α ⊕ Fin n ≃ β, ∀ a, e (.inl a) = u a := by
  classical
  let γ := {y : β // y ∉ Set.range u}
  let e : α ⊕ γ ≃ β := ((Equiv.ofInjective u hu).sumCongr (Equiv.refl γ)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range u))
  have hc : Fintype.card γ = n := by
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  exact ⟨((Equiv.refl α).sumCongr (Fintype.equivFinOfCardEq hc).symm).trans e, fun _ => rfl⟩

/-- The same layer works for every input with at most `v` occupied old bundles. -/
theorem exists_layer {B D P R v u q j : ℕ}
    (bad : Finset (Fin B)) (cert : Finset (Finset (Fin B)))
    (f : (Fin B → Bool) → Fin B → Bool)
    (hf : Net (B * j) f) (hc : ∀ s ∈ cert, s.card = q)
    (hw : ∀ x i, i ∉ bad → f x i = true → ∃ s ∈ cert, ∀ a ∈ s, x a = true)
    (hsize : R * B ≤ P * D) (hv : v ≤ P)
    (h : (R.choose u : ℚ) * cert.card ^ u * P.choose v * ((v : ℚ) / P) ^ (q * u) < 1) :
    ∃ g : (Fin P × Fin D → Bool) →
        ((Fin R × Fin (B - bad.card)) ⊕ Fin (P * D - R * (B - bad.card))) → Bool,
      Net (P * D * j) g ∧ ∀ x, hit x ≤ v → hit (g x ∘ Sum.inl) < u := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin R × Fin B ↪ Fin P × Fin D) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize)
  obtain ⟨σ, hσ⟩ := exists_shuffle e cert hc hv h
  let w : Fin R × Fin B → Fin P × Fin D := fun p => σ (e p)
  have hinj : Function.Injective w := σ.injective.comp e.injective
  obtain ⟨g, hg, hgw, _⟩ := (hf.copies (Fin R)).onWires w hinj
  let good : Fin (B - bad.card) ≃ ↥(badᶜ) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_compl, Fintype.card_fin])).symm
  let keep := fun p : Fin R × Fin (B - bad.card) => w (p.1, (good p.2).1)
  have hkeep : Function.Injective keep := by
    rintro ⟨i, a⟩ ⟨l, b⟩ he
    obtain ⟨hil, hab⟩ := Prod.mk.inj (hinj he)
    exact Prod.ext hil (good.injective (Subtype.ext hab))
  obtain ⟨pack, hpack⟩ := exists_pack (n := P * D - R * (B - bad.card)) keep hkeep (by simp)
  have hcost : Fintype.card (Fin R) * (B * j) + 0 ≤ P * D * j := by
    rw [Fintype.card_fin, add_zero, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize
  refine ⟨_, (hg.seq (Net.relabel pack)).weaken hcost, ?_⟩
  intro x hx
  refine hσ (univ.filter fun i => ∃ a, x (i, a) = true) hx _ ?_
  intro i hi
  obtain ⟨a, ha⟩ := (mem_filter.mp hi).2
  change g x (pack (.inl (i, a))) = true at ha
  rw [hpack] at ha
  change g x (w (i, (good a).1)) = true at ha
  rw [hgw] at ha
  obtain ⟨s, hs, hsx⟩ := hw _ _ (mem_compl.mp (good a).property) ha
  refine ⟨s, hs, ?_⟩
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, (w (i, b)).2, hsx b hb⟩

end HalfSelection
