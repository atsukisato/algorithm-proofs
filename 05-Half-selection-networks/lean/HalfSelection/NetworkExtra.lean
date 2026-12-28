module

public import HalfSelection.Network
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.EquivFin

/-!
# Networks from bipartite graphs

Compare each edge once in a fixed order. Left wires can only decrease,
and right wires can only increase. Thus all compared inequalities hold
simultaneously at the end of the network.
-/

@[expose] public section
namespace HalfSelection

variable {α β : Type} [Fintype α] [Fintype β] {s : ℕ}

/-- A network may act on an injected set of wires, leaving its complement intact. -/
theorem Net.onWires {f : (α → Bool) → α → Bool} (hf : Net s f)
    (u : α → β) (hu : Function.Injective u) :
    ∃ g : (β → Bool) → β → Bool, Net s g ∧
      (∀ x i, g x (u i) = f (x ∘ u) i) ∧
      (∀ x j, j ∉ Set.range u → g x j = x j) := by
  classical
  let γ := {y : β // y ∉ Set.range u}
  let e : α ⊕ γ ≃ β := ((Equiv.ofInjective u hu).sumCongr (Equiv.refl γ)).trans
    (Equiv.sumCompl (fun b => b ∈ Set.range u))
  have h := ((Net.relabel e).seq (hf.par (Net.id γ))).seq (Net.relabel e.symm)
  refine ⟨_, h.weaken (by simp), ?_, ?_⟩
  · intro x i
    change Sum.elim (f (x ∘ u)) (fun z : γ => x z.1) (e.symm (e (Sum.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro x j hj
    change Sum.elim (f (x ∘ u)) (fun z : γ => x z.1) (e.symm (e (Sum.inr ⟨j, hj⟩))) = _
    rw [e.symm_apply_apply]
    rfl

private theorem exists_edge (i : α) (j : β) :
    ∃ f : (α ⊕ β → Bool) → α ⊕ β → Bool, Net 1 f ∧
      (∀ x a, f x (.inl a) ≤ x (.inl a)) ∧
      (∀ x b, x (.inr b) ≤ f x (.inr b)) ∧
      (∀ x, f x (.inl i) ≤ f x (.inr j)) := by
  let u : Bool → α ⊕ β := fun b => if b then .inr j else .inl i
  have hu : Function.Injective u := by
    intro a b h
    cases a <;> cases b <;> simp_all [u]
  obtain ⟨f, hf, hit, miss⟩ := Net.cmp.onWires u hu
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro x a
    by_cases ha : a = i
    · subst a
      rw [show f x (.inl i) = cmp (x ∘ u) false from hit x false]
      exact Bool.and_le_left _ _
    · rw [miss x (.inl a) (by rintro ⟨b, hb⟩; cases b <;> simp_all [u])]
  · intro x b
    by_cases hb : b = j
    · subst b
      rw [show f x (.inr j) = cmp (x ∘ u) true from hit x true]
      simp [cmp, u, Bool.le_iff_imp]
      exact Or.inr
    · rw [miss x (.inr b) (by rintro ⟨c, hc⟩; cases c <;> simp_all [u])]
  · intro x
    change f x (u false) ≤ f x (u true)
    rw [hit, hit]
    simp [cmp, Bool.le_iff_imp]
    exact fun h _ => Or.inl h

/-- Each edge costs at most one comparator. The order is independent of the input. -/
theorem exists_edges (E : Finset (α × β)) :
    ∃ f : (α ⊕ β → Bool) → α ⊕ β → Bool, Net E.card f ∧
      ∀ x i j, (i, j) ∈ E → f x (.inl i) ≤ f x (.inr j) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨_, Net.id _, by simp⟩
  | @insert p E hp ih =>
    rcases p with ⟨i, j⟩
    obtain ⟨f, hf, hE⟩ := ih
    obtain ⟨g, hg, hlo, hhi, h⟩ := exists_edge i j
    rw [Finset.card_insert_of_notMem hp]
    refine ⟨_, hf.seq hg, ?_⟩
    intro x a b hab
    rcases Finset.mem_insert.mp hab with he | he
    · cases he
      exact h (f x)
    · exact (hlo (f x) a).trans ((hE x a b he).trans (hhi (f x) b))

/-- If every pair of sufficiently large sets is hit by a matching, a balanced
input leaves at most `t` ones on the left. Repeated edges can be discarded. -/
theorem exists_reduce {k t : ℕ} (σ : Fin k → Equiv.Perm α)
    (hσ : ∀ A B : Finset α, t < A.card → t < B.card → ∃ j a, a ∈ A ∧ σ j a ∈ B) :
    ∃ f : (α ⊕ α → Bool) → α ⊕ α → Bool, Net (k * Fintype.card α) f ∧
      ∀ x, wt x = Fintype.card α → wt (f x ∘ Sum.inl) ≤ t := by
  classical
  let E := Finset.univ.image (fun p : Fin k × α => (p.2, σ p.1 p.2))
  obtain ⟨f, hf, h⟩ := exists_edges E
  have hc : E.card ≤ k * Fintype.card α := by
    have H : E.card ≤ (Finset.univ : Finset (Fin k × α)).card := Finset.card_image_le
    simpa using H
  refine ⟨f, hf.weaken hc, ?_⟩
  intro x hx
  have hw := (hf.wt_eq x).trans hx
  rw [wt_sum] at hw
  have hn := wt_not (f x ∘ Sum.inr)
  by_contra! bad
  have hbad : t < wt (fun a => !(f x ∘ Sum.inr) a) := by omega
  obtain ⟨j, a, ha, hb⟩ := hσ _ _ bad hbad
  have he : (a, σ j a) ∈ E := Finset.mem_image.mpr ⟨(j, a), Finset.mem_univ _, rfl⟩
  have h1 := Bool.le_iff_imp.mp (h x a (σ j a) he) (Finset.mem_filter.mp ha).2
  have h0 : !(f x (.inr (σ j a))) = true := (Finset.mem_filter.mp hb).2
  simp [h1] at h0

end HalfSelection
