module

public import Reversals.ProjectDefs

/-! # Uniform order on a fixed restriction

Relabeling the retained symbols takes any prescribed order to any other.
Consequently every induced order has equally many extensions.
-/
@[expose] public section
namespace Reversals.Restriction
open Finset

def keep (s : Finset ℕ) : List ℕ → List ℕ :=
  List.filter (fun a => decide (a ∈ s))

theorem mem_words {x y : List ℕ} : x ∈ words y ↔ x.Perm y := by
  simp [words, List.mem_permutations]

theorem keep_toFinset (s : Finset ℕ) (xs : List ℕ) :
    (keep s xs).toFinset = xs.toFinset ∩ s := by
  ext a
  simp [keep]

theorem keep_length (s : Finset ℕ) {xs : List ℕ} (hx : xs.Nodup) :
    (keep s xs).length = (xs.toFinset ∩ s).card := by
  rw [← keep_toFinset]
  exact (List.toFinset_card_of_nodup (hx.filter _)).symm

/-- Extend a reordering of distinct symbols by the identity. -/
theorem relabel {x y : List ℕ} (hp : x.Perm y) (hx : x.Nodup) :
    ∃ f : Equiv.Perm ℕ, x.map f = y ∧ ∀ a ∉ x, f a = a := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  | cons a hp ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hx
    obtain ⟨f, hf, hfix⟩ := ih hnd
    exact ⟨f, by rw [List.map_cons, hf, hfix a hne], fun b hb =>
      hfix b fun h => hb (List.mem_cons_of_mem _ h)⟩
  | swap a b l =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hx
    refine ⟨Equiv.swap a b, ?_, ?_⟩
    · have hl : l.map (Equiv.swap a b) = l.map id := by
        apply List.map_congr_left
        intro i hi
        exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx.2.1 hi)
          (by rintro rfl; exact hx.1.2 hi)
      simp only [List.map_cons, Equiv.swap_apply_right, Equiv.swap_apply_left, hl, List.map_id]
    · intro i hi
      simp only [List.mem_cons, not_or] at hi
      exact Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨f, hf, fixe⟩ := ih₁ hx
    obtain ⟨g, hg, fixg⟩ := ih₂ (h₁.nodup hx)
    refine ⟨f.trans g, ?_, ?_⟩
    · change List.map (g ∘ f) _ = _
      rw [← List.map_map, hf, hg]
    · intro a ha
      rw [Equiv.trans_apply, fixe a ha, fixg a (mt h₁.mem_iff.mpr ha)]

def fiber (y : List ℕ) (s : Finset ℕ) (v : List ℕ) : Finset (List ℕ) :=
  (words y).filter fun x => keep s x = v

theorem move_fiber {s : Finset ℕ} {y u v : List ℕ} (hy : y.Nodup)
    (hu : u.Perm (keep s y)) (hv : v.Perm (keep s y)) :
    ∃ f : Equiv.Perm ℕ, (∀ a ∉ s, f a = a) ∧
      Set.MapsTo (List.map f) ↑(fiber y s u) ↑(fiber y s v) := by
  obtain ⟨f, hf, hfix⟩ := relabel (hu.trans hv.symm) (hu.symm.nodup (hy.filter _))
  have hfix' : ∀ a ∉ s, f a = a := by
    intro a ha
    apply hfix
    intro h
    exact ha (of_decide_eq_true (List.mem_filter.mp (hu.mem_iff.mp h)).2)
  have hinv : ∀ a, f a ∈ s ↔ a ∈ s := by
    intro a
    by_cases ha : a ∈ s
    · exact iff_of_true (by
        by_contra h
        have he := f.injective (hfix' (f a) h)
        exact h (he.symm ▸ ha)) ha
    · rw [hfix' a ha]
  refine ⟨f, hfix', ?_⟩
  intro x h
  obtain ⟨hx, he⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem_words.mpr ?_, ?_⟩
  · let p := fun a => decide (a ∈ s)
    have hq : (x.filter (fun a => !p a)).map f = x.filter (fun a => !p a) := by
      have heq : (x.filter (fun a => !p a)).map f =
          (x.filter (fun a => !p a)).map id := by
        apply List.map_congr_left
        intro a ha
        apply hfix'
        simpa [p] using (List.mem_filter.mp ha).2
      simpa using heq
    have hh := List.filter_append_perm p x
    refine ((hh.map f).symm.trans ?_).trans (mem_words.mp hx)
    rw [List.map_append, hq, show x.filter p = u from he, hf]
    refine (List.Perm.append_right _ ?_).trans hh
    exact hv.trans (List.Perm.filter _ (mem_words.mp hx).symm)
  · change (x.map f).filter _ = v
    rw [List.filter_map]
    have hp : (fun a => decide (a ∈ s)) ∘ f = (fun a => decide (a ∈ s)) := by
      funext a
      simp [hinv]
    rw [hp, show x.filter (fun a => decide (a ∈ s)) = u from he, hf]

theorem fiber_le {s : Finset ℕ} {y u v : List ℕ} (hy : y.Nodup)
    (hu : u.Perm (keep s y)) (hv : v.Perm (keep s y)) :
    (fiber y s u).card ≤ (fiber y s v).card := by
  obtain ⟨f, _, hf⟩ := move_fiber hy hu hv
  exact card_le_card_of_injOn (List.map f) hf (List.map_injective_iff.mpr f.injective).injOn

theorem fiber_eq {s : Finset ℕ} {y u v : List ℕ} (hy : y.Nodup)
    (hu : u.Perm (keep s y)) (hv : v.Perm (keep s y)) :
    (fiber y s u).card = (fiber y s v).card :=
  le_antisymm (fiber_le hy hu hv) (fiber_le hy hv hu)

theorem fraction {s : Finset ℕ} {y : List ℕ} (hy : y.Nodup)
    (g : Finset (List ℕ)) (hg : g ⊆ words (keep s y)) :
    ((words y).filter fun x => keep s x ∈ g).card =
       g.card * (fiber y s (keep s y)).card := by
  rw [← sum_card_fiberwise_eq_card_filter, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun _ hu => fiber_eq hy (mem_words.mp (hg hu)) (.refl _)

theorem fraction_half {s : Finset ℕ} {y : List ℕ} (hy : y.Nodup)
    (g : Finset (List ℕ)) (hg : g ⊆ words (keep s y))
    (hh : (words (keep s y)).card ≤ 2 * g.card) :
    (words y).card ≤ 2 * ((words y).filter fun x => keep s x ∈ g).card := by
  have hfull : (words y).filter (fun x => keep s x ∈ words (keep s y)) = words y := by
    apply filter_true_of_mem
    exact fun _ hx => mem_words.mpr (List.Perm.filter _ (mem_words.mp hx))
  have ht := fraction (s := s) hy (words (keep s y)) (Subset.refl _)
  rw [hfull] at ht
  rw [fraction hy g hg, ht, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hh

end Reversals.Restriction
end
