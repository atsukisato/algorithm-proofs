module

public import AMQ.Law
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Exposing a set in uniformly random order

An independent permutation of M positions supplies a uniform order of a
set of size M. Swapping two unexposed positions leaves every prefix event
unchanged. This gives the conditional distribution of the next label and
the entropy of every initial segment.
-/

namespace AMQ.Law

open scoped Classical
open Finset Real

noncomputable section

abbrev Shuffled (Ω : Type) (M : ℕ) := Ω × Equiv.Perm (Fin M)

variable {Ω α A B : Type} [Fintype Ω] (p : Law Ω)

theorem perm_card_pos (M : ℕ) :
    (0 : ℝ) < Fintype.card (Equiv.Perm (Fin M)) := by
  exact_mod_cast Fintype.card_pos

/-- Extend the experiment by an independent uniform permutation. -/
def shuffle (M : ℕ) : Law (Shuffled Ω M) where
  w z := p.w z.1 / Fintype.card (Equiv.Perm (Fin M))
  pos z := div_pos (p.pos z.1) (perm_card_pos M)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (perm_card_pos M).ne',
      p.total]

theorem avg_shuffle (M : ℕ) (f : Ω → ℝ) :
    (p.shuffle M).avg (fun z => f z.1) = p.avg f := by
  rw [avg, Fintype.sum_prod_type]
  simp only [shuffle, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_div_cancel₀ _ (perm_card_pos M).ne', avg]

theorem mass_shuffle (M : ℕ) (X : Ω → A) (a : A) :
    (p.shuffle M).mass (fun z => X z.1) a = p.mass X a := by
  simpa only [avg, mass, mul_ite, mul_one, mul_zero] using
    p.avg_shuffle M (fun x => if X x = a then 1 else 0)

theorem H_shuffle (M : ℕ) (X : Ω → A) (C : Ω → B) :
    (p.shuffle M).H (fun z => X z.1) (fun z => C z.1) = p.H X C := by
  unfold H
  simp_rw [p.mass_shuffle M C, p.mass_shuffle M (fun i => (C i,X i))]
  exact p.avg_shuffle M (fun x => log (p.mass C (C x)) -
    log (p.mass (fun i => (C i,X i)) (C x,X x)))

variable {M : ℕ} {S : Ω → Finset α} (hS : ∀ x, (S x).card = M)

section

omit [Fintype Ω]

/-- The label in position j in the independent random ordering. -/
def entry (j : Fin M) (z : Shuffled Ω M) : α :=
  ((Finset.equivFinOfCardEq (hS z.1)).symm (z.2 j)).val

def order (z : Shuffled Ω M) : List α := List.ofFn (fun j => entry hS j z)

@[simp] theorem order_length (z : Shuffled Ω M) : (order hS z).length = M := by
  simp [order]

theorem entry_mem (j : Fin M) (z : Shuffled Ω M) : entry hS j z ∈ S z.1 :=
  ((Finset.equivFinOfCardEq (hS z.1)).symm (z.2 j)).property

theorem entry_injective (z : Shuffled Ω M) :
    Function.Injective (fun j => entry hS j z) := by
  intro j k h
  exact z.2.injective ((Finset.equivFinOfCardEq (hS z.1)).symm.injective (Subtype.ext h))

theorem entry_surjective (z : Shuffled Ω M) {a : α} (ha : a ∈ S z.1) :
    ∃ j : Fin M, entry hS j z = a := by
  refine ⟨z.2.symm (Finset.equivFinOfCardEq (hS z.1) ⟨a,ha⟩),?_⟩
  simp [entry]

theorem mem_order {z : Shuffled Ω M} {a : α} : a ∈ order hS z ↔ a ∈ S z.1 := by
  simp only [order, List.mem_ofFn]
  exact ⟨fun ⟨j,he⟩ => he ▸ entry_mem hS j z, entry_surjective hS z⟩

theorem order_nodup (z : Shuffled Ω M) : (order hS z).Nodup := by
  exact List.nodup_ofFn.mpr (entry_injective hS z)

theorem order_succ (z : Shuffled Ω M) (j : ℕ) (hj : j < M) :
    (order hS z).take (j+1) = (order hS z).take j ++ [entry hS ⟨j,hj⟩ z] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hj)]
  simp only [order, List.getElem_ofFn]

private theorem swap_take {t : ℕ} (j k : Fin M) (hj : t ≤ j.val) (hk : t ≤ k.val)
    (z : Shuffled Ω M) :
    (order hS (z.1, z.2 * Equiv.swap j k)).take t = (order hS z).take t := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  have hi : i < t := lt_of_lt_of_le h₁ (by simp)
  have him : i < M := lt_of_lt_of_le hi (hj.trans j.isLt.le)
  have hne : (⟨i,him⟩ : Fin M) ≠ j := Fin.ne_of_val_ne (ne_of_lt (hi.trans_le hj))
  have hne' : (⟨i,him⟩ : Fin M) ≠ k := Fin.ne_of_val_ne (ne_of_lt (hi.trans_le hk))
  simp only [List.getElem_take, order, List.getElem_ofFn, entry, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hne hne']

end

/-- Two as yet unseen positions are interchangeable even when observing
both the original sample and the entire ordered prefix. -/
theorem avg_swap {t : ℕ} (j k : Fin M) (hj : t ≤ j.val) (hk : t ≤ k.val)
    (f : Ω → List α → α → ℝ) :
    (p.shuffle M).avg (fun z => f z.1 ((order hS z).take t) (entry hS j z)) =
      (p.shuffle M).avg (fun z => f z.1 ((order hS z).take t) (entry hS k z)) := by
  let e : Equiv.Perm (Shuffled Ω M) := Equiv.prodCongr (Equiv.refl Ω)
    (Equiv.mulRight (Equiv.swap j k))
  unfold avg
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun z _ => ?_
  change (p.shuffle M).w z * f z.1 ((order hS (z.1,z.2 * Equiv.swap j k)).take t)
    (entry hS j (z.1,z.2 * Equiv.swap j k)) = _
  rw [swap_take hS j k hj hk]
  simp only [entry, Equiv.Perm.mul_apply, Equiv.swap_apply_left]


section

variable [DecidableEq α]

omit [Fintype Ω] in
theorem remaining (j : Fin M) (z : Shuffled Ω M) :
    S z.1 \ ((order hS z).take j.val).toFinset =
      (Ici j).image (fun k => entry hS k z) := by
  ext a
  rw [mem_sdiff, List.mem_toFinset, List.mem_take_iff_getElem, mem_image]
  constructor
  · rintro ⟨ha,hn⟩
    obtain ⟨k,hk⟩ := entry_surjective hS z ha
    refine ⟨k,mem_Ici.mpr ?_,hk⟩
    by_contra! h
    refine hn ⟨k.val,lt_min h (by simp),?_⟩
    simp only [order, List.getElem_ofFn]
    exact hk
  · rintro ⟨k,hk,rfl⟩
    refine ⟨entry_mem hS k z,?_⟩
    rintro ⟨i,hi,he⟩
    have him : i < M := by simpa using (lt_min_iff.mp hi).2
    simp only [order, List.getElem_ofFn] at he
    have he' : (⟨i,him⟩ : Fin M) = k := entry_injective hS z he
    exact (lt_min_iff.mp hi).1.not_ge (by
      rw [← he'] at hk; exact (show j ≤ (⟨i,him⟩ : Fin M) from mem_Ici.mp hk))

omit [Fintype Ω] in
theorem entry_remaining (j : Fin M) (z : Shuffled Ω M) :
    entry hS j z ∈ S z.1 \ ((order hS z).take j.val).toFinset := by
  rw [remaining hS]
  exact mem_image_of_mem _ (mem_Ici.mpr le_rfl)

/-- Conditional on the ordered prefix, the next label is uniform on
the set difference. This version accepts an arbitrary test function. -/
theorem avg_entry (j : Fin M) (f : Ω → List α → α → ℝ) :
    (p.shuffle M).avg (fun z => f z.1 ((order hS z).take j.val) (entry hS j z)) =
      (p.shuffle M).avg (fun z =>
        (∑ a ∈ S z.1 \ ((order hS z).take j.val).toFinset,
          f z.1 ((order hS z).take j.val) a) / ((M-j.val : ℕ) : ℝ)) := by
  let F (k : Fin M) (z : Shuffled Ω M) :=
    f z.1 ((order hS z).take j.val) (entry hS k z)
  let D : ℝ := (M-j.val : ℕ)
  have hD : 0 < D := by unfold D; exact_mod_cast Nat.sub_pos_of_lt j.isLt
  have he (z : Shuffled Ω M) :
      (∑ a ∈ S z.1 \ ((order hS z).take j.val).toFinset,
        f z.1 ((order hS z).take j.val) a) = ∑ k ∈ Ici j, F k z := by
    rw [remaining hS, sum_image (entry_injective hS z).injOn]
  simp_rw [he]
  change (p.shuffle M).avg (F j) = (p.shuffle M).avg (fun z => (∑ k ∈ Ici j, F k z) / D)
  have havg : (p.shuffle M).avg (fun z => (∑ k ∈ Ici j, F k z) / D) =
      (∑ k ∈ Ici j, (p.shuffle M).avg (F k)) / D := by
    simp only [avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
    rw [sum_comm]
  have hs : (∑ k ∈ Ici j, (p.shuffle M).avg (F k)) =
      ∑ _k ∈ Ici j, (p.shuffle M).avg (F j) :=
    sum_congr rfl fun k hk => (p.avg_swap hS j k le_rfl (show j ≤ k from mem_Ici.mp hk) f).symm
  rw [havg, hs, sum_const, Fin.card_Ici, nsmul_eq_mul, mul_div_cancel_left₀ _ hD.ne']

end

private theorem mass_as_avg [DecidableEq A] (X : Ω → A) (a : A) :
    p.mass X a = p.avg (fun z => if X z = a then 1 else 0) := by
  refine sum_congr rfl fun z _ => ?_
  by_cases h : X z = a <;> simp [h]

/-- Joint mass of a prefix and the next entry, evaluated at an observed
sample. The original conditioning variable determines the shuffled set. -/
theorem mass_entry (X : Ω → A) (hX : ∀ i k, X i = X k → S i = S k)
    (j : Fin M) (z : Shuffled Ω M) :
    let C := fun y : Shuffled Ω M => (X y.1,(order hS y).take j.val)
    (p.shuffle M).mass (fun y => (C y,entry hS j y)) (C z,entry hS j z) =
      (p.shuffle M).mass C (C z) / ((M-j.val : ℕ) : ℝ) := by
  intro C
  let f := fun i t a => if ((X i,t),a) = (C z,entry hS j z) then (1 : ℝ) else 0
  rw [mass_as_avg, mass_as_avg, p.avg_entry hS j f]
  have he (y : Shuffled Ω M) :
      (∑ a ∈ S y.1 \ ((order hS y).take j.val).toFinset,
        f y.1 ((order hS y).take j.val) a) = if C y = C z then 1 else 0 := by
    change (∑ a ∈ _, if (C y,a) = (C z,entry hS j z) then (1 : ℝ) else 0) = _
    by_cases h : C y = C z
    · have hh := Prod.mk.inj h
      have hm := entry_remaining hS j z
      rw [hX _ _ hh.1, hh.2]
      simp only [h, Prod.mk.injEq, true_and, sum_ite_eq', hm, ↓reduceIte]
    · simp only [Prod.mk.injEq, h, false_and, ↓reduceIte, sum_const_zero]
  simp_rw [he]
  simp only [avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

/-- With the set fixed, an unseen position contributes log(M-j) nats. -/
theorem H_entry (X : Ω → A) (hX : ∀ i k, X i = X k → S i = S k) (j : Fin M) :
    (p.shuffle M).H (entry hS j)
      (fun y => (X y.1,(order hS y).take j.val)) = Real.log ((M-j.val : ℕ) : ℝ) := by
  let C := fun y : Shuffled Ω M => (X y.1,(order hS y).take j.val)
  have hd : (0 : ℝ) < ((M-j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
  rw [← (p.shuffle M).avg_const (Real.log ((M-j.val : ℕ) : ℝ))]
  refine (p.shuffle M).avg_congr fun z => ?_
  change log ((p.shuffle M).mass C (C z)) -
    log ((p.shuffle M).mass (fun y => (C y,entry hS j y)) (C z,entry hS j z)) = _
  have he := p.mass_entry hS X hX j z
  dsimp only at he
  rw [he, Real.log_div ((p.shuffle M).mass_pos C z).ne' hd.ne', sub_sub_cancel]

/-- A prefix of length j is uniform over the falling factorial number
of ordered lists, conditional on any original data fixing the set. -/
theorem H_take (X : Ω → A) (hX : ∀ i k, X i = X k → S i = S k)
    (j : ℕ) (hj : j ≤ M) :
    (p.shuffle M).H (fun z => (order hS z).take j) (fun z => X z.1) =
      Real.log (M.descFactorial j) := by
  induction j with
  | zero =>
    rw [(p.shuffle M).H_zero (fun _ _ _ => by simp)]
    simp
  | succ j ih =>
    let k : Fin M := ⟨j,hj⟩
    have hpair := (p.shuffle M).H_congr (X := fun z => (order hS z).take (j+1))
      (X' := fun z => ((order hS z).take j,entry hS k z))
      (Z := fun z => X z.1) (Z' := fun z => X z.1) (fun _ _ => Iff.rfl)
      (fun x y _ => by
        simp only [order_succ hS _ j hj, List.append_singleton_inj, Prod.mk.injEq, k])
    have hd : (0 : ℝ) < ((M-j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have hf : (0 : ℝ) < M.descFactorial j := by
      exact_mod_cast Nat.descFactorial_pos.mpr (show j ≤ M by omega)
    rw [hpair, chain, ih (by omega), p.H_entry hS X hX k, Nat.descFactorial_succ,
      Nat.cast_mul, Real.log_mul hd.ne' hf.ne', add_comm]


/-- Even if the original conditioning data do not identify the set,
the as yet unseen positions have identical conditional entropy. -/
theorem H_entry_swap (X : Ω → A) {t : ℕ} (j k : Fin M)
    (hj : t ≤ j.val) (hk : t ≤ k.val) :
    let C := fun z : Shuffled Ω M => (X z.1,(order hS z).take t)
    (p.shuffle M).H (entry hS j) C = (p.shuffle M).H (entry hS k) C := by
  intro C
  let q := p.shuffle M
  have he (a : (A × List α) × α) :
      q.mass (fun z => (C z,entry hS j z)) a = q.mass (fun z => (C z,entry hS k z)) a := by
    rw [mass_as_avg, mass_as_avg]
    exact p.avg_swap hS j k hj hk (fun x t y => if ((X x,t),y) = a then 1 else 0)
  unfold H
  change q.avg (fun z => log (q.mass C (C z)) -
    log (q.mass (fun w => (C w,entry hS j w)) (C z,entry hS j z))) = _
  simp_rw [he]
  exact p.avg_swap hS j k hj hk (fun i t y => log (q.mass C (X i,t)) -
    log (q.mass (fun w => (C w,entry hS k w)) ((X i,t),y)))

end
end AMQ.Law
