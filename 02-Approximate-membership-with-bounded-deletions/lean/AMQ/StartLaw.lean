module

public import AMQ.Shuffle
public import AMQ.Reservoir
public import AMQ.CountingBound
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# Initial sample for the resampling experiment

Two independent permutations suffice. The first orders the subuniverse
and supplies the initial set S and the fresh blocks Z. The second orders
S and supplies the reserved deletion labels R. The tape is independent
of both permutations and only its positive-mass values are retained.
-/

namespace AMQ

noncomputable section
open Finset Real
open scoped Classical

namespace Law

variable {Ω α A : Type} [Fintype Ω] (p : Law Ω) {M j : ℕ}
  {S : Ω → Finset α} (hS : ∀ x, (S x).card = M)

/-- Initial segment of the random ordering, indexed as a tuple. -/
def tuple (hj : j ≤ M) (z : Shuffled Ω M) (a : Fin j) :=
  entry hS ⟨a.val,a.isLt.trans_le hj⟩ z

omit [Fintype Ω] in
theorem tuple_injective (hj : j ≤ M) (z : Shuffled Ω M) :
    Function.Injective (tuple hS hj z) := by
  intro a b h
  have he : (⟨a.val,a.isLt.trans_le hj⟩ : Fin M) = ⟨b.val,b.isLt.trans_le hj⟩ :=
    entry_injective hS z h
  exact Fin.ext (congrArg (fun i : Fin M => i.val) he)

omit [Fintype Ω] in
theorem tuple_mem (hj : j ≤ M) (z : Shuffled Ω M) (a : Fin j) :
    tuple hS hj z a ∈ S z.1 := entry_mem hS _ _

theorem H_tuple (hj : j ≤ M) (X : Ω → A) (hX : ∀ x y, X x = X y → S x = S y) :
    (p.shuffle M).H (tuple hS hj) (fun z => X z.1) = log (M.descFactorial j) := by
  have he (z : Shuffled Ω M) :
      (order hS z).take j = List.ofFn (tuple hS hj z) := by
    apply List.ext_getElem (by simp [min_eq_left hj])
    intro i _ _
    simp only [List.getElem_take, order, List.getElem_ofFn, tuple]
  refine ((p.shuffle M).H_congr (fun _ _ => Iff.rfl) ?_).trans (p.H_take hS X hX j hj)
  intro x y _
  rw [he,he]
  exact List.ofFn_injective.eq_iff.symm

/-- It suffices to verify an average bound at every fixed value of
the additional permutation. -/
theorem avg_shuffle_le (M : ℕ) (f : Shuffled Ω M → ℝ) {L : ℝ}
    (hf : ∀ σ, p.avg (fun x => f (x,σ)) ≤ L) :
    (p.shuffle M).avg f ≤ L := by
  let D : ℝ := Fintype.card (Equiv.Perm (Fin M))
  have hD : 0 < D := perm_card_pos M
  rw [avg, Fintype.sum_prod_type, sum_comm]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin M), L / D := by
      refine sum_le_sum fun σ _ => ?_
      have hh := div_le_div_of_nonneg_right (hf σ) hD.le
      simp only [avg, div_eq_mul_inv, sum_mul] at hh
      simpa only [shuffle, div_eq_mul_inv, mul_right_comm _ D⁻¹, D] using hh
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hD.ne']

end Law

variable {u n D k d b v : ℕ} {ε : ℝ} {Tape State : Type} [Fintype Tape]

/-- The hypotheses used for the initial draw, before any restriction. -/
structure StartLaw (n D k d b v : ℕ) (ε : ℝ) (M : Machine u Tape State)
    (μ : Tape → ℝ) (V : Finset (Fin u)) : Prop where
  correct : Correct n D ε M μ
  card : V.card = v
  positive : 0 < v
  enough : 2 * (n + k*d) ≤ v
  reserve : k*(b*d) ≤ n

namespace StartLaw

open Law

abbrev Support (μ : Tape → ℝ) := {t : Tape // 0 < μ t}
abbrev Base (μ : Tape → ℝ) (v : ℕ) := Shuffled (Support μ) v
abbrev Sample (μ : Tape → ℝ) (v n : ℕ) := Shuffled (Base μ v) n

variable {M : Machine u Tape State} {μ : Tape → ℝ} {V : Finset (Fin u)}
  (B : StartLaw n D k d b v ε M μ V)

theorem support_sum (μ : Tape → ℝ) (hμ : ∀ t, 0 ≤ μ t) (f : Tape → ℝ) :
    (∑ t : Support μ, μ t.val * f t.val) = ∑ t, μ t * f t := by
  rw [← sum_subtype (univ.filter (fun t => 0 < μ t))
    (fun t => by simp) (fun t => μ t * f t), sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split
  · rfl
  · next ht => rw [le_antisymm (not_lt.mp ht) (hμ t),zero_mul]

def tapeLaw : Law (Support μ) where
  w t := μ t.val
  pos t := t.property
  total := by
    simpa only [mul_one, B.correct.total] using
      support_sum μ B.correct.nonneg (fun _ => 1)

def base : Law (Base μ v) := B.tapeLaw.shuffle v
def law : Law (Sample μ v n) := B.base.shuffle n

def T (z : Sample μ v n) := z.1.1.val

include B in
theorem width : n+k*d ≤ v := by have := B.enough; omega


/-- The ordered draw of distinct old and fresh keys. -/
def draw : Base μ v → Fin (n+k*d) → Fin u :=
  tuple (S := fun _ : Support μ => V) (fun _ => B.card) B.width

def old (z : Base μ v) (a : Fin n) :=
  B.draw z (finSumFinEquiv (Sum.inl a))

def fresh (z : Base μ v) (j : Fin k) (a : Fin d) :=
  B.draw z (finSumFinEquiv (Sum.inr (finProdFinEquiv (j,a))))

def oldSet (z : Base μ v) := univ.image (B.old z)

def S (z : Sample μ v n) := B.oldSet z.1
def Z (z : Sample μ v n) := B.fresh z.1


theorem draw_injective (z : Base μ v) : Function.Injective (B.draw z) :=
  tuple_injective (S := fun _ : Support μ => V) (fun _ => B.card) B.width z

theorem draw_mem (z : Base μ v) (i : Fin (n+k*d)) : B.draw z i ∈ V :=
  tuple_mem (S := fun _ : Support μ => V) (fun _ => B.card) B.width z i

theorem old_injective (z : Base μ v) : Function.Injective (B.old z) := by
  intro i j he
  exact Sum.inl.inj (finSumFinEquiv.injective (B.draw_injective z he))

theorem old_card (z : Base μ v) : (B.oldSet z).card = n := by
  rw [oldSet, card_image_of_injective _ (B.old_injective z), card_univ, Fintype.card_fin]

theorem card_S (z : Sample μ v n) : (B.S z).card = n := B.old_card z.1

/-- The reservoir is an independent random prefix of the old set. -/
def R : Sample μ v n → Fin (k*(b*d)) → Fin u :=
  tuple B.old_card B.reserve

/-- Fix an insertion history once and for all for each set of size n. -/
def insertions (n D : ℕ) (s : Finset (Fin u)) (hs : s.card = n) : List (Update u) :=
  (Legal.insert_set (D := D) hs.le).choose

theorem insertions_legal (n D : ℕ) (s : Finset (Fin u)) (hs : s.card = n) :
    Legal n D (insertions n D s hs) s 0 := (Legal.insert_set (D := D) hs.le).choose_spec

def state (z : Base μ v) : State :=
  M.run z.1.val (insertions n D (B.oldSet z) (B.old_card z))

def F (z : Sample μ v n) := B.state z.1

/-- Conditions on a deterministic choice of the labels in the initial
experiment. In particular, all insertion blocks are pairwise disjoint. -/
structure Valid (V : Finset (Fin u)) (n : ℕ) (s : Finset (Fin u))
    (z : Fin k → Fin d → Fin u) {l : ℕ} (r : Fin l → Fin u) : Prop where
  size : s.card = n
  old : s ⊆ V
  fresh : ∀ j a, z j a ∈ V \ s
  distinct : Function.Injective (fun x : Fin k × Fin d => z x.1 x.2)
  subset : ∀ a, r a ∈ s
  injective : Function.Injective r

theorem valid (x : Sample μ v n) : Valid V n (B.S x) (B.Z x) (B.R x) := by
  refine ⟨B.card_S x,?_,?_,?_,tuple_mem B.old_card B.reserve x,
    tuple_injective B.old_card B.reserve x⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact B.draw_mem _ _
  · intro j a
    refine mem_sdiff.mpr ⟨B.draw_mem _ _,?_⟩
    intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have ht := finSumFinEquiv.injective (B.draw_injective x.1 he)
    cases ht
  · intro i j he
    exact finProdFinEquiv.injective
      (Sum.inr.inj (finSumFinEquiv.injective (B.draw_injective x.1 he)))

/-- Full conditional entropy of the reserved labels, including after
conditioning on the initial machine state. -/
theorem H_reserve :
    B.law.H B.R (fun z => (T z,B.F z,B.Z z,B.S z)) =
      log (n.descFactorial (k*(b*d))) := by
  refine B.base.H_tuple B.old_card B.reserve
    (fun x => (x.1.val,B.state x,B.fresh x,B.oldSet x)) ?_
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2

private theorem draw_eq (x y : Base μ v) :
    B.draw x = B.draw y ↔ B.old x = B.old y ∧ B.fresh x = B.fresh y := by
  constructor
  · intro h
    constructor
    · funext i
      exact congrFun h _
    · funext j a
      exact congrFun h _
  · rintro ⟨ho,hz⟩
    funext i
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := n) (n := k*d)).surjective i
    cases a with
    | inl a => exact congrFun ho a
    | inr a =>
      obtain ⟨⟨j,r⟩,rfl⟩ := (finProdFinEquiv (m := k) (n := d)).surjective a
      exact congrFun (congrFun hz j) r


/-- The source contains a uniform injection. Passing to an unordered S
can lose at most log(n!) nats. The second permutation does not change
the distribution of the initial source. -/
theorem H_source_exact :
    log (v.descFactorial (n+k*d)) - log n.factorial ≤
      B.law.H (fun z => (B.S z,B.Z z)) T := by
  let X (x : Base μ v) := (B.oldSet x,B.fresh x)
  let T₀ (x : Base μ v) := x.1.val
  have hsource : B.base.H B.draw T₀ = log (v.descFactorial (n+k*d)) :=
    B.tapeLaw.H_tuple (S := fun _ : Support μ => V) (fun _ => B.card) B.width
      (fun t => t.val) (fun _ _ _ => rfl)
  have he : B.base.H B.draw T₀ = B.base.H (fun x => (X x,B.old x)) T₀ := by
    refine B.base.H_congr (fun _ _ => Iff.rfl) ?_
    intro x y _
    simp only [B.draw_eq, X, Prod.mk.injEq]
    constructor
    · rintro ⟨ho,hz⟩
      exact ⟨⟨congrArg (fun f => univ.image f) ho,hz⟩,ho⟩
    · exact fun h => ⟨h.2,h.1.2⟩
  have hcode := B.base.H_injective B.old (fun x => (T₀ x,X x))
    (fun c => c.2.1) B.old_card B.old_injective
    (fun _ i => mem_image_of_mem _ (mem_univ i))
  rw [Fintype.card_fin,Nat.descFactorial_self] at hcode
  rw [hsource,chain] at he
  have hm : B.law.H (fun z => (B.S z,B.Z z)) T = B.base.H X T₀ :=
    B.base.H_shuffle n X T₀
  linarith only [hm,he,hcode]

/-- The log cost of requiring distinct labels is quadratic in their number
divided by the current size. -/
private theorem distinct_cost {N L : ℕ} (hn : 0 < N) (hl : 2*L ≤ N) :
    (L:ℝ) * log N - log (N.descFactorial L) ≤ 2*(L:ℝ)^2 / N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hsub : (0:ℝ) < N - (L:ℝ) := by
    exact sub_pos.mpr (by exact_mod_cast (show L < N by omega))
  have hpow : ((N:ℝ)-L)^L ≤ (N.descFactorial L:ℝ) := by
    rw [← Nat.cast_sub (show L ≤ N by omega)]
    exact_mod_cast (Nat.pow_le_pow_left (show N-L ≤ N+1-L by omega) L).trans
      (Nat.pow_sub_le_descFactorial N L)
  have hlog := log_le_log (pow_pos hsub L) hpow
  rw [log_pow] at hlog
  have hdiff : log N - log ((N:ℝ)-L) ≤ 2*L/N := by
    rw [← log_div hn'.ne' hsub.ne']
    apply le_trans (log_le_sub_one_of_pos (div_pos hn' hsub))
    rw [sub_le_iff_le_add, div_le_iff₀ hsub, add_mul, div_mul_eq_mul_div,
      div_add', le_div_iff₀ hn']
    · have h : 2*(L:ℝ) ≤ N := by exact_mod_cast hl
      nlinarith
    · exact hn'.ne'
  have hh := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg L)
  rw [← mul_div_assoc, show (L:ℝ) * (2 * L) = 2 * (L:ℝ)^2 by ring] at hh
  linarith

/-- The resulting entropy lower bound in the normalization used for
the entropy budget at stage zero. -/
theorem H_source :
    ((n : ℝ) + k * (d : ℝ)) * log v - log n.factorial -
      2 * ((n : ℝ) + k * (d : ℝ))^2 / v ≤
      B.law.H (fun z => (B.S z,B.Z z)) T := by
  have h := distinct_cost B.positive B.enough
  rw [Nat.cast_add,Nat.cast_mul] at h
  linarith only [h,B.H_source_exact]

/-- Any loss bound for each fixed valid configuration of labels, averaged
only over the tape, carries over to the complete initial experiment. -/
theorem avg_le {L : ℝ}
    (f : Tape → Finset (Fin u) → (Fin k → Fin d → Fin u) →
      (Fin (k*(b*d)) → Fin u) → ℝ)
    (hf : ∀ s z r, Valid V n s z r → (∑ t, μ t * f t s z r) ≤ L) :
    B.law.avg (fun x => f (T x) (B.S x) (B.Z x) (B.R x)) ≤ L := by
  apply B.base.avg_shuffle_le n
  intro ρ
  apply B.tapeLaw.avg_shuffle_le v
  intro σ
  obtain ⟨t,_,_⟩ := exists_ne_zero_of_sum_ne_zero (B.tapeLaw.total.trans_ne one_ne_zero)
  let x : Sample μ v n := ((t,σ),ρ)
  have h := hf _ _ _ (B.valid x)
  rw [← support_sum μ B.correct.nonneg (fun t => f t (B.S x) (B.Z x) (B.R x))] at h
  exact h

end StartLaw
end
end AMQ
