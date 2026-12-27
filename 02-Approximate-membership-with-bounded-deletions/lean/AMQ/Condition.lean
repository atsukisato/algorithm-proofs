module

public import AMQ.Trim
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Restriction of the two entropy invariants

The source uses subsets for the old keys and ordered coordinates for
the insertion list. For future deletions we count injections into the
current set. The event may depend on the entire experiment.
-/

namespace AMQ.Law

open scoped Classical
open Finset Real

variable {Ω α τ β γ I : Type} [Fintype Ω] (p : Law Ω)
    {N k d q v : ℕ} (E : Ω → Prop) (hz : 0 < p.prob E)

/-- Restriction with a constant upper bound on log alphabet size. -/
theorem condition_code (X : Ω → α) (Z : Ω → τ) (A : τ → Finset α)
    {L r : ℝ} (hX : ∀ x, X x ∈ A (Z x)) (hc : ∀ x, ((A (Z x)).card : ℝ) ≤ exp L)
    (h : L - r ≤ p.H X Z) :
    L - (r + log 2)/p.prob E ≤
      (p.restrict E hz).H (fun x => X x) (fun x => Z x) := by
  have hh := p.H_restrict E hz X Z (fun _ => L) A hX hc (δ := r) (by simpa using h)
  simpa only [avg_const] using hh

private theorem source_size (hNv : N ≤ v) (hpos : 0 < (v^d)^k) :
    ((v.choose N * (v^d)^k : ℕ) : ℝ) ≤ exp ((N+k*(d:ℝ))*log v - log N.factorial) := by
  have h₁ : (0:ℝ) < v.choose N := by exact_mod_cast Nat.choose_pos hNv
  have h₂ : (0:ℝ) < ((v^d)^k : ℕ) := by exact_mod_cast hpos
  apply le_exp_of_log_le
  rw [Nat.cast_mul, log_mul h₁.ne' h₂.ne', Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  linarith only [log_choose_upper hNv]

/-- Restricting the source costs at most one bit before dividing by
the mass. The alphabet has size at most choose(v,N) times v^(kd). -/
theorem condition_source (T : Ω → τ) (Z : Ω → Fin k → Fin d → α)
    (S : Ω → Finset α) (V : Finset α)
    (hN : ∀ x, (S x).card = N) (hv : V.card = v) (hV : ∀ x, S x ⊆ V)
    (hZ : ∀ x j a, Z x j a ∈ V)
    {r : ℝ} (h : (N+k*(d:ℝ))*log v - log N.factorial - r ≤
      p.H (fun x => (S x,Z x)) T) :
    (N+k*(d:ℝ))*log v - log N.factorial - (r + log 2)/p.prob E ≤
      (p.restrict E hz).H (fun x => (S x,Z x)) (fun x => T x) := by
  let blocks := Fintype.piFinset (fun _ : Fin k => Fintype.piFinset (fun _ : Fin d => V))
  let A := V.powersetCard N ×ˢ blocks
  have hm (x : Ω) : (S x,Z x) ∈ A :=
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨hV x,hN x⟩,
      Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr (hZ x j)⟩
  refine p.condition_code E hz (fun x => (S x,Z x)) T (fun _ => A) hm (fun x => ?_) h
  have hNv := card_le_card (hV x)
  rw [hN,hv] at hNv
  have hpos : 0 < blocks.card :=
    card_pos.mpr ⟨Z x,(mem_product.mp (hm x)).2⟩
  have hcard : blocks.card = (v^d)^k := by
    unfold blocks
    rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const, hv]
  rw [hcard] at hpos
  change (A.card : ℝ) ≤ _
  unfold A
  rw [card_product, card_powersetCard, hv, hcard]
  exact source_size hNv hpos

/-- General form with an arbitrary type of positions. This includes
the product of a block index and a position within a block. -/
theorem condition_injection [Fintype I] (U : Ω → I → α) (C : Ω → β) (A : β → Finset α)
    (hN : ∀ x, (A (C x)).card = N) (hU : ∀ x, Function.Injective (U x))
    (hu : ∀ x i, U x i ∈ A (C x))
    {r : ℝ} (h : log (N.descFactorial (Fintype.card I)) - r ≤ p.H U C) :
    log (N.descFactorial (Fintype.card I)) - (r + log 2)/p.prob E ≤
      (p.restrict E hz).H (fun x => U x) (fun x => C x) := by
  let words (c : β) := univ.image (fun e : I ↪ ↥(A c) => fun i => (e i).val)
  refine p.condition_code E hz U C words ?_ ?_ h
  · intro x
    let e : I ↪ ↥(A (C x)) :=
      ⟨fun i => ⟨U x i,hu x i⟩, fun _ _ he => hU x (congrArg Subtype.val he)⟩
    exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
  · intro x
    have hc : (words (C x)).card ≤ N.descFactorial (Fintype.card I) := by
      unfold words
      apply card_image_le.trans
      rw [card_univ,Fintype.card_embedding_eq,Fintype.card_coe,hN]
    exact (Nat.cast_le.mpr hc).trans (le_exp_of_log_le le_rfl)

/-- Pointwise validity and injectivity of all surviving deletion labels
give the exact falling-factorial reference for the conditioned law. -/
theorem condition_labels (T : Ω → τ) (F : Ω → γ) (Z : Ω → β)
    (S : Ω → Finset α) (U : Ω → Fin q → α)
    (hN : ∀ x, (S x).card = N) (hU : ∀ x, Function.Injective (U x))
    (hu : ∀ x i, U x i ∈ S x)
    {r : ℝ} (h : log (N.descFactorial q) - r ≤ p.H U (fun x => (T x,F x,Z x,S x))) :
    log (N.descFactorial q) - (r + log 2)/p.prob E ≤
      (p.restrict E hz).H (fun x => U x) (fun x => (T x,F x,Z x,S x)) := by
  simpa only [Fintype.card_fin] using
    p.condition_injection E hz U (fun x => (T x,F x,Z x,S x)) (fun c => c.2.2.2)
      hN hU hu (r := r) (by simpa only [Fintype.card_fin] using h)

end AMQ.Law
