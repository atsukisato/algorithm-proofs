module

public import AMQ.Slots
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Information in a reservoir of distinct labels

An ordered sample consists of a common list U and b possible blocks of
d further labels each. Splitting its entropy at the end of U preserves
the total deficit bound for both sides. Subadditivity gives a bound on
the sum of the conditional deficits of the blocks.
-/

namespace AMQ.Law

noncomputable section

open Finset Real
open scoped Classical

variable {Ω α A I : Type} [Fintype Ω] (p : Law Ω) {N q b d : ℕ}

/-- A conditional injection into N possible values costs at most
the logarithm of a falling factorial. -/
theorem H_injective [Fintype I] (X : Ω → I → α) (Z : Ω → A) (T : A → Finset α)
    (hN : ∀ x, (T (Z x)).card = N) (hinj : ∀ x, Function.Injective (X x))
    (hmem : ∀ x i, X x i ∈ T (Z x)) :
    p.H X Z ≤ log (N.descFactorial (Fintype.card I)) := by
  let words (a : A) := univ.image (fun e : I ↪ ↥(T a) => fun i => (e i).val)
  refine p.H_le_const X Z words ?_ ?_
  · intro x
    let e : I ↪ ↥(T (Z x)) :=
      ⟨fun i => ⟨X x i,hmem x i⟩, fun _ _ h => hinj x (congrArg Subtype.val h)⟩
    exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
  · intro x
    unfold words
    apply card_image_le.trans
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, hN]

variable [DecidableEq α]

omit [Fintype Ω] in
private theorem residual_size (S : Ω → Finset α) (U : Ω → Fin q → α)
    (hN : ∀ x, (S x).card = N) (hU : ∀ x, Function.Injective (U x))
    (hu : ∀ x i, U x i ∈ S x) (x : Ω) :
    (S x \ univ.image (U x)).card = N-q := by
  have hs : univ.image (U x) ⊆ S x := image_subset_iff.mpr (fun i _ => hu x i)
  rw [card_sdiff_of_subset hs, hN, card_image_of_injective _ (hU x),
    card_univ, Fintype.card_fin]

omit [Fintype Ω] [DecidableEq α] in
private theorem log_desc_add {l : ℕ} (h : q+l ≤ N) :
    log (N.descFactorial (q+l)) =
      log (N.descFactorial q) + log ((N-q).descFactorial l) := by
  have h₁ : (0:ℝ) < N.descFactorial q := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show q ≤ N by omega)
  have h₂ : (0:ℝ) < (N-q).descFactorial l := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show l ≤ N-q by omega)
  rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_right q l),
    Nat.add_sub_cancel_left, Nat.cast_mul, log_mul h₂.ne' h₁.ne', add_comm]

/-- Each part of a near-uniform ordered sample has small divergence,
with the suffix conditioned on the common list. No assumptions about
the distribution of the context and set are needed. -/
theorem reservoir_split [Fintype I] (U : Ω → Fin q → α) (W : Ω → I → α)
    (S : Ω → Finset α) (C : Ω → A) (hN : ∀ x, (S x).card = N)
    (hU : ∀ x, Function.Injective (U x)) (hu : ∀ x i, U x i ∈ S x)
    (hW : ∀ x, Function.Injective (W x))
    (hw : ∀ x a, W x a ∈ S x \ univ.image (U x))
    (hsize : q + Fintype.card I ≤ N) {r : ℝ}
    (hent : log (N.descFactorial (q + Fintype.card I)) - r ≤
      p.H (fun x => (U x,W x)) (fun x => (C x,S x))) :
    log (N.descFactorial q) - r ≤ p.H U (fun x => (C x,S x)) ∧
    log ((N-q).descFactorial (Fintype.card I)) - r ≤
      p.H W (fun x => ((C x,U x),S x)) := by
  have h₁ := p.H_injective U (fun x => (C x,S x)) Prod.snd hN hU hu
  rw [Fintype.card_fin] at h₁
  have h₂ := p.H_injective W (fun x => ((C x,U x),S x))
    (fun c => c.2 \ univ.image c.1.2) (residual_size S U hN hU hu) hW hw
  have he : p.H W (fun x => ((C x,S x),U x)) = p.H W (fun x => ((C x,U x),S x)) := by
    refine p.H_congr ?_ (fun _ _ _ => Iff.rfl)
    intro x y
    simp only [Prod.mk.injEq]
    tauto
  rw [p.chain, he, log_desc_add hsize] at hent
  constructor <;> linarith only [h₁,h₂,hent]

omit [Fintype Ω] [DecidableEq α] in
private theorem log_desc_lower {l n : ℕ} (h : l < n) :
    l * log ((n-l : ℕ) : ℝ) ≤ log (n.descFactorial l) := by
  have hx : (0:ℝ) < ((n-l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  rw [← log_pow]
  apply log_le_log (pow_pos hx l)
  exact_mod_cast (Nat.pow_le_pow_left (show n-l ≤ n+1-l by omega) l).trans
    (Nat.pow_sub_le_descFactorial n l)

omit [DecidableEq α] in
theorem H_subadditive (W : Ω → Fin b → α) (Z : Ω → A) :
    p.H W Z ≤ ∑ a, p.H (fun i => W i a) Z := by
  rw [p.H_slots]
  exact sum_le_sum fun _ _ => p.H_cond_le _ _ _

variable (U : Ω → Fin q → α) (W : Ω → Fin b → Fin d → α) (S : Ω → Finset α)
    (C : Ω → A) (hN : ∀ x, (S x).card = N)
    (hU : ∀ x, Function.Injective (U x)) (hu : ∀ x i, U x i ∈ S x)
    (hW : ∀ x, Function.Injective (fun a : Fin b × Fin d => W x a.1 a.2))
    (hw : ∀ x a i, W x a i ∈ S x \ univ.image (U x))
    (hsize : q + b*d < N) {r : ℝ}
    (hent : log (N.descFactorial (q + b*d)) - r ≤
      p.H (fun x => (U x,W x)) (fun x => (C x,S x)))

include hN hU hu hW hw hsize hent in
/-- Deficits of all possible next blocks. The last term charges the
requirement that different blocks use disjoint labels. -/
theorem reservoir_bounds :
    log (N.descFactorial q) - r ≤ p.H U (fun x => (C x,S x)) ∧
    (∑ a, (d * log ((N-q : ℕ) : ℝ) -
      p.H (fun x => W x a) (fun x => ((C x,U x),S x)))) ≤
      r + (b:ℝ)*d*(log ((N-q : ℕ) : ℝ) - log ((N-q-b*d : ℕ) : ℝ)) := by
  let V (x : Ω) (a : Fin b × Fin d) := W x a.1 a.2
  have hc : Fintype.card (Fin b × Fin d) = b*d := by simp
  have he (x y : Ω) : W x = W y ↔ V x = V y := by
    constructor
    · intro h
      unfold V
      rw [h]
    · intro h
      exact funext fun a => funext fun i => congrFun h (a,i)
  have h₁ : p.H (fun x => (U x,W x)) (fun x => (C x,S x)) =
      p.H (fun x => (U x,V x)) (fun x => (C x,S x)) := by
    refine p.H_congr (fun _ _ => Iff.rfl) ?_
    exact fun x y _ => by simp only [Prod.mk.injEq, he x y]
  have h₂ : p.H V (fun x => ((C x,U x),S x)) = p.H W (fun x => ((C x,U x),S x)) :=
    p.H_congr (fun _ _ => Iff.rfl) (fun x y _ => (he x y).symm)
  have ht := p.reservoir_split U V S C hN hU hu hW (fun x a => hw x a.1 a.2)
    (by rw [hc]; exact hsize.le) (r := r) (by rw [hc, ← h₁]; exact hent)
  rw [hc, h₂] at ht
  refine ⟨ht.1, ?_⟩
  have hl := log_desc_lower (show b*d < N-q by omega)
  rw [Nat.cast_mul] at hl
  have hsum := ht.2.trans (p.H_subadditive W _)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hl, hsum]

include hN hU hu hw hsize in
/-- Every individual conditional entropy deficit is nonnegative. -/
theorem block_nonneg (a : Fin b) :
    0 ≤ d * log ((N-q : ℕ) : ℝ) -
      p.H (fun x => W x a) (fun x => ((C x,U x),S x)) := by
  have hpos : (0:ℝ) < ((N-q : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N-q by omega)
  have hcode := p.H_le_const (fun x => W x a) (fun x => ((C x,U x),S x))
    (fun c => Fintype.piFinset (fun _ : Fin d => c.2 \ univ.image c.1.2))
    (K := (N-q)^d) (fun x => Fintype.mem_piFinset.mpr (hw x a))
    (fun x => by rw [Fintype.card_piFinset_const, residual_size S U hN hU hu])
  rw [Nat.cast_pow, log_pow] at hcode
  exact sub_nonneg.mpr hcode

omit [Fintype Ω] [DecidableEq α] in
/-- Choose one index controlling two costs simultaneously. The free
coefficient t determines how strongly the deficit is penalized. -/
theorem select_cost (score deficit : Fin b → ℝ) {L s t R : ℝ}
    (hb : 0 < b) (ht : 0 < t)
    (hfloor : ∀ a, L ≤ score a) (hscore : ∑ a, score a ≤ b*s)
    (hpos : ∀ a, 0 ≤ deficit a) (htot : ∑ a, deficit a ≤ R) :
    ∃ a, score a ≤ s + t*(R/b) ∧ deficit a ≤ (s-L)/t + R/b := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hpen : ∃ a, score a + t*deficit a ≤ s + t*(R/b) := by
    by_contra! h
    have hsum := sum_lt_sum_of_nonempty (s := univ)
      (show (univ : Finset (Fin b)).Nonempty from ⟨⟨0,hb⟩,mem_univ _⟩) (fun a _ => h a)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib,
      ← mul_sum, mul_add, mul_left_comm (b:ℝ) t, mul_div_cancel₀ _ hb'.ne'] at hsum
    exact hsum.not_ge (add_le_add hscore (mul_le_mul_of_nonneg_left htot ht.le))
  obtain ⟨a,ha⟩ := hpen
  refine ⟨a, (le_add_of_nonneg_right (mul_nonneg ht.le (hpos a))).trans ha, ?_⟩
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith only [ha, hfloor a]

include hN hU hu hW hw hsize hent in
/-- There is a block with both a controlled score and little information
loss. R bounds the total conditional deficit including the cost of
requiring disjoint labels across different blocks. -/
theorem reservoir_select (score : Fin b → ℝ) {L s t R : ℝ}
    (hb : 0 < b) (ht : 0 < t)
    (hfloor : ∀ a, L ≤ score a) (hscore : ∑ a, score a ≤ b*s)
    (hR : r + (b:ℝ)*d*(log ((N-q : ℕ) : ℝ) - log ((N-q-b*d : ℕ) : ℝ)) ≤ R) :
    ∃ a, score a ≤ s + t*(R/b) ∧
      d * log ((N-q : ℕ) : ℝ) - p.H (fun x => W x a) (fun x => ((C x,U x),S x)) ≤
        (s-L)/t + R/b := by
  have hsum := (p.reservoir_bounds U W S C hN hU hu hW hw hsize hent).2
  exact select_cost score _ hb ht hfloor hscore (p.block_nonneg U W S C hN hU hu hw hsize)
    (hsum.trans hR)

end
end AMQ.Law
