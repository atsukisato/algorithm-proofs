module

public import AMQ.Law
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Codes for finite conditional laws

Only values actually attained by the random variables enter the sums.
The alphabets and the type of conditioning information may be infinite.
-/

namespace AMQ.Law

noncomputable section

open scoped Classical
open Finset Real

variable {Ω A B : Type} [Fintype Ω] (p : Law Ω)

private theorem image_total (X : Ω → A) : ∑ a ∈ univ.image X, p.mass X a = 1 := by
  simpa only [mul_one, avg_const] using (p.avg_group X (fun _ => 1)).symm

/-- Gibbs' inequality for a subprobability on the observed range. -/
private theorem log_predictor (X : Ω → A) (q : A → ℝ)
    (hp : ∀ i, 0 < q (X i)) (ht : ∑ a ∈ univ.image X, q a ≤ 1) :
    p.avg (fun i => log (q (X i)) - log (p.mass X (X i))) ≤ 0 := by
  rw [p.avg_group X (fun a => log (q a) - log (p.mass X a))]
  calc
    _ ≤ ∑ a ∈ univ.image X, (q a - p.mass X a) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      have hm := p.mass_pos X i
      rw [← Real.log_div (hp i).ne' hm.ne']
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp i) hm)) hm.le
      rwa [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at h
    _ ≤ 0 := by rw [sum_sub_distrib, p.image_total]; exact sub_nonpos.mpr ht

/-- The expected description length of any conditional predictor
dominates conditional entropy. A predictor can put zero mass on unused
letters, but every observed pair must receive positive mass. -/
theorem H_cross (X : Ω → A) (C : Ω → B) (q : B → A → ℝ)
    (hq : ∀ c a, 0 ≤ q c a) (hp : ∀ i, 0 < q (C i) (X i))
    (ht : ∀ c ∈ univ.image C, ∑ a ∈ univ.image X, q c a ≤ 1) :
    p.H X C ≤ p.avg (fun i => -log (q (C i) (X i))) := by
  let Z := fun i => (C i,X i)
  let r := fun z : B × A => p.mass C z.1 * q z.1 z.2
  have hr : ∀ i, 0 < r (Z i) := fun i => mul_pos (p.mass_pos C i) (hp i)
  let : DecidableEq (B × A) := Classical.typeDecidableEq _
  have hsize : ∑ z ∈ univ.image Z, r z ≤ 1 := by
    have hsub : univ.image Z ⊆ univ.image C ×ˢ univ.image X := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_image_of_mem _ hi⟩
    apply (sum_le_sum_of_subset_of_nonneg (f := r) hsub ?_).trans
    · rw [sum_product, ← p.image_total C]
      refine sum_le_sum fun c hc => ?_
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      simp only [r, ← mul_sum]
      exact mul_le_of_le_one_right (p.mass_pos C i).le
        (ht _ (mem_image_of_mem _ (mem_univ i)))
    · exact fun z _ _ => mul_nonneg (p.mass_nonneg C z.1) (hq _ _)
  have h := p.log_predictor Z r hr hsize
  rw [← sub_nonpos, H, ← p.avg_sub]
  refine le_trans (p.avg_mono ?_) h
  intro i
  unfold Z r
  simp only [Real.log_mul (p.mass_pos C i).ne' (hp i).ne']
  linarith

/-- A conditional code needs only a finite list of possible values
for each realization of the conditioning information. -/
theorem H_code (X : Ω → A) (C : Ω → B) (S : B → Finset A)
    (h : ∀ i, X i ∈ S (C i)) :
    p.H X C ≤ p.avg (fun i => Real.log (S (C i)).card) := by
  let q := fun c a => if a ∈ S c then ((S c).card : ℝ)⁻¹ else 0
  have hn (i : Ω) : (0 : ℝ) < (S (C i)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨X i,h i⟩
  have hq (c a) : 0 ≤ q c a := by unfold q; split <;> positivity
  have hp (i) : 0 < q (C i) (X i) := by
    simp only [q, h i, ↓reduceIte]
    exact inv_pos.mpr (hn i)
  have ht (c : B) (hc : c ∈ univ.image C) : ∑ a ∈ univ.image X, q c a ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    unfold q
    rw [← sum_filter]
    have hs : (univ.image X).filter (fun a => a ∈ S (C i)) ⊆ S (C i) :=
      fun _ ha => (mem_filter.mp ha).2
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (inv_pos.mpr (hn i)).le)).trans
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hn i).ne']
  simpa only [q, h, ↓reduceIte, Real.log_inv, neg_neg] using p.H_cross X C q hq hp ht

/-- Uniform bound on the number of conditional codewords. -/
theorem H_le_const (X : Ω → A) (C : Ω → B) (S : B → Finset A) {K : ℕ}
    (h : ∀ i, X i ∈ S (C i)) (hK : ∀ i, (S (C i)).card ≤ K) :
    p.H X C ≤ Real.log K := by
  refine (p.H_code X C S h).trans ?_
  rw [← p.avg_const (Real.log K)]
  refine p.avg_mono fun i => Real.log_le_log ?_ ?_
  · exact_mod_cast Finset.card_pos.mpr ⟨X i,h i⟩
  · exact_mod_cast hK i


end
end AMQ.Law
