module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Concentration on a uniform permutation

Average a function over successive stages of the Fisher–Yates shuffle.
After averaging the first m positions it depends only on the remaining
positions. Averaging preserves the total sum and the transposition
oscillation bound. A scalar exponential inequality controls each stage.
-/
@[expose] public section
namespace PopStack.Shuffle
open Finset
open scoped Classical

variable {n m : ℕ}
abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def Bounded (f : P n → ℝ) (B : ℝ) : Prop :=
  ∀ (π : P n) (a b : Fin n), |f (π * Equiv.swap a b) - f π| ≤ B

private def Ignores (m : ℕ) (f : P n → ℝ) : Prop :=
  ∀ (π σ : P n), (∀ i : Fin n, m ≤ i.val → π i = σ i) → f π = f σ

private def τ (h : m + 1 ≤ n) (i : Fin (m+1)) : P n :=
  Equiv.swap ⟨m,h⟩ (i.castLE h)

private noncomputable def mix (h : m + 1 ≤ n) (f : P n → ℝ) (π : P n) : ℝ :=
  (∑ i, f (π * τ h i)) / ((m : ℝ) + 1)

private theorem swap_conj (σ : P n) (a b : Fin n) :
    Equiv.swap a b * σ = σ * Equiv.swap (σ.symm a) (σ.symm b) := by
  apply Equiv.ext
  intro i
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.eq_symm_apply]
  split
  · simp
  split <;> simp

private theorem mix_bounded (h : m + 1 ≤ n) {f : P n → ℝ} {B : ℝ} (hb : Bounded f B) :
    Bounded (mix h f) B := by
  intro π a b
  unfold mix
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0:ℝ) < m + 1),
    div_le_iff₀' (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  have hp (i : Fin (m+1)) :
      |f (π * Equiv.swap a b * τ h i) - f (π * τ h i)| ≤ B := by
    rw [mul_assoc, swap_conj, ← mul_assoc]
    exact hb _ _ _
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    sum_le_card_nsmul univ _ B (fun i _ => hp i)

private theorem mix_ignores (h : m + 1 ≤ n) {f : P n → ℝ} (hi : Ignores m f) :
    Ignores (m+1) (mix h f) := by
  intro π σ hs
  have hr (i : Fin (m+1)) : (σ.symm (π (i.castLE h))).val < m+1 := by
    by_contra! hh
    have h' := hs _ hh
    rw [Equiv.apply_symm_apply] at h'
    have eq := π.injective h'
    rw [eq] at hh
    exact (not_le_of_gt i.isLt) hh
  let g : Fin (m+1) → Fin (m+1) := fun i => ⟨_, hr i⟩
  have hg : Function.Injective g := by
    intro i j e
    apply Fin.castLE_injective h
    apply π.injective
    apply σ.symm.injective
    have hval := congrArg Fin.val e
    exact Fin.ext hval
  let e := Equiv.ofBijective g ⟨hg, Finite.surjective_of_injective hg⟩
  unfold mix
  congr 1
  apply Fintype.sum_equiv e
  intro i
  apply hi
  intro j hj
  by_cases he : j = (⟨m,h⟩ : Fin n)
  · subst j
    simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left]
    change π (i.castLE h) = σ (σ.symm (π (i.castLE h)))
    rw [Equiv.apply_symm_apply]
  · have hgt : m + 1 ≤ j.val := by
      have : j.val ≠ m := fun heq => he (Fin.ext heq)
      omega
    have hn (l : Fin (m+1)) : j ≠ l.castLE h := by
      intro e'
      subst j
      exact (not_le_of_gt l.isLt) hgt
    simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_of_ne_of_ne he (hn _)]
    exact hs _ hgt

private theorem mix_sum (h : m + 1 ≤ n) (f : P n → ℝ) :
    ∑ π, mix h f π = ∑ π, f π := by
  unfold mix
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have aux (i : Fin (m+1)) : ∑ π : P n, f (π * τ h i) = ∑ π, f π :=
    Equiv.sum_comp (Equiv.mulRight (τ h i)) f
  simp only [aux, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem mix_close (h : m + 1 ≤ n) {f : P n → ℝ} {B : ℝ}
    (hb : Bounded f B) (π : P n) :
    |mix h f π - f π| ≤ B := by
  have hp (i : Fin (m+1)) : |f (π * τ h i) - f π| ≤ B := hb π _ _
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul univ _ B (fun i _ => hp i))
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at he
  unfold mix
  have hpos : 0 < (m:ℝ)+1 := by positivity
  rw [abs_le] at he ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith

private theorem mix_exp (h : m + 1 ≤ n) {f : P n → ℝ} {B : ℝ}
    (hb : Bounded f B) (hB : 2*B ≤ 1) (π : P n) :
    mix h (fun σ => Real.exp (f σ)) π ≤ Real.exp ((2*B)^2) * Real.exp (mix h f π) := by
  let u := mix h f π
  let D := Real.exp ((2*B)^2)
  have hel (i : Fin (m+1)) : Real.exp (f (π * τ h i)) ≤
      (D + (f (π * τ h i) - u)) * Real.exp u := by
    let y := f (π * τ h i)
    have hu : |u - f π| ≤ B := mix_close h hb π
    have hy : |y - f π| ≤ B := hb π _ _
    have ht : |y-u| ≤ 2*B := by
      rw [abs_le] at hu hy ⊢
      constructor <;> linarith
    have hr := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ht.trans hB))).2
    have hs : (y-u)^2 ≤ (2*B)^2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
    rw [show Real.exp (f (π * τ h i)) = Real.exp (y-u) * Real.exp u by
      rw [← Real.exp_add, sub_add_cancel]]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    change Real.exp (y-u) ≤ Real.exp ((2*B)^2) + (y-u)
    linarith [Real.add_one_le_exp ((2*B)^2)]
  have hs := sum_le_sum (s := univ) (fun i _ => hel i)
  simp only [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have he : (∑ i, f (π * τ h i)) = ((m : ℝ)+1) * u := by
    dsimp only [u, mix]
    field_simp
  rw [he, sub_self, add_zero] at hs
  exact (div_le_iff₀' (by positivity : 0 < (m:ℝ)+1)).mpr (by
    rw [← mul_assoc]
    exact hs)

private theorem mix_exp_sum (h : m + 1 ≤ n) {f : P n → ℝ} {B : ℝ}
    (hb : Bounded f B) (hB : 2*B ≤ 1) :
    ∑ π, Real.exp (f π) ≤ Real.exp ((2*B)^2) * ∑ π, Real.exp (mix h f π) := by
  rw [← mix_sum h (fun π => Real.exp (f π)), mul_sum]
  apply sum_le_sum
  intro π _
  exact mix_exp h hb hB π

private theorem iter (f : P n → ℝ) {B : ℝ} (hb : Bounded f B) (hB : 2*B ≤ 1)
    (m : ℕ) (hm : m ≤ n) :
    ∃ g : P n → ℝ, Bounded g B ∧ Ignores m g ∧ (∑ π, g π) = (∑ π, f π) ∧
      ∑ π, Real.exp (f π) ≤ Real.exp (m * (2*B)^2) * ∑ π, Real.exp (g π) := by
  induction m with
  | zero =>
    exact ⟨f, hb, fun π σ h => congrArg f (Equiv.ext fun i => h i (Nat.zero_le _)),
      rfl, by simp⟩
  | succ m ih =>
    obtain ⟨g, hg, hi, hs, he⟩ := ih (by omega)
    refine ⟨mix hm g, mix_bounded hm hg, mix_ignores hm hi,
      (mix_sum hm g).trans hs, he.trans ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mix_exp_sum hm hg hB) (Real.exp_pos _).le

theorem exp_sum (f : P n → ℝ) {B : ℝ} (hb : Bounded f B) (hB : 2*B ≤ 1) :
    ∑ π, Real.exp (f π) ≤ Fintype.card (P n) *
      Real.exp (n * (2*B)^2 + (∑ π, f π) / Fintype.card (P n)) := by
  obtain ⟨g, _, hi, hs, he⟩ := iter f hb hB n le_rfl
  have hc : ∀ π, g π = g 1 := fun π => hi π 1 (fun i hh => (i.isLt.not_ge hh).elim)
  have hpos : 0 < (Fintype.card (P n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← hs]
  simp only [hc, sum_const, card_univ, nsmul_eq_mul] at he ⊢
  rw [mul_div_cancel_left₀ _ hpos.ne', Real.exp_add, mul_left_comm]
  exact he

/-- Uniform one-sided concentration for a score with small mean and bounded
differences under transpositions. The exponent depends only on the tolerance
and the oscillation bound. -/
theorem tail (η B : ℝ) (hη : 0 < η) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ F : P n → ℝ, Bounded F B →
        (∑ π, F π) ≤ (η/4*n)*Fintype.card (P n) →
        ((univ.filter fun π => η*n < F π).card : ℝ) / Fintype.card (P n)
          ≤ Real.exp (-c*n) := by
  let t := min (1 / (2*B)) (η / (16*B^2))
  have ht : 0 < t := by dsimp [t]; positivity
  have h₁ : 2 * (t*B) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (min_le_left (1 / (2*B)) (η / (16*B^2)))
    dsimp only [t]
    linarith
  have h₂ : (2*(t*B))^2 ≤ t*η/4 := by
    have h : t * (16*B^2) ≤ η :=
      (le_div_iff₀ (by positivity : 0 < 16*B^2)).mp (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_left h ht.le]
  refine ⟨t*η/2, by positivity, ?_⟩
  intro n F hb hm
  have hpos : 0 < (Fintype.card (P n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf : Bounded (fun π => t * F π) (t*B) := by
    intro π a b
    rw [← mul_sub, abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hb _ _ _) ht.le
  have he := exp_sum _ hf h₁
  let E := univ.filter (fun π => η*n < F π)
  have hp : (E.card : ℝ) * Real.exp (t*(η*n)) ≤ ∑ π, Real.exp (t * F π) := by
    calc
      _ = ∑ _π ∈ E, Real.exp (t*(η*n)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ E, Real.exp (t * F π) := by
        apply sum_le_sum
        intro π hπ
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mem_filter.mp hπ).2.le ht.le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (Real.exp_pos _).le)
  have hs : (n : ℝ) * (2*(t*B))^2 + (∑ π, t*F π) / Fintype.card (P n) ≤
      -(t*η/2)*n + t*(η*n) := by
    rw [← mul_sum, mul_div_assoc]
    have hm' := (div_le_iff₀ hpos).mpr hm
    linarith [mul_le_mul_of_nonneg_left hm' ht.le,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]
  rw [div_le_iff₀' hpos]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*(η*n)))
  rw [mul_assoc, ← Real.exp_add]
  exact (hp.trans he).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) hpos.le)

end PopStack.Shuffle
end
