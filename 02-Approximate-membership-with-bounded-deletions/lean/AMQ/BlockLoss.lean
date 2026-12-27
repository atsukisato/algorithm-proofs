module

public import AMQ.TailLoss
public import AMQ.Tilt

@[expose] public section

/-!
# The entire loss of a posterior block replacement

The hidden tail is charged to one entropy increment. For the reserved
block we compare to all ordered draws from its population, allowing
repetitions in this reference distribution.
-/

namespace AMQ.Law

noncomputable section
open scoped Classical
open Finset Real

variable {α Ω A B : Type} [DecidableEq α] [Fintype Ω] {d t N : ℕ}

/-- Counting hits with multiplicity can only increase the score. -/
private theorem hit_count (E : Finset α) (w : Fin d → α) :
    ((E ∩ univ.image w).card : ℝ) ≤ ∑ j, if w j ∈ E then (1 : ℝ) else 0 := by
  rw [sum_boole]
  have he : E ∩ univ.image w = (univ.filter fun j => w j ∈ E).image w := by
    rw [← filter_image (p := fun x => x ∈ E)]
    ext x
    simp only [mem_filter, mem_inter, and_comm]
  rw [he]
  exact_mod_cast card_image_le

private theorem hit_sum {E V : Finset α} (hE : E ⊆ V) :
    (∑ x ∈ V, exp (if x ∈ E then 1 else 0)) =
      V.card + (exp 1 - 1) * E.card := by
  have h (x : α) :
      exp (if x ∈ E then 1 else 0) = 1 + (exp 1 - 1) * (if x ∈ E then 1 else 0) := by
    by_cases hx : x ∈ E <;> simp [hx]
  have hf : V.filter (fun x => x ∈ E) = E := by ext x; simp [hE]
  simp only [h, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole, hf]

private theorem hit_moment {E V : Finset α} (hE : E ⊆ V) (d : ℕ) :
    (∑ w ∈ Fintype.piFinset (fun _ : Fin d => V), exp (E ∩ univ.image w).card) ≤
      ((V.card : ℝ) + (exp 1 - 1) * E.card)^d := by
  rw [← hit_sum hE, sum_pow']
  refine sum_le_sum fun w _ => ?_
  have h := exp_le_exp.mpr (hit_count E w)
  rw [exp_sum] at h
  exact h

private theorem hit_log {E V : Finset α} (hE : E ⊆ V) (hN : 0 < N) (hs : V.card = N)
    (d : ℕ) :
    log (∑ w ∈ Fintype.piFinset (fun _ : Fin d => V), exp (E ∩ univ.image w).card) ≤
      d * log N + (d * (exp 1 - 1) / N) * E.card := by
  have hn : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
  have hh : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp (by norm_num))
  have hpos : 0 < (V.card : ℝ) + (exp 1 - 1) * E.card := by positivity
  have hlog := log_le_sub_one_of_pos (div_pos hpos hn)
  rw [log_div hpos.ne' hn.ne', add_div, div_self hn.ne'] at hlog
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  have hne : (Fintype.piFinset (fun _ : Fin d => V)).Nonempty :=
    ⟨fun _ => x, Fintype.mem_piFinset.mpr (fun _ => hx)⟩
  apply (Real.log_le_log (sum_pos (fun _ _ => exp_pos _) hne) (hit_moment hE d)).trans
  rw [log_pow, ← hs]
  have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) d)
  simp only [div_eq_mul_inv] at hm ⊢
  linarith

variable (p : Law Ω)

/-- Score the intersection with the exceptional set under the conditional
block law. Its support may be restricted to injective blocks. -/
theorem block_overlap (X : Ω → Fin d → α) (Z : Ω → B) (V E : B → Finset α)
    (hX : ∀ i j, X i j ∈ V (Z i)) (hE : ∀ i, E (Z i) ⊆ V (Z i))
    (hN : 0 < N) (hsize : ∀ i, (V (Z i)).card = N) :
    p.H X Z + p.avg (fun i => ((E (Z i) ∩ univ.image (X i)).card : ℝ)) ≤
      d * log N + (d * (exp 1 - 1) / N) * p.avg (fun i => (E (Z i)).card) := by
  have h := p.H_test X Z (fun b => Fintype.piFinset (fun _ => V b))
    (fun b w => (E b ∩ univ.image w).card) (fun i => Fintype.mem_piFinset.mpr (hX i))
  refine h.trans ?_
  rw [← p.avg_mul, ← p.avg_const (d * log N), ← p.avg_add]
  exact p.avg_mono fun i => hit_log (hE i) hN (hsize i) d

omit [DecidableEq α] in
theorem pair_H_cond_block (C : Ω → A) (W : Ω → B) (R : Ω → Finset α) :
    (p.pair C).H (fun z => W z.right) (fun z => ((C z.left,W z.left),R z.right)) =
      p.H W (fun i => (C i,R i)) := by
  have h := p.pair_H_cond_right C W (fun i => (R i,W i))
  rw [chain, chain, p.pair_H_cond_right C W R] at h
  exact add_left_cancel h

variable (C : Ω → A) (W : Ω → Fin d → α) (R : Ω → Finset α)
    (safe : A → (Fin d → α) → Finset α)

/-- Expected count of all rejected labels from the redrawn population. -/
def blockLoss : ℝ :=
  (p.pair C).avg (fun z => ((R z.right \ safe (C z.left) (W z.left)).card : ℝ))

/-- The rejected population splits into the hidden tail and the
intersection with the reserved block. The latter is evaluated under the
posterior given the common context, the right population and the actual
left block. Injectivity is not needed for this inequality. -/
theorem pair_block_loss (Y : Ω → Finset α) (y : Ω → α) (ht : 0 < t)
    (hR : ∀ i, (R i).card = t + d) (hW : ∀ i j, W i j ∈ R i)
    (hY : ∀ i, Y i = R i \ univ.image (W i)) (hm : ∀ i, y i ∈ Y i)
    (hgood : ∀ i, Y i ⊆ safe (C i) (W i)) (hu : p.TailUniform C W Y y t) :
    p.blockLoss C W R safe ≤
      t * (p.H W C - p.H W (fun i => (C i,y i))) +
      (d * log ((t : ℝ) + d) - p.H W (fun i => (C i,R i))) +
      d * (exp 1 - 1) / ((t : ℝ) + d) * p.blockLoss C W R safe := by
  let Z := fun z : Pair C => ((C z.left,W z.left),R z.right)
  let E := fun z : (A × (Fin d → α)) × Finset α => z.2 \ safe z.1.1 z.1.2
  let X := fun z : Pair C => W z.right
  have hres := (p.pair C).block_overlap X Z Prod.snd E
    (fun z => hW z.right) (fun _ => sdiff_subset) (show 0 < t+d by omega)
    (fun z => hR z.right)
  have hcond : (p.pair C).H X Z = p.H W (fun i => (C i,R i)) :=
    p.pair_H_cond_block C W R
  rw [hcond, Nat.cast_add] at hres
  have htail := p.pair_tail_loss C W Y y safe ht hm hgood hu
  have hsplit : p.blockLoss C W R safe =
      (p.pair C).avg (fun z => ((Y z.right \ safe (C z.left) (W z.left)).card : ℝ)) +
      (p.pair C).avg (fun z => ((E (Z z) ∩ univ.image (X z)).card : ℝ)) := by
    rw [← avg_add]
    apply avg_congr
    intro z
    have he : Y z.right \ safe (C z.left) (W z.left) = E (Z z) \ univ.image (X z) := by
      rw [hY]
      ext a
      simp only [E,Z,X,mem_sdiff]
      tauto
    rw [he, ← Nat.cast_add, card_sdiff_add_card_inter]
  have hl : (p.pair C).avg (fun z => ((E (Z z)).card : ℝ)) = p.blockLoss C W R safe := rfl
  rw [hl] at hres
  linarith only [hsplit, htail, hres]

end
end AMQ.Law
