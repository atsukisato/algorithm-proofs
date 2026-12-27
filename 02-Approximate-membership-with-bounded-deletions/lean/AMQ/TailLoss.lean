module

public import AMQ.Couple

@[expose] public section

/-!
# Hidden tail after a posterior replacement

The left draw chooses the actual update. The right draw supplies the
unexposed labels in the new old set. Its next key is uniform on that
tail even after the left draw is observed.
-/

namespace AMQ.Law

noncomputable section
open scoped Classical
open Finset

variable {Ω A B α : Type} [Fintype Ω] (p : Law Ω) (C : Ω → A) (W : Ω → B)
    (Y : Ω → Finset α) (y : Ω → α) {t : ℕ}

/-- The next key, conditioned on the context, block and unordered tail,
is a uniform draw from the tail. -/
def TailUniform (t : ℕ) : Prop :=
  ∀ f : A → B → Finset α → α → ℝ,
    p.avg (fun i => f (C i) (W i) (Y i) (y i)) =
    p.avg (fun i => (∑ a ∈ Y i, f (C i) (W i) (Y i) a) / t)

/-- The conditional expectation identity still holds when the test can
depend arbitrarily on the independent left posterior draw. -/
theorem pair_tail_uniform (hu : p.TailUniform C W Y y t) (g : Ω → α → ℝ) :
    (p.pair C).avg (fun v => g v.left (y v.right)) =
    (p.pair C).avg (fun v => (∑ a ∈ Y v.right, g v.left a) / t) := by
  let G := fun c : A => fun a : α =>
    (∑ i, if C i = c then p.w i * g i a else 0) / p.mass C c
  have ht (T : Finset α) (c : A) :
      (∑ a ∈ T, G c a) / t =
      (∑ i, if C i = c then p.w i * ((∑ a ∈ T, g i a) / t) else 0) / p.mass C c := by
    unfold G
    rw [← sum_div, sum_comm, div_right_comm, sum_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases he : C i = c
    · simp only [he, ↓reduceIte, ← mul_sum, mul_div_assoc]
    · simp [he]
  rw [p.pair_avg C (fun i j => g i (y j)),
    p.pair_avg C (fun i j => (∑ a ∈ Y j, g i a) / t)]
  have h := hu (fun c _ _ a => G c a)
  simp_rw [ht] at h
  exact h

/-- The entire rejected tail is charged to the information gained by
revealing one more label of a random ordering. -/
theorem pair_tail_loss [DecidableEq α] (safe : A → B → Finset α) (ht : 0 < t)
    (hm : ∀ i, y i ∈ Y i)
    (hgood : ∀ i, Y i ⊆ safe (C i) (W i)) (hu : p.TailUniform C W Y y t) :
    (p.pair C).avg (fun z => ((Y z.right \ safe (C z.left) (W z.left)).card : ℝ)) ≤
      t * (p.H W C - p.H W (fun i => (C i,y i))) := by
  let bad := fun c w a => a ∉ safe c w
  let g (i : Ω) (a : α) := @ite ℝ (bad (C i) (W i) a) (Classical.propDecidable _) 1 0
  have h := p.pair_forbidden_ctx C W y bad (fun i hf => hf (hgood i (hm i)))
  change (p.pair C).avg (fun z => g z.left (y z.right)) ≤ _ at h
  rw [p.pair_tail_uniform C W Y y hu g] at h
  have hc (i j : Ω) : (∑ a ∈ Y j, g i a) = ((Y j \ safe (C i) (W i)).card : ℝ) := by
    unfold g
    rw [@sum_boole α ℝ _ (fun a => bad (C i) (W i) a)
      (fun _ => Classical.propDecidable _) (Y j)]
    congr 2
    ext a
    simp [bad]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  apply (le_trans _ (mul_le_mul_of_nonneg_left h ht'.le))
  rw [← avg_mul]
  refine avg_mono _ fun z => ?_
  rw [hc, mul_div_cancel₀ _ ht'.ne']

end
end AMQ.Law
