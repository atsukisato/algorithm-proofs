module

public import AMQ.Coding
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# Comparing a deletion letter with a fresh tail letter

The predictor for the deletion letter is smoothed by adding a constant
to each weight. Tilting the uniform reference law by its log score avoids
a dependence on the logarithm of the universe size.
-/

namespace AMQ.Law
noncomputable section
open scoped Classical
open Real Finset

private theorem exp_tilt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : 2*t ≤ 1) :
    exp (t*x) ≤ 1 + t*x + 16*t^2 * exp x := by
  have h0 := add_one_le_exp (-(t*x))
  rw [exp_neg] at h0
  have h1 := mul_le_mul_of_nonneg_right h0 (exp_pos (t*x)).le
  rw [inv_mul_cancel₀ (exp_pos (t*x)).ne'] at h1
  have h2 : x^2 ≤ 16 * exp (x/2) := by
    have hm : x ≤ 4 * exp (x/4) := by linarith [add_one_le_exp (x/4)]
    have hh := pow_le_pow_left₀ hx hm 2
    rw [mul_pow, sq (exp _), ← exp_add, show x/4+x/4=x/2 by ring] at hh
    linarith
  have h3 := mul_le_mul h2 (exp_le_exp.mpr (show t*x ≤ x/2 by nlinarith))
    (exp_pos _).le (by positivity)
  rw [mul_assoc, ← exp_add, add_halves] at h3
  nlinarith only [h1, mul_le_mul_of_nonneg_left
    (show exp (t*x)-1 ≤ t*x * exp (t*x) by linarith) (mul_nonneg ht.le hx),
    mul_le_mul_of_nonneg_left h3 (sq_nonneg t)]

variable {Ω A B C : Type} [Fintype Ω] (p : Law Ω)

/-- Conditional log scores satisfy the exponential-moment inequality. -/
theorem H_test (X : Ω → A) (Z : Ω → B) (S : B → Finset A) (g : B → A → ℝ)
    (h : ∀ i, X i ∈ S (Z i)) :
    p.H X Z + p.avg (fun i => g (Z i) (X i)) ≤
      p.avg (fun i => log (∑ a ∈ S (Z i), exp (g (Z i) a))) := by
  let m := fun z => ∑ a ∈ S z, exp (g z a)
  have hm (i : Ω) : 0 < m (Z i) :=
    sum_pos (fun _ _ => exp_pos _) ⟨_, h i⟩
  let q := fun z a => if a ∈ S z then exp (g z a) / m z else 0
  have hn (z a) : 0 ≤ q z a := by
    have h0 : 0 ≤ m z := sum_nonneg fun _ _ => (exp_pos _).le
    unfold q
    split <;> positivity
  have hp (i) : 0 < q (Z i) (X i) := by
    simp only [q, h i, ↓reduceIte]
    exact div_pos (exp_pos _) (hm i)
  have ht (z) (hz : z ∈ univ.image Z) : ∑ a ∈ univ.image X, q z a ≤ 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    unfold q
    rw [← sum_filter]
    have hs : (univ.image X).filter (fun a => a ∈ S (Z i)) ⊆ S (Z i) :=
      fun _ ha => (mem_filter.mp ha).2
    apply (sum_le_sum_of_subset_of_nonneg hs (fun a _ _ =>
      (div_pos (exp_pos (g (Z i) a)) (hm i)).le)).trans
    simp only [div_eq_mul_inv, ← sum_mul]
    exact (mul_inv_cancel₀ (hm i).ne').le
  have ht' := p.H_cross X Z q hn hp ht
  apply (add_le_add_left ht' _).trans
  rw [← avg_add]
  refine p.avg_mono fun i => ?_
  simp only [q, h i, ↓reduceIte, log_div (exp_pos _).ne' (hm i).ne', log_exp]
  change -(g (Z i) (X i) - log (m (Z i))) + _ ≤ log (m (Z i))
  linarith


private theorem score_cut {x t : ℝ} (hx : 0 ≤ x) (_ht : 0 < t) :
    t*x ≤ 1 + t^2 * exp x := by
  have h : x ≤ 2 * exp (x/2) := by linarith [add_one_le_exp (x/2)]
  have h' := pow_le_pow_left₀ hx h 2
  rw [mul_pow,sq (exp _),← exp_add,add_halves] at h'
  nlinarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg t), sq_nonneg (t*x-2)]

theorem tilt_log [DecidableEq A] {S Y : Finset A} {g : A → ℝ} {t B : ℝ} {d : ℕ}
    (hg : ∀ x, 0 ≤ g x) (hY : Y ⊆ S) (hpos : 0 < Y.card)
    (hd : (S \ Y).card ≤ d) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hB : ∑ x ∈ S, exp (g x) ≤ B) :
    log (∑ x ∈ S, exp (t*g x)) ≤ log S.card +
      t * ((∑ x ∈ Y, g x) / Y.card) + (d+17*t^2*B)/Y.card := by
  have h₁ := sum_le_sum (s := S) fun x _ => exp_tilt (hg x) ht ht'
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h₁
  have h₂ := sum_le_sum (s := S \ Y) fun x _ => score_cut (hg x) ht
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h₂
  have h₃ : ∑ x ∈ S \ Y, exp (g x) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => (exp_pos _).le)).trans hB
  have h₄ : (∑ x ∈ S, exp (t*g x)) ≤
      S.card + t*(∑ x ∈ Y, g x) + (d+17*t^2*B) := by
    have hd' : ((S \ Y).card : ℝ) ≤ d := by exact_mod_cast hd
    have he := sum_sdiff hY (f := g)
    linarith only [h₁,h₂,hd',congrArg (t * ·) he, mul_le_mul_of_nonneg_left hB (sq_nonneg t),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg t)]
  have hys : (Y.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hY
  have hy : (0:ℝ) < Y.card := by exact_mod_cast hpos
  have hs := hy.trans_le hys
  have hp : 0 < ∑ x ∈ S, exp (t*g x) :=
    sum_pos (fun _ _ => exp_pos _) ((card_pos.mp hpos).mono hY)
  have hc := log_le_sub_one_of_pos (div_pos hp hs)
  rw [log_div hp.ne' hs.ne'] at hc
  have hb := (show 0 ≤ ∑ x ∈ S, exp (g x) from sum_nonneg fun _ _ =>
    (exp_pos _).le).trans hB
  have hg' : 0 ≤ ∑ x ∈ Y, g x := sum_nonneg fun _ _ => hg _
  have hpart := div_le_div_of_nonneg_left (show 0 ≤ t*(∑ x ∈ Y, g x) +
    (d+17*t^2*B) by positivity) hy hys
  have hdv := div_le_div_of_nonneg_right h₄ hs.le
  rw [add_div,add_div,div_self hs.ne'] at hdv
  simp only [div_eq_mul_inv] at hc hdv hpart ⊢
  linarith only [hc,hdv,hpart]


variable (X : Ω → A) (Z : Ω → B) (scale : ℝ)

/-- Log of the smoothed conditional weight. -/
def logScore (z : B) (a : A) : ℝ :=
  log (1 + scale * (p.mass (fun x => (Z x,X x)) (z,a) / p.mass Z z))

theorem score_nonneg (hs : 0 < scale) (z : B) (a : A) : 0 ≤ p.logScore X Z scale z a :=
  log_nonneg (le_add_of_nonneg_right (mul_nonneg hs.le
    (div_nonneg (p.mass_nonneg _ _) (p.mass_nonneg _ _))))

theorem score_sum (hs : 0 < scale) (i : Ω) (V : Finset A) :
    ∑ a ∈ V, exp (p.logScore X Z scale (Z i) a) ≤ V.card + scale := by
  let M := p.mass (fun i => (Z i, X i))
  have hm : ∑ a ∈ V, M (Z i,a) ≤ p.mass Z (Z i) := by
    unfold M mass
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simp only [Prod.mk.injEq, ite_and]
    by_cases he : Z j = Z i
    · by_cases hx : X j ∈ V <;> simp [he, hx, p.pos j |>.le]
    simp [he]
  have he (a) : exp (p.logScore X Z scale (Z i) a) =
      1 + scale * (M (Z i,a) / p.mass Z (Z i)) :=
    exp_log (by have := p.mass_nonneg (fun x => (Z x,X x)) (Z i,a)
                have := p.mass_pos Z i
                positivity)
  simp only [he,sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  refine add_le_add_right (mul_le_of_le_one_right hs.le ?_) _
  simp only [div_eq_mul_inv,← sum_mul]
  simpa only [mul_inv_cancel₀ (p.mass_pos Z i).ne'] using
    mul_le_mul_of_nonneg_right hm (inv_pos.mpr (p.mass_pos Z i)).le

theorem score_entropy (hs : 0 < scale) :
    log scale - p.H X Z ≤ p.avg (fun i => p.logScore X Z scale (Z i) (X i)) := by
  rw [← p.avg_const (log scale), H, ← p.avg_sub]
  refine p.avg_mono fun i => ?_
  have hz := p.mass_pos Z i
  have hm := p.mass_pos (fun x => (Z x,X x)) i
  have hq := div_pos hm hz
  have h := log_le_log (mul_pos hs hq)
    (le_add_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num))
  rw [log_mul hs.ne' hq.ne', log_div hm.ne' hz.ne'] at h
  unfold logScore
  linarith


/-- A deletion letter is sampled almost uniformly after revealing a hidden
set S. The next tail letter is drawn uniformly from a large subset of S.
The conditional entropy loss depends on the deficit of the first draw. -/
theorem letter [DecidableEq A] (Y : Ω → A) (D : Ω → C) (proj : C → B)
    (V : B → Finset A) (S : C → Finset A) (U : Ω → Finset A)
    {m r d : ℕ} {t K : ℝ} (hs : 0 < scale) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (hm : 0 < m) (hproj : ∀ i, proj (D i) = Z i)
    (hv : ∀ i, Y i ∈ V (Z i)) (hK : ∀ i, ((V (Z i)).card : ℝ) ≤ K)
    (hx : ∀ i, X i ∈ S (D i)) (hr : ∀ i, (S (D i)).card = r)
    (hu : ∀ i, U i ⊆ S (D i)) (hm' : ∀ i, (U i).card = m)
    (hd : ∀ i, (S (D i) \ U i).card ≤ d)
    (hy : ∀ f : B → A → ℝ, p.avg (fun i => f (Z i) (Y i)) =
      p.avg (fun i => (∑ a ∈ U i, f (Z i) a) / m)) :
    t * (p.H Y Z - p.H X Z) ≤ log r - p.H X D +
      (d + 17*t^2*(r+scale))/m + t*(K/scale) := by
  let g := p.logScore X Z scale
  have hg := p.score_nonneg X Z scale hs
  have hst := p.H_test X D S (fun c a => t*g (proj c) a) hx
  simp only [hproj, avg_mul] at hst
  have hsum (i) : log (∑ a ∈ S (D i), exp (t*g (Z i) a)) ≤ log r +
      t*((∑ a ∈ U i, g (Z i) a)/m) + (d+17*t^2*(r+scale))/m := by
    have hb := p.score_sum X Z scale hs i (S (D i))
    rw [hr] at hb
    simpa only [hr,hm'] using tilt_log (hg (Z i)) (hu i) (by rw [hm']; exact hm)
      (hd i) ht ht' hb
  have hmom := hst.trans (p.avg_mono hsum)
  rw [avg_add, avg_add, avg_const, avg_const, avg_mul, ← hy g] at hmom
  have hnorm (i) : log (∑ a ∈ V (Z i), exp (g (Z i) a)) ≤ log scale + K/scale := by
    have hp : 0 < ∑ a ∈ V (Z i), exp (g (Z i) a) :=
      sum_pos (fun _ _ => exp_pos _) ⟨_,hv i⟩
    have hb := (p.score_sum X Z scale hs i (V (Z i))).trans
      (add_le_add_left (hK i) scale)
    have hh := log_le_sub_one_of_pos (div_pos hp hs)
    rw [log_div hp.ne' hs.ne'] at hh
    have hm1 := div_le_div_of_nonneg_right hb hs.le
    rw [add_div, div_self hs.ne'] at hm1
    unfold g at *
    linarith
  have huh := (p.H_test Y Z V g hv).trans (p.avg_mono hnorm)
  rw [avg_const] at huh
  have hx' := p.score_entropy X Z scale hs
  unfold g at *
  linarith only [hmom, mul_le_mul_of_nonneg_left huh ht.le,
    mul_le_mul_of_nonneg_left hx' ht.le]

end
end AMQ.Law
