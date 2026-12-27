module

public import AMQ.Law
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two posterior draws sharing the same observation

The projection to either draw recovers the original law. An event
impossible under the original coupling can occur under independent
posterior draws with probability at most the conditional mutual information.
-/

namespace AMQ.Law

noncomputable section
open scoped Classical
open Finset Real

variable {Ω A B D : Type} [Fintype Ω]

/-- A pair of samples in the same fibre of the conditioning variable. -/
def Pair (C : Ω → A) := {v : Ω × Ω // C v.1 = C v.2}

instance (C : Ω → A) : Fintype (Pair C) := by
  unfold Pair
  infer_instance

def Pair.left {C : Ω → A} (v : Pair C) : Ω := v.val.1
def Pair.right {C : Ω → A} (v : Pair C) : Ω := v.val.2

omit [Fintype Ω] in
theorem Pair.same {C : Ω → A} (v : Pair C) : C v.left = C v.right := v.property

private theorem sum_pair (C : Ω → A) (g : Ω → Ω → ℝ) :
    (∑ v : Pair C, g v.left v.right) =
    ∑ x, ∑ y, if C x = C y then g x y else 0 := by
  have h := sum_subtype (p := fun v : Ω × Ω => C v.1 = C v.2)
    (F := inferInstanceAs (Fintype (Pair C)))
    (univ.filter (fun v : Ω × Ω => C v.1 = C v.2)) (by simp) (fun v => g v.1 v.2)
  rw [sum_filter, Fintype.sum_prod_type] at h
  exact h.symm

variable (p : Law Ω) (C : Ω → A)

private def kernel (x y : Ω) := p.w x * p.w y / p.mass C (C x)

private theorem kernel_left (x : Ω) :
    (∑ y, if C x = C y then p.kernel C x y else 0) = p.w x := by
  calc
    _ = p.w x * p.mass C (C x) / p.mass C (C x) := by
      rw [show p.w x * p.mass C (C x) =
          ∑ y, p.w x * (if C y = C x then p.w y else 0) by rw [← mul_sum]; rfl,
        sum_div]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : C x = C y
      · simp [kernel, h]
      · simp [h, Ne.symm h]
    _ = _ := mul_div_cancel_right₀ _ (p.mass_pos C x).ne'

private theorem kernel_right (y : Ω) :
    (∑ x, if C x = C y then p.kernel C x y else 0) = p.w y := by
  refine Eq.trans ?_ (p.kernel_left C y)
  refine sum_congr rfl fun x _ => ?_
  by_cases h : C x = C y
  · simp [kernel, h, mul_comm]
  · simp [h, Ne.symm h]

/-- Draw the context once and then two independent samples conditional on it. -/
def pair : Law (Pair C) where
  w v := p.w v.left * p.w v.right / p.mass C (C v.left)
  pos v := div_pos (mul_pos (p.pos _) (p.pos _)) (p.mass_pos C _)
  total := by
    erw [sum_pair C (p.kernel C)]
    simp only [p.kernel_left C, p.total]

theorem pair_avg_left (f : Ω → ℝ) :
    (p.pair C).avg (fun v => f v.left) = p.avg f := by
  unfold avg
  erw [sum_pair C (fun x y => p.kernel C x y * f x)]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = (∑ y, if C x = C y then p.kernel C x y else 0) * f x := by
      simp only [sum_mul, ite_mul, zero_mul]
    _ = _ := by rw [p.kernel_left C]

theorem pair_avg_right (f : Ω → ℝ) :
    (p.pair C).avg (fun v => f v.right) = p.avg f := by
  unfold avg
  erw [sum_pair C (fun x y => p.kernel C x y * f y), sum_comm]
  refine sum_congr rfl fun y _ => ?_
  calc
    _ = (∑ x, if C x = C y then p.kernel C x y else 0) * f y := by
      simp only [sum_mul, ite_mul, zero_mul]
    _ = _ := by rw [p.kernel_right C]

private theorem indicator_mass (X : Ω → B) (b : B) :
    p.mass X b = p.avg (fun x => if X x = b then 1 else 0) := by
  simp only [avg, mass, mul_ite, mul_zero, mul_one]

theorem pair_mass_left (X : Ω → B) (b : B) :
    (p.pair C).mass (fun v => X v.left) b = p.mass X b := by
  rw [indicator_mass, p.indicator_mass]
  exact p.pair_avg_left C (fun x => if X x = b then 1 else 0)

theorem pair_mass_right (X : Ω → B) (b : B) :
    (p.pair C).mass (fun v => X v.right) b = p.mass X b := by
  rw [indicator_mass, p.indicator_mass]
  exact p.pair_avg_right C (fun x => if X x = b then 1 else 0)

theorem pair_H_left (X : Ω → B) (Z : Ω → D) :
    (p.pair C).H (fun v => X v.left) (fun v => Z v.left) = p.H X Z := by
  unfold H
  simp_rw [p.pair_mass_left C Z, p.pair_mass_left C (fun i => (Z i,X i))]
  exact p.pair_avg_left C (fun x => log (p.mass Z (Z x)) -
    log (p.mass (fun i => (Z i,X i)) (Z x,X x)))

theorem pair_H_right (X : Ω → B) (Z : Ω → D) :
    (p.pair C).H (fun v => X v.right) (fun v => Z v.right) = p.H X Z := by
  unfold H
  simp_rw [p.pair_mass_right C Z, p.pair_mass_right C (fun i => (Z i,X i))]
  exact p.pair_avg_right C (fun x => log (p.mass Z (Z x)) -
    log (p.mass (fun i => (Z i,X i)) (Z x,X x)))

/-- Disintegration as an expectation over the right sample of the left
posterior average. No finiteness assumption on the context is needed. -/
theorem pair_avg (g : Ω → Ω → ℝ) :
    (p.pair C).avg (fun v => g v.left v.right) =
    p.avg (fun y => (∑ x, if C x = C y then p.w x * g x y else 0) /
      p.mass C (C y)) := by
  unfold avg
  erw [sum_pair C (fun x y => p.kernel C x y * g x y), sum_comm]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : C x = C y
  · simp only [kernel, he, ↓reduceIte]
    ring
  · simp [he]

/-- Joint mass of observables read from opposite sides of the pair. -/
theorem pair_mass_mixed (X : Ω → B) (Y : Ω → D) (c : A) (x : B) (y : D) :
    (p.pair C).mass (fun v => ((C v.left, Y v.right), X v.left)) ((c,y),x) =
      p.mass (fun i => (C i, X i)) (c,x) * p.mass (fun i => (C i, Y i)) (c,y) /
        p.mass C c := by
  unfold mass
  refine Eq.trans (sum_pair C (fun i j => @ite ℝ (((C i,Y j),X i) = ((c,y),x)) (Classical.propDecidable _) (p.kernel C i j) 0)) ?_
  dsimp only
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : C i = c
  · by_cases hj : C j = c
    · by_cases hY : Y j = y <;> by_cases hX : X i = x <;> simp [kernel, mass, hi, hj, hX, hY]
    · simp [hi, hj, Ne.symm hj]
  · simp [hi]

/-- A forbidden event under q costs at least its probability in relative
entropy from p to q. The codomain of the observables can be infinite. -/
theorem forbidden_event {Ξ : Type} [Fintype Ξ] (q : Law Ξ) (X : Ω → B) (Y : Ξ → B)
    (bad : B → Prop) (h : ∀ i, ¬bad (X i)) (hp : ∀ i, 0 < q.mass Y (X i)) :
    q.avg (fun j => if bad (Y j) then 1 else 0) ≤
    p.avg (fun i => log (p.mass X (X i)) - log (q.mass Y (X i))) := by
  have ht : p.avg (fun i => q.mass Y (X i) / p.mass X (X i)) ≤
      q.avg (fun j => 1 - (if bad (Y j) then 1 else 0)) := by
    unfold avg
    simp only [mass, sum_div, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    calc
      _ = q.w j * (p.mass X (Y j) / p.mass X (Y j)) := by
        rw [show p.mass X (Y j) / p.mass X (Y j) =
            ∑ i, (if X i = Y j then p.w i else 0) / p.mass X (Y j) by
            rw [← sum_div]; rfl, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases he : X i = Y j
        · simp only [mass, he, ↓reduceIte]
          ring
        · simp [he, Ne.symm he]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (q.pos j).le
        by_cases hb : bad (Y j)
        · have hh : p.mass X (Y j) = 0 := by
            refine sum_eq_zero fun i _ => ?_
            exact ite_eq_right (fun he : X i = Y j => h i (he.symm ▸ hb))
          simp [hh, hb]
        · simpa [hb] using div_self_le_one (p.mass X (Y j))
  rw [q.avg_sub, q.avg_const] at ht
  apply le_trans _ (p.avg_mono (f := fun i => 1 - q.mass Y (X i) / p.mass X (X i)) ?_)
  · rw [p.avg_sub, p.avg_const]
    linarith
  · intro i
    have hi := p.mass_pos X i
    have ht := log_le_sub_one_of_pos (div_pos (hp i) hi)
    rw [Real.log_div (hp i).ne' hi.ne'] at ht
    linarith

/-- Relative entropy of the original observables against their posterior
product is the difference of the two conditional entropies. -/
theorem pair_forbidden_ctx (X : Ω → B) (Y : Ω → D) (bad : A → B → D → Prop)
    (h : ∀ i, ¬bad (C i) (X i) (Y i)) :
    (p.pair C).avg (fun v => if bad (C v.left) (X v.left) (Y v.right) then 1 else 0) ≤
    p.H X C - p.H X (fun i => (C i, Y i)) := by
  let J := fun i => ((C i, Y i), X i)
  let K := fun v : Pair C => ((C v.left, Y v.right), X v.left)
  have hpos (i : Ω) : 0 < (p.pair C).mass K (J i) :=
    (p.pair C).mass_pos K ⟨(i,i), rfl⟩
  have he := p.forbidden_event (p.pair C) J K (fun z => bad z.1.1 z.2 z.1.2) h hpos
  apply he.trans
  unfold H
  rw [← p.avg_sub]
  apply p.avg_mono
  intro i
  dsimp only [J,K]
  rw [p.pair_mass_mixed C X Y, Real.log_div (mul_pos
    (p.mass_pos (fun j => (C j,X j)) i) (p.mass_pos (fun j => (C j,Y j)) i)).ne'
      (p.mass_pos C i).ne',
    Real.log_mul (p.mass_pos (fun j => (C j,X j)) i).ne'
      (p.mass_pos (fun j => (C j,Y j)) i).ne']
  linarith

/-- Conditioning on an observable of the right draw discloses nothing
about the left draw once the common context is known. -/
theorem pair_H_cond_left (X : Ω → B) (Y : Ω → D) :
    (p.pair C).H (fun v => X v.left) (fun v => (C v.left, Y v.right)) =
      p.H X C := by
  have hm : (fun v : Pair C => (C v.left, Y v.right)) =
      (fun v : Pair C => (C v.right, Y v.right)) := funext fun v => by rw [v.same]
  unfold H
  rw [← p.pair_avg_left C (fun x => log (p.mass C (C x)) -
    log (p.mass (fun i => (C i,X i)) (C x,X x)))]
  apply avg_congr
  intro v
  dsimp only
  have hY : 0 < p.mass (fun i => (C i,Y i)) (C v.left, Y v.right) := by
    rw [v.same]
    exact p.mass_pos (fun i => (C i,Y i)) v.right
  have hX := p.mass_pos (fun i => (C i,X i)) v.left
  rw [p.pair_mass_mixed C X Y, hm, p.pair_mass_right C (fun i => (C i,Y i)),
    log_div (mul_pos hX hY).ne' (p.mass_pos C v.left).ne', log_mul hX.ne' hY.ne']
  linarith

theorem pair_H_cond_right (X : Ω → B) (Y : Ω → D) :
    (p.pair C).H (fun v => Y v.right) (fun v => (C v.left, X v.left)) =
      p.H Y C := by
  have h := (p.pair C).H_swap (fun v => X v.left) (fun v => Y v.right) (fun v => C v.left)
  rw [chain, chain, pair_H_left, pair_H_cond_left] at h
  have hm : (fun v : Pair C => C v.left) = (fun v : Pair C => C v.right) :=
    funext Pair.same
  have eq : (p.pair C).H (fun v => Y v.right) (fun v => C v.left) = p.H Y C := by
    rw [hm]
    exact p.pair_H_right C Y C
  rw [eq] at h
  linarith

end
end AMQ.Law
