module

public import AMQ.Fixed
public import AMQ.Select

@[expose] public section

/-!
# Finding a common removal count for a successful step

The integer case uses the supporting line at a jump. For a block the
target satisfies a linear recursion. In both cases, first locate an event
with slack in the next inequality and then restrict the jump sizes to
an interval. The largest attained size in that interval works throughout.
-/

namespace AMQ

noncomputable section

open scoped Classical
open Finset Real

/-- The remaining lower bound at depth h, in nats per unit capacity. -/
def target (single : Bool) (h : ℕ) (s : ℝ) : ℝ :=
  if single then 1 - exp (-(h:ℝ)*s) else 1 - ((1+s)^h)⁻¹

@[simp] theorem target_zero (single : Bool) (s : ℝ) : target single 0 s = 0 := by
  cases single <;> simp [target]

theorem target_nonneg (single : Bool) (h : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ target single h s := by
  unfold target
  split
  · exact sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg _)) hs))
  · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

theorem target_lt_one (single : Bool) (h : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    target single h s < 1 := by
  unfold target
  split <;> exact sub_lt_self _ (by positivity)

theorem target_single_step (h : ℕ) (s : ℝ) :
    target true (h+1) s = 1 - exp (-s)*(1-target true h s) := by
  simp only [target, ↓reduceIte, sub_sub_cancel, ← exp_add, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem target_block_step (h : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    target false (h+1) s = target false h s + s*(1-target false (h+1) s) := by
  have hh : 0 < 1+s := by positivity
  have he : (1+s)*((1+s)^(h+1))⁻¹ = ((1+s)^h)⁻¹ := by
    rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  simp only [target, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
  linarith only [he]

/-- Tolerance allowed in the two conditional means. -/
def jumpError (C δ : ℝ) : ℝ := δ / (3*(C+1))

/-- Maximum number of blocks charged in one step. -/
def jumpCap (s₀ C : ℝ) : ℕ := ⌈2*(C+1)/s₀⌉₊

/-- Lower bound on the mass that survives both selections. -/
def jumpProb (s₀ C δ : ℝ) : ℝ :=
  (δ/3 / (2*(C+1))) / ((⌊(2*(C+1)/s₀) / (δ/(12*C))⌋₊:ℝ) + 1)

variable {s₀ C s δ z R l : ℝ}

theorem jumpError_pos (hC : 1 ≤ C) (hδ : 0 < δ) : 0 < jumpError C δ := by
  have : 0 < C := by linarith
  unfold jumpError
  positivity

theorem jumpProb_pos (s₀ : ℝ) (hC : 1 ≤ C) (hδ : 0 < δ) :
    0 < jumpProb s₀ C δ := by
  have : 0 < C := by linarith
  unfold jumpProb
  positivity

private theorem slope_bounds (hs : 0 ≤ s) (y r : ℝ) :
    0 ≤ slope s y r ∧ slope s y r ≤ s := by
  unfold slope
  split_ifs with h h'
  · exact ⟨hs,le_rfl⟩
  · exact ⟨sub_nonneg.mpr h'.2.le, by linarith⟩
  · exact ⟨le_rfl,hs⟩

/-- A single linear score works for all possible jumps. A stopped
integer jump cannot have a negative score. -/
private theorem supporting (single : Bool) (h : ℕ) (hs : 0 ≤ s) {d : ℕ}
    (hone : single = true → d = 1) {r : ℝ} (hr : r ≤ target single (h+1) s) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ ∀ j : ℕ,
      target single (h+1) s + t*(r-j/(d:ℝ)) ≤
        max (s*(1-j/(d:ℝ)) + target single h s) r := by
  cases single with
  | false =>
    refine ⟨s,hs,le_rfl,fun j => le_trans ?_ (le_max_left _ _)⟩
    linarith only [target_block_step h hs, mul_le_mul_of_nonneg_left hr hs]
  | true =>
    let y := target true h s
    obtain ⟨ht,ht'⟩ := slope_bounds hs y r
    refine ⟨slope s y r,ht,ht',fun j => ?_⟩
    rw [hone rfl, Nat.cast_one, div_one, target_single_step]
    have hstep := first_jump (p := r) j hs
      (target_nonneg true h hs) (target_lt_one true h hs)
    refine hstep.trans ?_
    split
    · exact le_max_left _ _
    · exact (min_le_left _ _).trans (le_max_right _ _)

variable {Ω : Type} [Fintype Ω] (p : Law Ω) {d : ℕ}

private theorem jump_gap (single : Bool) (h : ℕ) (hs : 0 ≤ s) (hC : 1 ≤ C) (hsC : s ≤ C)
    (hδ : 0 < δ) (hone : single = true → d = 1) (f : Ω → ℝ) (e : Ω → ℕ)
    (hz : R+z ≤ target single (h+1) s - δ) (hl : -1 ≤ l) (hlz : l ≤ z) (hR : -C ≤ R)
    (hf : ∀ i, l ≤ f i) (havg : p.avg f ≤ z + jumpError C δ)
    (he : p.avg (fun i => e i / (d:ℝ)) ≤ R+l + jumpError C δ) :
    ∃ E : Ω → Prop, δ/3 / (2*(C+1)) ≤ p.prob E ∧
      ∀ i, E i → R - s*(1-e i/(d:ℝ)) + f i ≤ target single h s - δ/3 := by
  let v := target single (h+1) s
  let r := R+l
  let x (i : Ω) := e i / (d:ℝ)
  have hv : v ≤ 1 := (target_lt_one _ _ hs).le
  have hr : r ≤ v := by unfold v r; linarith only [hlz,hz,hδ]
  obtain ⟨t,ht,hts,hstep⟩ := supporting single h hs hone hr
  let gap (i : Ω) := R + f i - v + t*(x i - r)
  have htc := hts.trans hsC
  have hlow (i : Ω) : -(2*(C+1)) ≤ gap i := by
    have h₁ : -1 ≤ x i - r := by
      have hx : 0 ≤ x i := by unfold x; positivity
      linarith only [hv,hr,hx]
    unfold gap
    linarith only [htc, mul_le_mul_of_nonneg_left h₁ ht, hv,hR,hf i,hl]
  have hsmall : p.avg gap ≤ -2*(δ/3) := by
    have hη : (C+1)*jumpError C δ = δ/3 := by
      unfold jumpError
      rw [← div_div, mul_div_cancel₀ _ (by linarith : C+1 ≠ 0)]
    have h₁ : t*(p.avg x-r) ≤ C*jumpError C δ :=
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr he) ht).trans
        (mul_le_mul_of_nonneg_right htc (jumpError_pos hC hδ).le)
    unfold gap
    rw [p.avg_add,p.avg_sub,p.avg_add,p.avg_const,p.avg_const,p.avg_mul,p.avg_sub,p.avg_const]
    change R + z ≤ v - δ at hz
    linarith only [havg,hz,h₁,hη]
  refine ⟨fun i => gap i ≤ -(δ/3), p.prob_violation gap (by linarith) (by positivity)
    hlow hsmall, fun i hi => ?_⟩
  change gap i ≤ -(δ/3) at hi
  unfold gap at hi
  have hst : v + t*(r-x i) ≤ max (s*(1-x i) + target single h s) r := hstep (e i)
  have hh : R + f i + δ/3 ≤ max (s*(1-x i) + target single h s) r :=
    le_trans (by linarith only [hi]) hst
  rcases le_max_iff.mp hh with hleft | hright
  · change R - s*(1-x i) + f i ≤ _
    linarith only [hleft]
  · unfold r at hright
    linarith only [hright,hf i,hδ]

/-- Select a positive-mass subevent with a common upper bound on the
number of removals. The constants are independent of the stage count,
the block size and the sample space. -/
theorem jump_step (single : Bool) (h : ℕ) (hs₀ : 0 < s₀) (hC : 1 ≤ C)
    (hs : s₀ ≤ s) (hsC : s ≤ C) (hδ : 0 < δ)
    (hd : 0 < d) (hone : single = true → d = 1) (f : Ω → ℝ) (e : Ω → ℕ)
    (hz : R+z ≤ target single (h+1) s - δ) (hl : -1 ≤ l) (hlz : l ≤ z) (hR : -C ≤ R)
    (hf : ∀ i, l ≤ f i) (havg : p.avg f ≤ z + jumpError C δ)
    (he : p.avg (fun i => e i / (d:ℝ)) ≤ R+l + jumpError C δ) :
    ∃ (E : Ω → Prop) (j : ℕ), jumpProb s₀ C δ ≤ p.prob E ∧ j ≤ jumpCap s₀ C * d ∧
      ∀ i, E i → e i ≤ j ∧ R - s*(1-j/(d:ℝ)) + f i ≤ target single h s - δ/4 := by
  have hs' := hs₀.le.trans hs
  have hc : 0 < C := by linarith only [hC]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨E,hE,hgood⟩ := jump_gap p single h hs' hC hsC hδ hone f e hz hl hlz hR hf havg he
  let x (i : Ω) := e i / (d:ℝ)
  have hx (i : Ω) (hi : E i) : 0 ≤ x i ∧ x i ≤ 2*(C+1)/s₀ := by
    have hx₀ : 0 ≤ x i := by unfold x; positivity
    refine ⟨hx₀, (le_div_iff₀ hs₀).mpr ?_⟩
    have hi' : R - s*(1-x i) + f i ≤ target single h s - δ/3 := hgood i hi
    linarith only [hi', target_lt_one single h hs', hf i,hl,hR,hδ,hsC,
      mul_le_mul_of_nonneg_right hs hx₀]
  obtain ⟨F,lo,hsub,hF,_,_,hlo⟩ := p.select_interval E x (by positivity) hE hx
    (show 0 < δ/(12*C) by positivity)
  rw [sub_zero] at hF
  have hne : (univ.filter F).Nonempty := by
    have hp := (jumpProb_pos s₀ hC hδ).trans_le hF
    by_contra! hempty
    rw [Law.prob,hempty,sum_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨a,ha,hmax⟩ := exists_max_image _ e hne
  have ha' := (mem_filter.mp ha).2
  refine ⟨F,e a,hF,?_,fun i hi => ⟨hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩),?_⟩⟩
  · have hb : x a ≤ jumpCap s₀ C := (hx a (hsub a ha')).2.trans (Nat.le_ceil _)
    exact_mod_cast (div_le_iff₀ hd').mp hb
  · have hstep : R - s*(1-x i) + f i ≤ target single h s - δ/3 := hgood i (hsub i hi)
    have hx' : x a - x i ≤ δ/(12*C) := by linarith only [(hlo i hi).1,(hlo a ha').2]
    have hsmall : s*(x a - x i) ≤ δ/12 := by
      calc
        _ ≤ s*(δ/(12*C)) := mul_le_mul_of_nonneg_left hx' hs'
        _ ≤ C*(δ/(12*C)) := mul_le_mul_of_nonneg_right hsC (by positivity)
        _ = _ := by rw [← div_div, mul_div_cancel₀ _ hc.ne']
    change R - s*(1-x a) + f i ≤ _
    linarith only [hstep,hsmall]

/-- Tolerance, surviving probability and upper bound on the score in the
single-stage argument with an unbounded step size. -/
def largeError (δ : ℝ) := δ/4
def largeProb (δ : ℝ) := δ/8
def largeCap (δ : ℝ) : ℕ := ⌈12/δ⌉₊

theorem largeError_pos (hδ : 0 < δ) : 0 < largeError δ := by
  unfold largeError
  positivity

theorem largeProb_pos (hδ : 0 < δ) : 0 < largeProb δ := by
  unfold largeProb
  positivity

/-- If the initial charge is below one, a positive-mass event has both a
bounded score and strictly fewer removals than insertions. This estimate
does not involve the step size. -/
theorem large_jump (hδ : 0 < δ) (hδ' : δ ≤ 1) (f : Ω → ℝ) (e : Ω → ℕ)
    (hz : R+z ≤ 1-δ) (hl : -1 ≤ l) (hlz : l ≤ z) (hR : -1 ≤ R)
    (hf : ∀ i, l ≤ f i) (havg : p.avg f ≤ z + largeError δ)
    (he : p.avg (fun i => e i / (d:ℝ)) ≤ R+l + largeError δ) :
    ∃ E : Ω → Prop, largeProb δ ≤ p.prob E ∧
      ∀ i, E i → e i / (d:ℝ) ≤ 1-δ/4 ∧ f i ≤ largeCap δ := by
  let x (i : Ω) := e i / (d:ℝ)
  let g (i : Ω) := x i + (δ/12)*(1+f i)
  have hx (i : Ω) : 0 ≤ x i := by unfold x; positivity
  have hy (i : Ω) : 0 ≤ (δ/12)*(1+f i) :=
    mul_nonneg (by positivity) (by linarith only [hf i,hl])
  have hg (i : Ω) : -1 ≤ g i :=
    le_trans (by norm_num : (-1:ℝ) ≤ 0) (add_nonneg (hx i) (hy i))
  have hf' : 1 + p.avg f ≤ 3 := by
    unfold largeError at havg
    linarith only [hz,havg,hδ,hR]
  have ha : p.avg g ≤ 1-δ/4-δ/4 := by
    unfold g
    rw [p.avg_add,p.avg_mul,p.avg_add,p.avg_const]
    change p.avg x ≤ R+l+δ/4 at he
    linarith only [he,hz,hlz,mul_le_mul_of_nonneg_left hf' (show 0 ≤ δ/12 by positivity)]
  have hp := p.prob_low g hg (by linarith only [hδ']) ha
  refine ⟨fun i => g i ≤ 1-δ/4, le_trans ?_ hp, fun i hi => ?_⟩
  · unfold largeProb
    rw [le_div_iff₀ (by linarith only [hδ'] : 0 < 1-δ/4+1)]
    nlinarith only [sq_nonneg δ]
  · change x i + (δ/12)*(1+f i) ≤ 1-δ/4 at hi
    refine ⟨(le_add_of_nonneg_right (hy i)).trans hi, le_trans ?_ (Nat.le_ceil (12/δ))⟩
    rw [le_div_iff₀ hδ]
    linarith only [hi,hx i,hδ]

end
end AMQ
