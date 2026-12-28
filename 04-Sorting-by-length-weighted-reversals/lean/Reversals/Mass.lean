module

public import Reversals.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The weighted geometric sum, uniformly through exponent one -/
@[expose] public section
noncomputable section
namespace Reversals.Dyad
open Finset

lemma blg {n : ℕ} (hn : 0 < n) : b (lg n) = n := by
  rw [b, lg, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have h : 0 < Real.log 2 := by linarith [log2low]
  rw [mul_div_cancel₀ _ h.ne', Real.exp_log (by positivity)]

def fall (δ : ℝ) (i : ℕ) := b (-(δ*i))

lemma fall_pos (δ : ℝ) (i : ℕ) : 0 < fall δ i := bp _

lemma fall_le_one {δ : ℝ} (hδ : 0 ≤ δ) (i : ℕ) : fall δ i ≤ 1 := by
  rw [fall, ← b0]
  apply bm
  exact neg_nonpos.mpr (by positivity)

lemma fall_step {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (i : ℕ) :
    δ * fall δ i ≤ 4 * (fall δ i - fall δ (i+1)) := by
  have hstep : fall δ i = b δ * fall δ (i+1) := by
    simp only [fall, ← badd, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have h : b δ ≤ 2 := (bm hd').trans_eq b1
  rw [hstep, ← mul_assoc, ← sub_one_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [blinear hd]) (fall_pos _ _).le

lemma fall_sum_aux {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (h : ℕ) :
    δ * (∑ i ∈ range h, fall δ i) ≤ 4 * (1 - fall δ h) ∧
    δ * (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤
      4 * ((∑ i ∈ range h, fall δ i) - h * fall δ h) := by
  induction h with
  | zero => simp [fall]
  | succ h ih =>
    simp only [sum_range_succ, Nat.cast_succ]
    have h1 := fall_step hd hd' h
    constructor
    · linarith [ih.1]
    · linarith [ih.2, mul_le_mul_of_nonneg_left h1 (show 0 ≤ (h:ℝ)+1 by positivity)]

lemma fall_sum {u δ : ℝ} (hu : 1 ≤ u) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    {h : ℕ} (hh : (h:ℝ) ≤ 2*u) :
    (∑ i ∈ range h, fall δ i) ≤ 4 * window u δ ∧
    (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤ 16 * window u δ ^ 2 := by
  have h1 : (∑ i ∈ range h, fall δ i) ≤ h := by
    simpa using sum_le_sum (s:=range h) (fun i _ => fall_le_one hd i)
  have h2 : (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤ (h:ℝ) * ∑ i ∈ range h, fall δ i := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by
      exact_mod_cast mem_range.mp hi) (fall_pos _ _).le
  have ⟨p,q⟩ := fall_sum_aux hd hd' h
  have x := fall_pos δ h
  have hw := window_ge hu hd hd'
  constructor
  · have hx : (∑ i ∈ range h, fall δ i) / 4 ≤ window u δ :=
      (window_le_iff hd).2 ⟨by linarith, by linarith⟩
    linarith
  · have h0 : (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤ (h:ℝ)^2 := by
      exact h2.trans (by rw [sq]; gcongr)
    have h3 : δ^2 * (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤ 16 := by
      have hm : (0:ℝ) ≤ h * fall δ h := by positivity
      have h4 : δ * (∑ i ∈ range h, ((i:ℝ)+1) * fall δ i) ≤ 4 * ∑ i ∈ range h, fall δ i := by
        linarith
      linarith [mul_le_mul_of_nonneg_left h4 hd]
    unfold window
    split
    · nlinarith
    · rename_i hne
      rw [min_def]
      split
      · nlinarith
      · rw [div_pow, one_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        linarith

lemma mass_rev (a : ℝ) (h : ℕ) :
    mass a h = ∑ j ∈ range h, ((h:ℝ)-j) * b ((1-a)*((h:ℝ)-j)) := by
  unfold mass
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hx := mem_range.mp hi
  rw [show ((↑(h - 1 - i) : ℝ)+1) = (h:ℝ)-i by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring]

lemma b_cost {n : ℕ} (hn : 0 < n) (a z : ℝ) :
    (n:ℝ)^a * b ((1-a)*z) = n * b ((1-a)*(z-lg n)) := by
  conv => lhs; lhs; lhs; rw [← blg hn]
  conv => rhs; lhs; rw [← blg hn]
  rw [← bmul, ← badd, ← badd]
  congr 1
  ring

lemma mass_left_up {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    (n:ℝ)^a * mass a (n.log2+1) ≤ 1000 * scale n a := by
  obtain ⟨h1,h2,h3⟩ := natlog hn
  have hu : 1 ≤ lg n := h1.trans h2
  have hd : 0 ≤ 1-a := by linarith
  have hd' : 1-a ≤ 1 := by linarith
  have hw := window_ge hu hd hd'
  have hh : (↑(n.log2+1):ℝ) ≤ 2*lg n := by push_cast; linarith
  have hg := (fall_sum hu hd hd' hh).1
  rw [mass_rev, Finset.mul_sum, scale, ite_eq_left ha']
  calc
    _ ≤ ∑ j ∈ range (n.log2+1), 2*lg n * (n * (2 * fall (1-a) j)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' : (j:ℝ) ≤ ↑(n.log2+1) := by exact_mod_cast (mem_range.mp hj).le
      rw [mul_left_comm, b_cost (by omega)]
      apply mul_le_mul (by linarith) _ (by apply mul_nonneg (by positivity) (bp _).le) (by linarith)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [fall, ← b1, ← badd]
      apply bm
      have : (↑(n.log2+1) : ℝ) - lg n ≤ 1 := by push_cast; linarith
      nlinarith [mul_le_mul_of_nonneg_left this hd]
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      have hl : 0 ≤ lg n := by linarith
      have hs := mul_le_mul_of_nonneg_left hg (mul_nonneg hl (Nat.cast_nonneg n))
      have h4 : 0 ≤ (lg n) * n * window (lg n) (1-a) := by positivity
      linarith [mul_le_mul_of_nonneg_right ha h4, Nat.cast_nonneg (α:=ℝ) n]

lemma mass_upper {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 2) :
    (n:ℝ)^a * mass a (n.log2+1) ≤ 1000 * scale n a := by
  by_cases hc : a ≤ 1
  · exact mass_left_up hn ha hc
  obtain ⟨h1,h2,_⟩ := natlog hn
  have hh : (↑(n.log2+1):ℝ) ≤ 2*lg n := by push_cast; linarith
  have hg := (fall_sum (h1.trans h2) (show 0 ≤ a-1 by linarith) (by linarith) hh).2
  have hm : mass a (n.log2+1) ≤ 16 * (window (lg n) (a-1))^2 := by
    refine le_trans (sum_le_sum (fun i _ => ?_)) hg
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact bm (by linarith)
  rw [scale, ite_eq_right hc, ite_eq_left ha']
  have hl : 0 ≤ (n:ℝ)^a := by positivity
  linarith [mul_le_mul_of_nonneg_left hm hl, mul_nonneg hl (sq_nonneg (window (lg n) (a-1)))]

private lemma at_least_quarter {x : ℝ} (hx : -2 ≤ x) : 1/4 ≤ b x := by
  have hb : b (-2) = 1/4 := by
    rw [bneg, show (2:ℝ) = 1+1 by norm_num, badd, b1]
    norm_num
  exact hb.ge.trans (bm hx)

private lemma head_size {n : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    ⌈window (lg n) δ / 4⌉₊ ≤ n.log2 := by
  obtain ⟨h1, _, h3⟩ := natlog hn
  exact Nat.ceil_le.mpr (by linarith [window_le (lg n) δ])

private lemma head_bound {δ : ℝ} (hd : 0 ≤ δ) {u : ℝ} {i : ℕ}
    (hi : i < ⌈window u δ / 4⌉₊) : δ * i ≤ 1 / 4 ∧ (i:ℝ) ≤ u/4 := by
  have h := Nat.lt_ceil.mp hi
  exact ⟨by linarith [window_mul (u:=u) hd, mul_le_mul_of_nonneg_left h.le hd],
    by linarith [window_le u δ]⟩

lemma mass_left_low {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    scale n a ≤ 1000 * ((n:ℝ)^a * mass a n.log2) := by
  obtain ⟨h1,h2,h3⟩ := natlog hn
  have hu : 1 ≤ lg n := h1.trans h2
  have hd : 0 ≤ 1-a := by linarith
  have hd' : 1-a ≤ 1 := by linarith
  have hw := window_ge hu hd hd'
  let t := ⌈window (lg n) (1-a) / 4⌉₊
  have ht : window (lg n) (1-a) / 4 ≤ t := Nat.le_ceil _
  have hm : (t:ℝ) * (lg n / 4 * ((n:ℝ) * (1/4))) ≤ (n:ℝ)^a * mass a n.log2 := by
    rw [mass_rev, Finset.mul_sum, ← nsmul_eq_mul, ← card_range t, ← sum_const]
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg
      (range_mono (head_size hn (1-a))) (fun i hi _ => ?_))
    · have ⟨ht1,ht2⟩ := head_bound hd (mem_range.mp hi)
      rw [mul_left_comm ((n:ℝ)^a), b_cost (by omega)]
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (at_least_quarter ?_)
        (by positivity)) (by positivity) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h3 hd]
    · have hi' : (i:ℝ) ≤ n.log2 := by exact_mod_cast (mem_range.mp hi).le
      exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (bp _).le)
  rw [scale, ite_eq_left ha']
  have hprod : 1 ≤ lg n * window (lg n) (1-a) := one_le_mul_of_one_le_of_one_le hu hw
  have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ lg n * n by positivity)
  have htl : 0 ≤ (n:ℝ) := by positivity
  linarith [mul_le_mul_of_nonneg_left hprod htl, mul_le_mul_of_nonneg_right ha'
    (show 0 ≤ (n:ℝ) * lg n * window (lg n) (1-a) by positivity)]

private lemma triangle (t : ℕ) :
    (t:ℝ)^2 ≤ 8 * ∑ i ∈ range t, ((i:ℝ)+1) * (1/4) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith

lemma mass_low {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) :
    scale n a ≤ 1000 * ((n:ℝ)^a * mass a n.log2) := by
  by_cases hc : a ≤ 1
  · exact mass_left_low hn ha hc
  obtain ⟨h1,h2,h3⟩ := natlog hn
  have hu : 1 ≤ lg n := h1.trans h2
  have hd : 0 ≤ a-1 := by linarith
  have hd' : a-1 ≤ 1 := by linarith
  have hw := window_ge hu hd hd'
  let t := ⌈window (lg n) (a-1) / 4⌉₊
  have ht : window (lg n) (a-1) / 4 ≤ t := Nat.le_ceil _
  have hm : (t:ℝ)^2 ≤ 8 * mass a n.log2 := by
    apply le_trans (triangle t)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold mass
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg
      (range_mono (head_size hn (a-1))) (fun i _ _ => ?_))
    · have ⟨ht1,_⟩ := head_bound hd (mem_range.mp hi)
      exact mul_le_mul_of_nonneg_left (at_least_quarter (by linarith)) (by positivity)
    · exact mul_nonneg (by positivity) (bp _).le
  rw [scale, ite_eq_right hc, ite_eq_left (by linarith : a ≤ 2), mul_left_comm (1000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity) ht 2
  nlinarith [sq_nonneg (t:ℝ)]

end Reversals.Dyad
end
end
