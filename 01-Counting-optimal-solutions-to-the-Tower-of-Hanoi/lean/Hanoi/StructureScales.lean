module
public import Hanoi.StructureWindow
public import Hanoi.PolynomialError

/-! Uniform scales for the two interval lengths. The parameter d is a
small positive fraction of k. Every polynomial in the disk count needed
here fits inside a fixed number of factors of 2^d. -/

@[expose] public section
namespace Hanoi.Structure

variable {p q k d x y a b e n r : Nat}

private theorem width_pos (hp : 3 ≤ p) (h : Nat) : 0 < width p h := by
  have := copies_pos (show 4 ≤ p+1 by omega) h
  unfold copies at this
  unfold width
  rwa [show p+1-4 = p-3 by omega, show h+(p+1)-4 = h+p-3 by omega] at this

theorem start_mono (hp : 3 ≤ p) (le : a ≤ b) : start p a ≤ start p b := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step h _ ih =>
    rw [Nat.succ_eq_add_one,start_succ hp]
    exact Nat.le_trans ih (Nat.le_add_right ..)

theorem stage_low (hp : 3 ≤ p) (le : a < b) (hb : start p b ≤ n) :
    2^a ≤ frameStewart p n := by
  have h := Nat.le_trans (start_mono hp (show a+1 ≤ b from le)) hb
  apply Nat.le_trans _ (frameStewart_monotone hp h)
  rw [start_succ hp,(frameStewart_lengthFormula _ hp).2.2 a _ (Nat.le_refl _)]
  have := Nat.mul_le_mul_right (2^a) (width_pos hp a)
  rw [Nat.one_mul] at this
  omega

theorem stage_high (hp : 3 ≤ p) (hr : r ≤ width p k) :
    frameStewart p (start p k+r) ≤ (start p k+r)*2^k := by
  have h := frameStewart_stage_slope hp hr (Nat.zero_le _)
  rwa [(frameStewart_lengthFormula _ hp).1,Nat.zero_add,Nat.sub_zero] at h

private theorem marked (hp : 3 ≤ p) (k : Nat) :
    (p-2) * start p k = k * width p k := by
  have H := width_mul (show 4 ≤ p+1 by omega) k
  have ew : width (p+1) k = start p (k+1) := by
    unfold width start
    rw [show p+1-3 = p-2 by omega,show k+(p+1)-3 = k+1+p-3 by omega]
  have ec : copies (p+1) k = width p k := by
    unfold width copies
    rw [show p+1-4 = p-3 by omega,show k+(p+1)-4 = k+p-3 by omega]
  rw [ew,ec,start_succ hp,show p+1-3 = p-2 by omega,
    show k+(p+1)-3 = k+(p-2) by omega,Nat.mul_add,Nat.add_mul] at H
  omega

private theorem grow (hq : 4 ≤ q) (k t : Nat) :
    start q (k+t) ≤ start q k + t * width q (k+t) := by
  obtain ⟨q,rfl⟩ : ∃ a, q = a+1 := ⟨q-1,by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have H := width_add (show 3 ≤ q by omega) (k+t)
    have hw : width (q+1) (k+t) ≤ width (q+1) (k+t+1) := by omega
    rw [← Nat.add_assoc,start_succ (by omega),Nat.succ_mul]
    have := Nat.mul_le_mul_left t hw
    omega

private theorem binom_le (k r : Nat) : binom k r ≤ (k+1)^r := by
  induction k generalizing r with
  | zero => cases r <;> simp [binom]
  | succ k ih =>
    cases r with
    | zero => simp [binom]
    | succ r =>
      rw [binom,Nat.pow_succ]
      have a := ih (r+1)
      rw [Nat.pow_succ] at a
      have b := Nat.pow_le_pow_left (Nat.le_succ (k+1)) r
      refine Nat.le_trans (Nat.add_le_add (ih _) a) ?_
      rw [Nat.add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ b

/-- The outside threshold J = N_q(k−36d) is close enough to the
upper boundary N_q(k+4d) for the lower bound on the large group to
supply the difference. -/
structure Scale (q k d : Nat) : Prop where
  large : 5 ≤ d
  room : 40*d ≤ k
  size : start (q+1) (k+2)+1 ≤ 2^d
  close : 16 * start q (k+4*d) ≤ 16 * start q (k-36*d) + start q (k+4*d)

theorem scales (hq : 4 ≤ q) : ∃ K, ∀ k, K ≤ k → ∃ d, Scale q k d := by
  let w := 1024*q
  obtain ⟨D,hD⟩ := polynomial_error ((3*w)^(q-1)) (q-1) 2
  refine ⟨(D+5)*w,?_⟩
  intro k hk
  let d := k/w
  have pos : 0 < w := by unfold w; omega
  have hd : D+5 ≤ d := (Nat.le_div_iff_mul_le pos).mpr hk
  have low : w*d ≤ k := Nat.mul_div_le _ _
  have high : k < w*(d+1) := Nat.lt_mul_div_succ k pos
  have order : 40*d ≤ k := by
    have enough := Nat.mul_le_mul_right d (show 40 ≤ w by unfold w; omega)
    omega
  refine ⟨d,by omega,order,?_,?_⟩
  · have le : k+2+(q+1)-3+1 ≤ 3*w*d := by
      have extra := Nat.mul_le_mul_left w (show 1 ≤ d by omega)
      have := show q ≤ w by unfold w; omega
      rw [Nat.mul_one] at extra
      rw [Nat.mul_succ] at high
      rw [Nat.mul_assoc]
      omega
    have bound : start (q+1) (k+2) ≤ (3*w*d)^(q-1) := by
      unfold start
      rw [show q+1-2 = q-1 by omega]
      exact Nat.le_trans (binom_le _ _) (Nat.pow_le_pow_left le _)
    rw [Nat.mul_pow] at bound
    have big := hD d (by omega)
    have nz := Nat.two_pow_pos d
    omega
  · let s := k+4*d
    have mark := marked (by omega : 3 ≤ q) s
    have step : q*(16*(40*d)) ≤ s := by
      unfold w at low
      rw [Nat.mul_assoc] at low
      rw [show q*(16*(40*d)) = 640*(q*d) by rw [← Nat.mul_assoc 16]; ac_rfl]
      unfold s
      omega
    have h₁ := Nat.mul_le_mul_right (width q s) step
    have h₂ := Nat.mul_le_mul_right (start q s) (show q-2 ≤ q by omega)
    rw [Nat.mul_assoc q, Nat.mul_assoc 16] at h₁
    have bound : 16*(40*d * width q s) ≤ start q s :=
      Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < q)
    have gr := grow hq (k-36*d) (40*d)
    rw [show k-36*d+40*d = s by unfold s; omega] at gr
    change 16 * start q s ≤ _ + start q s
    omega

theorem Scale.group (h : Scale q k d) (hq : 4 ≤ q)
    (stage : n+1 = start (q+1) (k+1) + r)
    (upper : n-b < start q (k+4*d)) :
    start (q+1) (k-8*d) ≤ b := by
  have hd := h.large
  have hk := h.room
  have hp : 3 ≤ q+1 := by omega
  have hq' : 3 ≤ q := by omega
  have close := h.close
  have lo := start_mono hq' (show k-36*d ≤ k by omega)
  have hi := start_mono hq' (show k ≤ k+1 by omega)
  have middle := start_mono hp (show k-8*d ≤ k-1 by omega)
  have prev := start_add hq' (k-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at prev
  rw [start_add hq'] at stage
  omega

theorem Scale.cap (h : Scale q k d) (hq : 4 ≤ q) (low : start q (k+1) ≤ 8*(n-b)) :
    start q (k+4*d) ≤ n-b + start q (k-36*d) := by
  have close := h.close
  have lo := start_mono (by omega : 3 ≤ q) (show k-36*d ≤ k+1 by omega)
  omega

end Hanoi.Structure
end
