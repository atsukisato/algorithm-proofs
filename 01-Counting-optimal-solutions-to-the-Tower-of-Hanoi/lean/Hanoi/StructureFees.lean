module
public import Hanoi.StructureScales

/-! Uniform error estimates for the simultaneous projections. -/

@[expose] public section
namespace Hanoi.Structure

variable {p q k d x y a b e n r T : Nat}

private theorem product (hx : x ≤ 2^a) (hy : y ≤ 2^b) (hexp : a+b ≤ e) :
    x*y ≤ 2^e := by
  apply Nat.le_trans (Nat.mul_le_mul hx hy)
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) hexp

private theorem total (hx : x ≤ 2^a) (hy : y ≤ 2^b) (left : a < e) (right : b < e) :
    x+y ≤ 2^e := by
  have hi : max a b + 1 ≤ e := by omega
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left a b)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right a b)
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [Nat.pow_succ] at h₃
  omega

private theorem pieces (hx : x ≤ 2^a) (hexp : a+1 ≤ e+b) (pos : 0 < e) :
    x / 2^b + 1 ≤ 2^e := by
  have h : x / 2^b ≤ 2^(e-1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.div_mul_le_self _ _)
      (Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (by omega)))
  exact total h (show 1 ≤ 2^0 by decide) (by omega) pos

private theorem cut_price (hp : 3 ≤ p) (lt : a+4 ≤ b) :
    4 * 2^a < frameStewart p (start p b) := by
  have h := stage_low hp (show a+3 < b from lt) (Nat.le_refl _)
  rw [Nat.pow_add] at h
  have := Nat.two_pow_pos a
  omega

private theorem gather_price (hp : 3 ≤ p) (size : start p a + 1 ≤ 2^d) (hexp : d+d+a ≤ e) :
    gatherCost p (start p a) ≤ 2^e := by
  have low := stage_high hp (Nat.zero_le (width p a))
  rw [Nat.add_zero] at low
  have high : frameStewart p (start p a)+1 ≤ (start p a+1)*2^a := by
    rw [Nat.succ_mul]
    have := Nat.two_pow_pos a
    omega
  apply product (Nat.le_trans (Nat.le_succ _) size) _ (show d+(d+a) ≤ e by omega)
  exact Nat.le_trans high (product size (Nat.le_refl _) (Nat.le_refl _))

theorem Scale.price (h : Scale q k d) (hq : 4 ≤ q)
    (stage : n+1 = start (q+1) (k+1)+r) (hr : r ≤ width (q+1) (k+1)) :
    frameStewart (q+1) (n+1) ≤ 2^(k+2*d) := by
  have hp : 3 ≤ q+1 := by omega
  have hd := h.large
  have end' : start (q+1) (k+2) = start (q+1) (k+1) + width (q+1) (k+1) := start_succ hp (k+1)
  have size := h.size
  rw [stage]
  exact Nat.le_trans (stage_high hp hr)
    (product (show start (q+1) (k+1) + r ≤ 2^d by omega) (Nat.le_refl _) (by omega))

theorem Scale.exceeds (h : Scale q k d) (hq : 4 ≤ q)
    (price : T ≤ 2^(k+2*d)) (enough : start q (k+4*d) ≤ n) :
    T + 2*2^(k-3*d)+1 < frameStewart q n := by
  have hd := h.large
  have hk := h.room
  have large := stage_low (by omega : 3 ≤ q) (show k+2*d+2 < k+4*d by omega) enough
  rw [Nat.pow_add] at large
  have compare := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k-3*d ≤ k+2*d by omega)
  have nz := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ k+2*d by omega)
  omega

private theorem Scale.bounds (h : Scale q k d) (hq : 4 ≤ q) {a : Nat} (ha : a ≤ k) :
    start (q+1) a+1 ≤ 2^d ∧ start q a+1 ≤ 2^d := by
  have top := h.size
  have lower := start_mono (by omega : 3 ≤ q+1) (show a ≤ k+2 by omega)
  have inc := start_add (by omega : 3 ≤ q) k
  have lo := start_mono (by omega : 3 ≤ q) (show a ≤ k+1 by omega)
  have high := start_mono (by omega : 3 ≤ q+1) (show k+1 ≤ k+2 by omega)
  omega

private theorem Scale.fees (h : Scale q k d) (hq : 4 ≤ q) (price : T ≤ 2^(k+2*d)) :
    intervalCost q (start q (k-36*d)) (start (q+1) (k-20*d)) (start q (k-20*d))
      (T / 2^(k-10*d)+1) ((T / 2^(k-10*d)+1) * (2^(k-10*d) / 2^(k-22*d)+1)) ≤ 2^(k-3*d) := by
  have hp : 3 ≤ q+1 := by omega
  have hq' : 3 ≤ q := by omega
  have hd := h.large
  have hk := h.room
  have first := pieces (b := k-10*d) (e := 13*d) price (by omega) (by omega)
  have second := pieces (b := k-22*d) (e := 13*d) (Nat.le_refl (2^(k-10*d)))
    (by omega) (by omega)
  have both := product (e := 26*d) first second (by omega)
  have count := total (e := 27*d) first both (by omega) (by omega)
  have near := h.bounds hq (show k-20*d ≤ k by omega)
  have far := h.bounds hq (show k-36*d ≤ k by omega)
  have cp := gather_price (e := k-18*d) hp near.1 (by omega)
  have cq := gather_price (e := k-18*d) hq' near.2 (by omega)
  have aux := gather_price (e := k-34*d) hq' far.2 (by omega)
  have repair : repairCost q (start (q+1) (k-20*d)) (start q (k-20*d)) ≤
      2^(k-18*d+2) := by
    unfold repairCost
    rw [Nat.pow_add]
    omega
  have bridge : 4 * gatherCost q (start q (k-36*d)) ≤ 2^(k-34*d+2) := by
    rw [Nat.pow_add]
    omega
  exact total (product (e := k-4*d) first repair (by omega))
    (product (e := k-4*d) count bridge (by omega)) (by omega) (by omega)

private theorem Scale.surplus (h : Scale q k d) (hq : 4 ≤ q) :
    2 * (gatherCost (q+1) (start (q+1) (k-8*d)) + 3*2^(k-3*d) + 2) < 2^k := by
  have hd := h.large
  have hk := h.room
  have near := h.bounds hq (show k-8*d ≤ k by omega)
  have value := gather_price (e := k-3*d) (by omega : 3 ≤ q+1) near.1 (by omega)
  have compare := Nat.pow_le_pow_right (by decide : 0 < 2) (show k-3*d+4 ≤ k by omega)
  rw [Nat.pow_add] at compare
  have := Nat.two_pow_pos (k-3*d)
  omega

theorem Scale.schedule (h : Scale q k d) (hq : 4 ≤ q)
    (stage : n+1 = start (q+1) (k+1)+r) (hr : r ≤ width (q+1) (k+1))
    (low : start q (k+1) ≤ 8*(n-b)) (upper : n-b < start q (k+4*d)) :
    Schedule q n b k (frameStewart (q+1) (n+1))
      (start (q+1) (k-8*d)) (start (q+1) (k-20*d)) (start q (k-20*d))
      (start q (k-36*d)) (2^(k-10*d)) (2^(k-22*d)) (2^(k-3*d)) := by
  have hp : 3 ≤ q+1 := by omega
  have hq' : 3 ≤ q := by omega
  have hd := h.large
  have hk := h.room
  have price := h.price hq stage hr
  have range := h.group hq stage upper
  have pos := start_mono hq' (show 1 ≤ k-36*d by omega)
  rw [start_one hq'] at pos
  have top := start_add hq' (k-36*d-1)
  rw [Nat.sub_add_cancel (show 1 ≤ k-36*d by omega)] at top
  have compare := start_mono hp (show k-36*d ≤ k-8*d by omega)
  exact {
    range := range
    order := start_mono hp (by omega)
    positive := pos
    room := by omega
    long := Nat.two_pow_pos _
    short := Nat.two_pow_pos _
    coarse := cut_price hp (by omega)
    fine := cut_price hp (by omega)
    small := cut_price hq' (by omega)
    fees := h.fees hq price
    surplus := h.surplus hq
    large := h.exceeds hq price (h.cap hq low) }

end Hanoi.Structure
end
