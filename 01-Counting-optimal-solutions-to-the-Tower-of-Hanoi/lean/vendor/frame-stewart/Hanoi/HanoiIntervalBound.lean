module

public import Std

@[expose] public section

/-! The reciprocal-sum estimate for 41 ≤ z < 400 in bottom-size.md.
All bounds are expressed with integer numerators and a common denominator.
No interval uses a floating-point estimate. -/
namespace Hanoi.IntervalBound

def tri (v : Nat) := v * (v + 1) / 2

/-- Four-peg Frame–Stewart value at y = tri v + k for 0 ≤ k ≤ v. -/
def four (v k : Nat) := if v = 0 then 0 else (v - 1 + k) * 2^v + 1

/-- Grosu's four-peg essential-distance formula, used here only for y ≥ 79. -/
def distanceFormula (v k : Nat) := (four v k + 7) / 4

def sumFrom (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f a + sumFrom f (a+1) n

private theorem sum_scaled_le {f g : Nat → Nat} (s q a n : Nat)
    (h : ∀ i, a ≤ i → i < a+n → s * f i ≤ q * g i) :
    s * sumFrom f a n ≤ q * sumFrom g a n := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih =>
    simp only [sumFrom, Nat.mul_add]
    exact Nat.add_le_add (h a (by omega) (by omega))
      (ih (a+1) (fun i hlo hhi => h i (by omega) (by omega)))

private theorem sum_const (c a n : Nat) : sumFrom (fun _ => c) a n = n*c := by
  induction n generalizing a with
  | zero => simp [sumFrom]
  | succ n ih => simp [sumFrom, ih, Nat.succ_mul, Nat.add_comm]

def block (w : Nat → Nat → Nat) (start v : Nat) :=
  sumFrom (fun k => if start ≤ tri v + k then w v k else 0) 0 (v+1)

private theorem block_scaled_le {f g : Nat → Nat → Nat} {lo start : Nat}
    (hlo : lo ≤ start) (s q v : Nat)
    (h : ∀ k, k ≤ v → s * f v k ≤ q * g v k) :
    s * block f start v ≤ q * block g lo v := by
  apply sum_scaled_le
  intro k _ hk
  by_cases hs : start ≤ tri v + k
  · have hl : lo ≤ tri v + k := by omega
    simpa [hs, hl] using h k (by omega)
  · simp [hs]

private theorem high_block {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v)
    (budget : ∀ k, k ≤ v → distanceFormula v k * w v k ≤ q) (start : Nat) :
    2 * 2^v * block w start v ≤ 9*q := by
  have hterms (k : Nat) (hk : k ≤ v) :
      ((v-1)*2^v) * (if start ≤ tri v + k then w v k else 0) ≤ 4*q := by
    by_cases hs : start ≤ tri v + k
    · simp only [hs, if_true]
      have hc : (v-1)*2^v ≤ 4 * distanceFormula v k := by
        have hbase := Nat.mul_le_mul_right (2^v) (Nat.le_add_right (v-1) k)
        simp only [distanceFormula, four, if_neg (show v ≠ 0 by omega)]
        omega
      calc
        _ ≤ (4 * distanceFormula v k) * w v k := Nat.mul_le_mul_right _ hc
        _ ≤ 4*q := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 (budget k hk)
    · simp [hs]
  have hsum := sum_scaled_le (f := fun k => if start ≤ tri v+k then w v k else 0)
    (g := fun _ => 1) ((v-1)*2^v) (4*q) 0 (v+1)
    (fun k _ hk => by simpa using hterms k (by omega))
  rw [sum_const] at hsum
  change (v-1)*2^v*block w start v ≤ 4*q*((v+1)*1) at hsum
  have hratio : 2*(4*(v+1)) ≤ (v-1)*9 := by omega
  apply Nat.le_of_mul_le_mul_left (c := v-1) _ (by omega)
  calc
    _ = 2*((v-1)*2^v*block w start v) := by ac_rfl
    _ ≤ 2*(4*q*((v+1)*1)) := Nat.mul_le_mul_left _ hsum
    _ = (2*(4*(v+1)))*q := by simp only [Nat.mul_one]; ac_rfl
    _ ≤ ((v-1)*9)*q := Nat.mul_le_mul_right _ hratio
    _ = _ := by ac_rfl

/-- Geometric bound, uniform in the number of subsequent blocks. -/
theorem high_tail {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v) (start len : Nat)
    (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^v * sumFrom (block w start) v len ≤ 9*q := by
  induction len generalizing v with
  | zero => simp [sumFrom]
  | succ len ih =>
    have hfirst := high_block hv (budget v) start
    have hnext := ih (v := v+1) (by omega)
    rw [Nat.pow_succ] at hnext
    simp only [sumFrom, Nat.mul_add]
    simp only [Nat.mul_assoc, Nat.mul_comm (2^v) 2] at hfirst hnext
    omega

theorem tri_succ (v : Nat) : tri (v+1) = tri v + v+1 := by
  simp only [tri,Nat.succ_mul,Nat.mul_succ]
  omega

private theorem sumFrom_zero {f : Nat → Nat} (a n : Nat)
    (zero : ∀ i, a ≤ i → i < a+n → f i = 0) : sumFrom f a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [sumFrom,zero a (by omega) (by omega),ih (a+1) (fun i hl hh => zero i (by omega) (by omega)),Nat.zero_add]

theorem sumFrom_split (f : Nat → Nat) (a m n : Nat) :
    sumFrom f a (m+n) = sumFrom f a m + sumFrom f (a+m) n := by
  induction m generalizing a with
  | zero => simp [sumFrom]
  | succ m ih => rw [Nat.succ_add,sumFrom,sumFrom,ih]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Bound the entire truncated sum, even if the truncation is below v.
When tri v ≤ start, all earlier triangular blocks vanish identically. -/
theorem cutoff_tail {w : Nat → Nat → Nat} {q v : Nat} (hv : 17 ≤ v) (start len : Nat)
    (cut : tri v ≤ start) (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^v * sumFrom (block w start) 0 len ≤ 9*q := by
  have mono (i j : Nat) (le : i ≤ j) : tri i ≤ tri j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [tri_succ]; omega
  have zero (m : Nat) (sm : m ≤ v) : sumFrom (block w start) 0 m = 0 := by
    apply sumFrom_zero
    intro i _ hi
    have below := mono (i+1) v (by omega)
    rw [tri_succ] at below
    apply sumFrom_zero
    intro k _ hk
    exact if_neg (by omega)
  by_cases short : len ≤ v
  · simp [zero len short]
  · have split := sumFrom_split (block w start) 0 v (len-v)
    rw [show v+(len-v) = len by omega,zero v (Nat.le_refl _),Nat.zero_add,Nat.zero_add] at split
    rw [split]
    exact high_tail hv start (len-v) budget

/-- The two reciprocal tails used for C=81 and C=256 in the explicit
cutoff. As elsewhere, the weights clear arbitrary common denominators. -/
theorem explicit_tails {w : Nat → Nat → Nat} {q : Nat} (len : Nat)
    (budget : ∀ i k, k ≤ i → distanceFormula i k * w i k ≤ q) :
    2^17 * sumFrom (block w 160) 0 len ≤ 9*q ∧ 2^31 * sumFrom (block w 510) 0 len ≤ 9*q :=
  ⟨cutoff_tail (by decide) 160 len (by decide) budget, cutoff_tail (by decide) 510 len (by decide) budget⟩

def scale : Nat := 2^80
def rounded (v k : Nat) := scale / distanceFormula v k + 1

/-- Per-term rounding, including the scale factor for arbitrary denominators. -/
private theorem rounded_bound (q value v k : Nat) (h : distanceFormula v k * value ≤ q) :
    scale * value ≤ q * rounded v k := by
  let d := distanceFormula v k
  have hd : 0 < d := by dsimp [d, distanceFormula]; omega
  have hu : scale ≤ d * rounded v k := by
    change scale ≤ d * (scale / d + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.div_add_mod scale d
    have := Nat.mod_lt scale hd
    omega
  calc
    _ ≤ (d * rounded v k) * value := Nat.mul_le_mul_right _ hu
    _ = (d * value) * rounded v k := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ h

def cap (lo : Nat) :=
  sumFrom (block rounded lo) 0 40 + 9 * 2^40

/-- From block 0 through block 39+len. Zero weights represent omitted terms,
so any finite truncation of the reciprocal sum can be cleared of denominators. -/
theorem cap_bounds_weights {w : Nat → Nat → Nat} {q lo start : Nat} (hlo : lo ≤ start)
    (len : Nat) (budget : ∀ v k, k ≤ v → distanceFormula v k * w v k ≤ q) :
    scale * (sumFrom (block w start) 0 40 + sumFrom (block w start) 40 len) ≤ q * cap lo := by
  have hpre := sum_scaled_le scale q 0 40 (fun v _ _ =>
    block_scaled_le hlo scale q v (fun k hk => rounded_bound _ _ _ _ (budget v k hk)))
  have htail := Nat.mul_le_mul_left (2^40) (high_tail (v := 40) (by decide) start len budget)
  have hs : scale = 2^40 * 2^40 := by decide
  calc
    _ = scale * sumFrom (block w start) 0 40 +
        (2^40 * 2^40) * sumFrom (block w start) 40 len := by rw [Nat.mul_add, ← hs]
    _ ≤ q * sumFrom (block rounded lo) 0 40 + 2^40*(9*q) :=
      Nat.add_le_add hpre (by simpa only [Nat.mul_assoc] using htail)
    _ = _ := by unfold cap; rw [Nat.mul_add]; congr 1; ac_rfl

structure Row where
  lo : Nat
  hi : Nat
  v : Nat
  k : Nat

def Row.j (r : Row) := tri r.v + r.k

def rows : List Row := [
  ⟨41,41,10,0⟩, ⟨42,42,9,8⟩, ⟨43,43,9,8⟩, ⟨44,44,9,8⟩,
  ⟨45,46,10,2⟩, ⟨47,49,10,7⟩, ⟨50,54,11,0⟩, ⟨55,62,12,0⟩,
  ⟨63,74,12,12⟩, ⟨75,92,14,0⟩, ⟨93,121,16,0⟩, ⟨122,170,19,0⟩,
  ⟨171,253,23,0⟩, ⟨254,399,28,24⟩]

def valid (r : Row) : Bool := decide (r.k ≤ r.v ∧ r.hi < r.j ∧ r.j ≤ 2*r.lo ∧
  4 * four r.v r.k * cap (2*r.lo-3) + scale < 4*(r.j-r.hi)*scale)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem checked_rows : rows.all valid = true := by decide

set_option maxRecDepth 10000 in
private theorem covered : (List.range 359).all (fun i =>
    rows.any (fun r => decide (r.lo ≤ 41+i ∧ 41+i ≤ r.hi))) = true := by decide

/-- For every z in the manuscript's finite interval there is a split j and a
uniform bound C/scale on the sum starting at 2z-3. The strict margin exceeds
1/4 even at this upper bound. The combinatorial distance formula is separate. -/
theorem interval_certificate_bounded (z : Nat) (hlo : 41 ≤ z) (hhi : z < 400) :
    ∃ v k C, k ≤ v ∧ z < tri v+k ∧ tri v+k ≤ 2*z ∧ tri v+k ≤ 430 ∧
      4*four v k*C + scale < 4*(tri v+k-z)*scale ∧
      ∀ (w : Nat → Nat → Nat) (q len : Nat),
        (∀ a b, b ≤ a → distanceFormula a b * w a b ≤ q) →
        scale * (sumFrom (block w (2*z-3)) 0 40 + sumFrom (block w (2*z-3)) 40 len) ≤ q*C := by
  have mem : z-41 ∈ List.range 359 := List.mem_range.mpr (by omega)
  have hit := List.all_eq_true.mp covered (z-41) mem
  obtain ⟨r, hr, hz⟩ := List.any_eq_true.mp hit
  have hh : r.lo ≤ z ∧ z ≤ r.hi := by
    have := of_decide_eq_true hz
    rwa [show 41+(z-41) = z by omega] at this
  have hv := of_decide_eq_true (List.all_eq_true.mp checked_rows r hr)
  obtain ⟨hk, hj, h2, hcap⟩ := hv
  refine ⟨r.v, r.k, cap (2*r.lo-3), hk, ?_, ?_, ?_, ?_, ?_⟩
  · change z < r.j; omega
  · change r.j ≤ 2*z; omega
  · have maxRow : rows.all (fun row => decide (row.j ≤ 430)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp maxRow _ hr)
  · apply Nat.lt_of_lt_of_le hcap
    exact Nat.mul_le_mul_right scale (Nat.mul_le_mul_left 4 (by change r.j-r.hi ≤ r.j-z; omega))
  · intro w q len budget
    exact cap_bounds_weights (by omega) len budget


theorem interval_certificate (z : Nat) (hlo : 41 ≤ z) (hhi : z < 400) :
    ∃ v k C, k ≤ v ∧ z < tri v+k ∧ tri v+k ≤ 2*z ∧
      4*four v k*C + scale < 4*(tri v+k-z)*scale ∧
      ∀ (w : Nat → Nat → Nat) (q len : Nat),
        (∀ a b, b ≤ a → distanceFormula a b * w a b ≤ q) →
        scale * (sumFrom (block w (2*z-3)) 0 40 + sumFrom (block w (2*z-3)) 40 len) ≤ q*C := by
  obtain ⟨v,k,C,hk,lo,hi,_,gap,cap⟩ := interval_certificate_bounded z hlo hhi
  exact ⟨v,k,C,hk,lo,hi,gap,cap⟩

theorem coordinates (u : Nat) : ∃ v k, tri v+k=u ∧ k ≤ v ∧ v ≤ u := by
  induction u with
  | zero => exact ⟨0,0,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ u ih =>
    obtain ⟨v,k,eq,le,small⟩ := ih
    by_cases last : k = v
    · exact ⟨v+1,0,by rw [tri_succ]; omega,by omega,by omega⟩
    · exact ⟨v,k+1,by omega,by omega,by omega⟩

end Hanoi.IntervalBound
