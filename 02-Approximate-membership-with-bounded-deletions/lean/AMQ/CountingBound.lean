module

public import AMQ.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite counting lower bound

The input is a tuple of keys, allowing repeated values. Its image can
always be inserted. The tangent of the inverse power at the average
acceptance bound lets us sum over tapes without a tail event.
-/

namespace AMQ

open Finset Real

section

variable {u n D : ℕ} {ε : ℝ} {Tape State : Type} [Fintype Tape]

theorem Legal.insert_set {S : Finset (Fin u)} (hs : S.card ≤ n) :
    ∃ w, Legal n D w S 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], Legal.empty⟩
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at hs
    obtain ⟨w, hw⟩ := ih (by omega)
    exact ⟨_, Legal.ins hw hx hs⟩

def Machine.accepted (M : Machine u Tape State) (t : Tape) (s : State) : Finset (Fin u) :=
  univ.filter (fun x => M.query t s x)

theorem Correct.expected_size {M : Machine u Tape State} {μ : Tape → ℝ}
    (h : Correct n D ε M μ) (he : 0 ≤ ε)
    {w S d} (hw : Legal n D w S d) :
    ∑ t, μ t * (M.accepted t (M.run t w)).card ≤ n + ε * u := by
  have hkey (x : Fin u) :
      (∑ t, if M.query t (M.run t w) x then μ t else 0) ≤
      (if x ∈ S then (1 : ℝ) else 0) + ε := by
    by_cases hx : x ∈ S
    · simp only [hx, h.accepts hw hx, ↓reduceIte, h.total]
      linarith
    · simpa [hx] using h.error hw hx
  have hs := sum_le_sum (s := univ) (fun x _ => hkey x)
  rw [sum_comm, sum_add_distrib, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hid : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [hid] at hs
  have ht : (S.card : ℝ) ≤ n := Nat.cast_le.mpr hw.card_le
  unfold Machine.accepted
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  linarith

private theorem fiber_cost {A K z : ℝ} (hn : 0 < n)
    (hA : 0 ≤ A) (hK : 0 < K) (hz : 0 ≤ z) (hbound : z ≤ A^n) :
    z * (1 + n * (1 - A/K)) ≤ K^n := by
  rcases hA.eq_or_lt with ha | ha
  · subst A
    rw [zero_pow hn.ne'] at hbound
    rw [le_antisymm hbound hz, zero_mul]
    positivity
  have ht : 1 - A / K ≤ K / A - 1 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hK]
    have hmul : K / A * K * A = K^2 := by
      rw [mul_right_comm, div_mul_cancel₀ _ ha.ne', sq]
    apply le_of_mul_le_mul_right _ ha
    nlinarith [sq_nonneg (K-A)]
  have hx : (0:ℝ) ≤ K / A := by positivity
  have hpow := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ K / A by linarith) n
  have hh : 1 + n * (1 - A/K) ≤ (K / A)^n :=
    le_trans (by gcongr) hpow
  apply le_trans (mul_le_mul_of_nonneg_left hh hz)
  apply le_trans (mul_le_mul_of_nonneg_right hbound (pow_nonneg hx n))
  rw [div_pow, mul_div_cancel₀ _ (pow_pos ha n).ne']

/-- Each state has at most the number of tuples in the power of its
acceptance set. The bound remains valid for unreachable states. -/
private theorem tape_cost [Fintype State] (f : (Fin n → Fin u) → State)
    (A : State → Finset (Fin u)) (ha : ∀ x i, x i ∈ A (f x))
    (hn : 0 < n) {K : ℝ} (hK : 0 < K) :
    (∑ x, (1 + n * (1 - (A (f x)).card/K))) ≤ Fintype.card State * K^n := by
  classical
  rw [← sum_fiberwise univ f, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s _ => ?_
  let X := univ.filter (fun x => f x = s)
  have hsub : X ⊆ Fintype.piFinset (fun _ : Fin n => A s) := by
    intro x hx
    rw [Fintype.mem_piFinset, ← (mem_filter.mp hx).2]
    exact ha x
  have hc := card_le_card hsub
  rw [Fintype.card_piFinset_const] at hc
  calc
    _ = ∑ _ ∈ X, (1 + n * (1 - (A s).card/K)) := by
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ ≤ K^n := by
      rw [sum_const, nsmul_eq_mul]
      exact fiber_cost hn (by positivity) hK (by positivity) (by exact_mod_cast hc)

end

/-- The static bound holds for every deletion budget including zero. -/
theorem Feasible.count {u n D m : ℕ} {ε : ℝ}
    (h : Feasible u n D ε m) (hn : 0 < n) (he : 0 ≤ ε) :
    (u:ℝ)^n ≤ 2^m * (n + ε * u)^n := by
  classical
  obtain ⟨T, inst, μ, M, hc⟩ := h
  let K : ℝ := n + ε * u
  have hK : 0 < K := by unfold K; positivity
  let S (x : Fin n → Fin u) := univ.image x
  have legal (x : Fin n → Fin u) : ∃ w, Legal n D w (S x) 0 := by
    apply Legal.insert_set
    exact card_image_le.trans (by simp)
  choose w hw using legal
  let f (t : T) (x : Fin n → Fin u) := M.run t (w x)
  let a (t : T) (x : Fin n → Fin u) : ℝ := (M.accepted t (f t x)).card
  let price (t : T) (x : Fin n → Fin u) : ℝ := 1 + n * (1 - a t x / K)
  have ha (t : T) (x : Fin n → Fin u) (i : Fin n) : x i ∈ M.accepted t (f t x) := by
    exact mem_filter.mpr ⟨mem_univ _, hc.accepts (hw x) (mem_image_of_mem _ (mem_univ i)) t⟩
  have ht (t : T) : ∑ x, price t x ≤ (2:ℝ)^m * K^n := by
    simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      tape_cost (f t) (M.accepted t) (ha t) hn hK
  have hx (x : Fin n → Fin u) : 1 ≤ ∑ t, μ t * price t x := by
    have hmean : ∑ t, μ t * a t x ≤ K := hc.expected_size he (hw x)
    have hdiv := (div_le_one hK).mpr hmean
    rw [div_eq_mul_inv] at hdiv
    have hid (t : T) : μ t * price t x = μ t + n * (μ t - μ t * a t x / K) := by
      unfold price
      ring
    simp_rw [hid, sum_add_distrib, ← mul_sum, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hc.total]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hdiv))
  have h₁ := sum_le_sum (s := univ) (fun x _ => hx x)
  rw [sum_const, card_univ, Fintype.card_pi_const, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_pow, sum_comm] at h₁
  have h₂ := sum_le_sum (s := univ)
    (fun t _ => mul_le_mul_of_nonneg_left (ht t) (hc.nonneg t))
  rw [← sum_mul, hc.total, one_mul] at h₂
  simp_rw [mul_sum] at h₂
  exact h₁.trans h₂

/-- Explicit static lower bound in nats for the minimum feasible bit count. -/
theorem static_lower {u n D : ℕ} {ε : ℝ} (hn : 0 < n) (hu : 0 < u)
    (he : 0 < ε) :
    n * log (1/ε) - n * (n / (ε*u)) ≤ optimalBits u n D ε * log 2 := by
  have h := (optimalBits_feasible u n D he.le).count hn he.le
  have hlog := Real.log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow, log_pow] at hlog
  have hid : (n:ℝ) + ε * u = ε * u * (1 + n/(ε*u)) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity), add_comm]
  rw [hid, log_mul (by positivity) (by positivity), log_mul he.ne' (by positivity)] at hlog
  rw [one_div, log_inv]
  have htail := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + n/(ε*u))) (Nat.cast_nonneg n)
  linarith

end AMQ
