module

public import AMQ.Cover
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-! Counts for the tagged union of the raw and compressed memory layouts. -/

namespace AMQ
open Finset Real

/-- The first summand stores up to t hashes. Each remaining summand has an
index in the cover for support size a, at most t-a repeated values in the
chosen block, at most D deleted ranks, and at most s new hashes. -/
def coverCodeCount (M r t D s : ℕ) (C : ℕ → Finset (Finset (Fin M))) : ℕ :=
  (M+t).choose t + ∑ a : Fin (t+1),
    (C a.val).card * ((r+(t-a.val)).choose (t-a.val) * ((r+D).choose D * (M+s).choose s))

/-- The threshold is positive and does not exceed the capacity. -/
theorem threshold_bounds {n K t : ℕ} {ℓ : ℝ} (hK : 4 ≤ K) (hKn : K ≤ n)
    (hℓ : (K : ℝ) ≤ ℓ) (ht : t = ⌊n * ℓ / (ℓ + 2 * Real.log K)⌋₊) :
    0 < t ∧ t ≤ n := by
  have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hkn : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ K by linarith)
  have hpos : 0 < ℓ := by linarith
  rw [ht]
  constructor
  · apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.log_le_self (show 0 ≤ (K : ℝ) by positivity)]
  · exact Nat.floor_le_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hlog])

/-- Taking the disjoint union over all support sizes, and also over the
two phases, costs at most log (n+2) additional nats. -/
theorem cover_code_space {M n K r t s D : ℕ} {ℓ : ℝ}
    (hn : 1 ≤ n) (hK : 4 ≤ K) (hKn : K ≤ n)
    (hℓ : (K : ℝ) ≤ ℓ) (hd : (D : ℝ) * ℓ ≤ n)
    (hr : r + n = n*K) (hrM : r ≤ M)
    (hM : (M : ℝ) ≤ n * (K + 1 : ℝ) * Real.exp ℓ)
    (ht : t = ⌊n * ℓ / (ℓ + 2 * Real.log K)⌋₊)
    (hs : s + t = n + D) :
    ∃ C : ℕ → Finset (Finset (Fin M)), (∀ a ≤ t, Covers univ a r (C a)) ∧
      Real.log (coverCodeCount M r t D s C) ≤
        (n + (D : ℝ)) * ℓ + n * compressionOverhead n K + Real.log (n + 2) := by
  let B := (n + (D : ℝ)) * ℓ + n * compressionOverhead n K
  let U := (univ : Finset (Fin M))
  have hU : U.card = M := by simp [U]
  have rows (a : Fin (t+1)) :=
    compressed_space U hn hK hKn hℓ hd hr (by simpa only [hU] using hrM) (by simpa only [hU] using hM)
      ht (Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)) hs
  choose A hC hcost using rows
  let C := fun a : ℕ => if h : a ≤ t then A ⟨a,Nat.lt_succ_of_le h⟩ else ∅
  have heq (a : Fin (t+1)) : C a.val = A a := by simp [C,Nat.le_of_lt_succ a.isLt]
  refine ⟨C,?_,?_⟩
  · intro a h
    simpa only [heq] using (show Covers U a r (C (⟨a,Nat.lt_succ_of_le h⟩ : Fin (t+1)).val) by
      rw [heq]; exact hC _)
  have hrn : n ≤ r := by nlinarith
  have htn := (threshold_bounds hK hKn hℓ ht).2
  simp only [hU] at hcost
  have early : (((M+t).choose t : ℕ) : ℝ) ≤ Real.exp B :=
    (Real.log_le_iff_le_exp (by exact_mod_cast Nat.choose_pos (Nat.le_add_left t M))).mp
      (max_le_iff.mp (hcost ⟨0,by omega⟩)).1
  have late (a : Fin (t+1)) :
      (((C a.val).card * ((r+(t-a.val)).choose (t-a.val) * ((r+D).choose D *
        (M+s).choose s)) : ℕ) : ℝ) ≤ Real.exp B := by
    rw [heq]
    have cpos : (0 : ℝ) < (A a).card := by
      obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr (show a.val ≤ U.card by omega)
      obtain ⟨P,hP,_⟩ := (hC a).2 S hS
      exact_mod_cast Finset.card_pos.mpr ⟨P,hP⟩
    have cpos' (j k : ℕ) : (0 : ℝ) < (j+k).choose k := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_left k j)
    have cz := cpos' r (t-a.val)
    have cd := cpos' r D
    have cs := cpos' M s
    simp only [Nat.cast_mul, ← mul_assoc]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by positivity) cs.ne', Real.log_mul (by positivity) cd.ne',
      Real.log_mul cpos.ne' cz.ne']
    exact (max_le_iff.mp (hcost a)).2
  have total : (coverCodeCount M r t D s C : ℝ) ≤ Real.exp B * (n + 2) := by
    unfold coverCodeCount
    rw [Nat.cast_add, Nat.cast_sum]
    apply (add_le_add early (Finset.sum_le_sum (fun a _ => late a))).trans
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
    linarith only [mul_le_mul_of_nonneg_left htn' (Real.exp_pos B).le]
  have cpos : (0 : ℝ) < coverCodeCount M r t D s C := by
    unfold coverCodeCount
    exact_mod_cast Nat.add_pos_left (Nat.choose_pos (Nat.le_add_left t M)) _
  have h := Real.log_le_log cpos total
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h
  exact h

end AMQ
