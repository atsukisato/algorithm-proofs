module

public import PopStack.Exceptions
public import PopStack.RecordsFinite
public import PopStack.Blocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Probabilities of completing a fractional saving

Separate the two exceptional initial events from the local statistic
`localCount`. Only its upper tail is needed as an input to the asymptotic
upper bound. The reverse bound is unconditional.
-/

@[expose] public section
namespace PopStack
open Finset Filter
open scoped Classical

variable {n : ℕ}

/-- On the complement of the exceptional events the initial high rank
must cover almost the full length of the list. -/
theorem lower_of_typical (π : Equiv.Perm (Fin n)) (k r : ℕ) (hr : 1 ≤ r)
    (hp : ¬ PrefixMiss k k π) (ha : ¬ NoAscent k k π) :
    n ≤ 3*k + 2*r + passes π + gapCount π r := by
  unfold PrefixMiss at hp
  unfold NoAscent at ha
  push Not at hp ha
  obtain ⟨i, hi, high⟩ := hp
  obtain ⟨j, l, hj, hjl, hl, ha⟩ := ha
  have hasc := lt_of_le_of_ne ha (fun he => hjl.ne (π.injective he))
  have h₁ := first_position_le π i j l (by omega) hjl hasc
  have h₂ := position_le π r hr (π i).val
  have h₃ := rank_distance_le π r hr (π i).val (π i).isLt
  omega

/-- A union bound for sorting by time `t`. -/
theorem early_bound (k r t p : ℕ) (hr : 1 ≤ r) (hh : 3*k + 2*r + t + p < n) :
    (univ.filter (fun π : Equiv.Perm (Fin n) => passes π ≤ t)).card ≤
      (univ.filter (PrefixMiss (n := n) k k)).card +
      (univ.filter (NoAscent (n := n) k k)).card +
      (univ.filter (fun π : Equiv.Perm (Fin n) => p < localCount π r)).card := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  intro π hπ
  have he := (mem_filter.mp hπ).2
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_cases hp : PrefixMiss k k π
  · exact Or.inl (Or.inl hp)
  by_cases ha : NoAscent k k π
  · exact Or.inl (Or.inr ha)
  right
  have hl := lower_of_typical π k r hr hp ha
  have hg := gapCount_le_local π r
  omega

noncomputable def fastFraction (n : ℕ) (ε : ℝ) : ℝ :=
  ((univ.filter fun π : Equiv.Perm (Fin n) =>
    (passes π : ℝ) ≤ (1-ε)*n).card : ℝ) / Fintype.card (Equiv.Perm (Fin n))

private theorem population_pos (n : ℕ) :
    (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) :=
  Nat.cast_pos.mpr Fintype.card_pos

/-- The lower bound holds at every length once the number of blocks is fixed. -/
theorem fast_blocks (ε : ℝ) (k : ℕ) (hk : 1 < (k : ℝ)) (hc : 1 ≤ (1-ε)*k) (n : ℕ) :
    Real.exp (-Real.log k * n) ≤ fastFraction n ε := by
  have hkp : (0:ℝ) < k := by linarith
  have hkn : 0 < k := Nat.cast_pos.mp hkp
  have hpass : (↑(n/k) : ℝ) ≤ (1-ε)*n := by
    apply Nat.cast_div_le.trans
    rw [div_le_iff₀ hkp]
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]
  let B := univ.filter (fun π : Equiv.Perm (Fin n) => (passes π : ℝ) ≤ (1-ε)*n)
  have hb : (univ.filter (fun π : Equiv.Perm (Fin n) => passes π ≤ n/k)).card ≤ B.card := by
    apply card_le_card
    intro π hπ
    exact mem_filter.mpr ⟨mem_univ _, (Nat.cast_le.mpr (mem_filter.mp hπ).2).trans hpass⟩
  have htotal := (block_bound k n hkn).trans (Nat.mul_le_mul_left _ hb)
  change Real.exp (-Real.log k * n) ≤ (B.card : ℝ) / Fintype.card (Equiv.Perm (Fin n))
  rw [show -Real.log k * n = -(n * Real.log k) by ring, Real.exp_neg,
    Real.exp_nat_mul, Real.exp_log hkp, ← one_div, div_le_div_iff₀ (by positivity)
      (population_pos n), one_mul, mul_comm (B.card : ℝ)]
  exact_mod_cast htotal

/-- The chance of a fixed fractional saving is at least exponentially small. -/
theorem lower_tail (ε : ℝ) (hε : 0 < ε) (h : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.exp (-C*n) ≤ fastFraction n ε := by
  have hm : 0 < 1 - ε := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1-ε))
  have h₁ : 1 < (k : ℝ) := lt_trans (by rw [lt_div_iff₀ hm]; linarith) hk
  have h₂ : 1 ≤ (1-ε)*k := by rw [div_lt_iff₀' hm] at hk; exact hk.le
  exact ⟨_, Real.log_pos h₁, Eventually.of_forall (fast_blocks ε k h₁ h₂)⟩

/-- Probability that the local count at the specified time exceeds a
fraction `η` of the input size. -/
noncomputable def localFraction (n r : ℕ) (η : ℝ) : ℝ :=
  ((univ.filter fun π : Equiv.Perm (Fin n) =>
    η*n < (localCount π r : ℝ)).card : ℝ) / Fintype.card (Equiv.Perm (Fin n))

private theorem prefix_fraction (n k : ℕ) (hn : 0 < n) (hk : k ≤ n)
    (u : ℝ) (hu : 0 < u) (hmin : u * n ≤ k) :
    ((univ.filter (PrefixMiss (n := n) k k)).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ Real.exp (-(u*u)*n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbase : (↑(n-k) : ℝ) / n ≤ Real.exp (-u) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hn', Nat.cast_sub hk]
    linarith
  refine le_trans (b := ((↑(n-k) : ℝ) / n)^k) ?_ ?_
  · rw [div_pow, div_le_div_iff₀ (population_pos n) (by positivity), mul_comm]
    exact_mod_cast prefix_miss_bound k k hk
  · apply (pow_le_pow_left₀ (by positivity) hbase k).trans
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hmin hu.le]

private theorem ascent_fraction (n k : ℕ) (hk : k+k ≤ n)
    (u : ℝ) (hmin : u * n ≤ ↑(k/2 : ℕ)) :
    ((univ.filter (NoAscent (n := n) k k)).card : ℝ) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ Real.exp (-(u*Real.log 2)*n) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_trans (b := Real.exp (-(↑(k/2 : ℕ)*Real.log 2))) ?_ ?_
  · rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← one_div, div_le_div_iff₀ (population_pos n) (by positivity), one_mul, mul_comm]
    exact_mod_cast no_ascent_bound k k hk
  · rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hmin hlog.le]

/-- An explicit finite inequality. The remaining local probability refers
to just one row and its successor. -/
theorem fast_upper (ε η : ℝ) (h : ε < 1) (hη : 0 < η) (hsmall : 6*η ≤ ε)
    (r n : ℕ) (hr : 1 ≤ r) (hrn : (r : ℝ) < η*n) (hmin : 4 ≤ η*n) :
    fastFraction n ε ≤
      Real.exp (-(η/4*(η/4))*n) + Real.exp (-(η/4*Real.log 2)*n) + localFraction n r η := by
  let k := ⌊η*n⌋₊
  let t := ⌊(1-ε)*n⌋₊
  have hηn : 0 ≤ η*n := by linarith
  have hm : 0 ≤ (1-ε)*n := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hk : (k : ℝ) ≤ η*n := Nat.floor_le hηn
  have hk' : η*n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : (t : ℝ) ≤ (1-ε)*n := Nat.floor_le hm
  have hn : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, mul_zero] at hmin
    norm_num at hmin
  have hh : 3*k + 2*r + t + k < n := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n)]
  have hhalf : (k : ℝ) ≤ 2*↑(k/2 : ℕ) + 1 := by
    exact_mod_cast (by omega : k ≤ 2*(k/2) + 1)
  have hp := prefix_fraction n k hn (by omega) (η/4) (by positivity) (by linarith)
  have ha := ascent_fraction n k (by omega) (η/4) (by linarith)
  have h₁ : (fun π : Equiv.Perm (Fin n) => (passes π : ℝ) ≤ (1-ε)*n) =
      (fun π => passes π ≤ t) := by
    funext π
    exact propext (Nat.le_floor_iff hm).symm
  have h₂ : (fun π : Equiv.Perm (Fin n) => η*n < (localCount π r : ℝ)) =
      (fun π => k < localCount π r) := by
    funext π
    exact propext (Nat.floor_lt hηn).symm
  unfold fastFraction localFraction
  simp only [h₁, h₂]
  have hcount := Nat.cast_le (α := ℝ) |>.mpr (early_bound k r t k hr hh)
  have hdiv := div_le_div_of_nonneg_right hcount (population_pos n).le
  rw [Nat.cast_add, Nat.cast_add, add_div, add_div] at hdiv
  exact hdiv.trans (add_le_add_left (add_le_add hp ha) _)

theorem three_exponentials (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
    Real.exp (-a*n) + Real.exp (-b*n) + Real.exp (-c*n) ≤ Real.exp (-d*n) := by
  let d := min a (min b c) / 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 / d))] with n hn
  have he : ∀ x : ℝ, 2*d ≤ x → Real.exp (-x*n) ≤ Real.exp (-(2*d)*n) :=
    fun _ hx => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hx) (Nat.cast_nonneg _))
  have h₁ : 2*d ≤ a := by dsimp [d]; linarith [min_le_left a (min b c)]
  have h₂ : 2*d ≤ b := by
    dsimp [d]
    linarith [(min_le_right a (min b c)).trans (min_le_left b c)]
  have h₃ : 2*d ≤ c := by
    dsimp [d]
    linarith [(min_le_right a (min b c)).trans (min_le_right b c)]
  apply (add_le_add (add_le_add (he a h₁) (he b h₂)) (he c h₃)).trans
  have hx : 3 ≤ Real.exp (d*n) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have h := (div_lt_iff₀' hd).mp hn
    linarith
  calc
    _ = 3 * Real.exp (-(2*d)*n) := by ring
    _ ≤ Real.exp (d*n) * Real.exp (-(2*d)*n) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end PopStack
end
