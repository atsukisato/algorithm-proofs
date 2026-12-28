module

public import Reversals.UpperBinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Wide radix for small exponents

Whenever a chunk of capacity 2^d can be reversed at cost at most two,
it is economical to use 2^d buckets. The merge pass has linear cost for
0 ≤ a ≤ 1/2. A round then removes d levels of binary recursion.
-/

@[expose] public section
namespace Reversals.UB

variable {a : ℝ} {h d : ℕ} {xs ys : List ℕ}

/-- An envelope for the cost of grouping 2^k chunks of capacity 2^d. -/
noncomputable def wideCost (d k : ℕ) : ℝ :=
  (2:ℝ)^d * (20 * 2^k - 18 * (3/2:ℝ)^k)

theorem wideStep (ha' : a ≤ 1/2) (hb : ((2:ℝ)^d)^a ≤ 2) (i : ℕ) :
    2 * wideCost d i + 3 * (2:ℝ)^d * ((2:ℝ)^d * 2^(i+1))^a ≤ wideCost d (i+1) := by
  have h₂ : (2:ℝ)^a ≤ 3/2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha').trans
    rw [← Real.sqrt_eq_rpow]
    norm_num [Real.sqrt_le_iff]
  have hx : ((2:ℝ)^(i+1))^a = ((2:ℝ)^a)^(i+1) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      mul_comm, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  rw [Real.mul_rpow (by positivity) (by positivity), hx]
  have hpow : ((2:ℝ)^a)^(i+1) ≤ (3/2:ℝ)^(i+1) :=
    pow_le_pow_left₀ (by positivity) h₂ _
  have hmul := mul_le_mul hb hpow (by positivity) (by norm_num)
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ 3 * (2:ℝ)^d by positivity)) (2 * wideCost d i)).trans
  unfold wideCost
  rw [pow_succ (3/2:ℝ), pow_succ (2:ℝ) i]
  exact le_of_eq (by ring)

theorem wideGroup (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hb : ((2:ℝ)^d)^a ≤ 2)
    {ts : List (List ℕ)} (ht : ts.length = 2^d) (hc : Covers ts xs)
    (hl : xs.length ≤ 2^d * 2^h) :
    Build a xs (gather ts xs) (32 * (2:ℝ)^(d+h)) := by
  have g : Build a xs (gather ts xs) (wideCost d h) := by
    refine gatherBuild ha _ ?_ ?_ ht hc hl
    · intro u v hp hu
      apply (shortSort ha hp hu).mono
      push_cast
      rw [wideCost]
      norm_num
      exact hb
    · intro i
      push_cast
      exact wideStep ha' hb i
  apply g.mono
  unfold wideCost
  rw [pow_add, mul_left_comm (32:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [show 0 ≤ (2:ℝ)^h by positivity, show 0 ≤ (3/2:ℝ)^h by positivity]

theorem wideSort (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 1 ≤ d)
    (hb : ((2:ℝ)^d)^a ≤ 2) (hp : xs.Perm ys) (hn : ys.Nodup) (hl : ys.length ≤ 2^h) :
    Build a xs ys (32 * (2:ℝ)^h * (1+(h:ℝ)/d)) := by
  induction h using Nat.strong_induction_on generalizing xs ys with
  | ind h ih =>
    have hd' : (d : ℝ) ≠ 0 := by positivity
    by_cases hh : h ≤ d
    · have hx := hp.length_eq.le.trans hl
      have hq : ((2:ℝ)^h)^a ≤ 2 := by
        apply le_trans _ hb
        exact Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hh) ha
      apply (shortSort ha hp hx).mono
      push_cast
      apply (mul_le_mul_of_nonneg_left hq (show 0 ≤ (2:ℝ)^h by positivity)).trans
      rw [mul_add, mul_one]
      have hnn : 0 ≤ 32 * (2:ℝ)^h * ((h:ℝ)/d) := by positivity
      linarith [show 0 ≤ (2:ℝ)^h by positivity]
    · let k := h - d
      have hk : k < h := by unfold k; omega
      have he : h = d + k := by unfold k; omega
      have hl' : ys.length ≤ 2^d * 2^k := by rw [← pow_add, ← he]; exact hl
      have grp : ∀ ts, List.length ts = 2^d → Covers ts xs →
          Build a xs (gather ts xs) (32 * (2:ℝ)^(d+k)) :=
        fun _ ht hc => wideGroup ha ha' hb ht hc (hp.length_eq.le.trans hl')
      apply (sortStep hp hn hl' grp (fun hu hz hw => ih k hk hu hz hw)).mono
      rw [he, Nat.cast_add, add_div, div_self hd', Nat.cast_pow, Nat.cast_ofNat, pow_add]
      exact le_of_eq (by ring)

/-- Uniform sorting bound with 2^d destination buckets. -/
theorem small {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) {n h d : ℕ} (hn : n ≤ 2^h)
    (hd : 1 ≤ d) (hb : ((2:ℝ)^d)^a ≤ 2) {xs : List ℕ} (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤ 32 * (2:ℝ)^h * (1+(h:ℝ)/d) :=
  wideSort ha ha' hd hb hp List.nodup_range (by simpa using hn)

end Reversals.UB
end
