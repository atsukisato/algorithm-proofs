module

public import Reversals.UpperBuckets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary partition

For each depth, group the lower and upper halves of the requested
destination by doubling from singleton pieces. Unrolling the two
recurrences gives the weighted dyadic sum.
-/

@[expose] public section
namespace Reversals.UB

open Finset

variable {a : ℝ} {h : ℕ} {xs ys : List ℕ}

noncomputable def groupDyadic (a : ℝ) (h : ℕ) : ℝ :=
  6 * ∑ j ∈ range h, (2:ℝ)^j * ((2:ℝ)^(h-j))^a

noncomputable def sortDyadic (a : ℝ) (h : ℕ) : ℝ :=
  6 * ∑ j ∈ range h, ((j:ℝ)+1) * (2:ℝ)^j * ((2:ℝ)^(h-j))^a

theorem groupDyadic_step (a : ℝ) (h : ℕ) :
    groupDyadic a (h+1) = 2 * groupDyadic a h + 6 * ((2:ℝ)^(h+1))^a := by
  unfold groupDyadic
  rw [sum_range_succ', mul_add]
  congr 1
  · rw [← mul_assoc, mul_comm 2 (6:ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  · simp

theorem sortDyadic_step (a : ℝ) (h : ℕ) :
    sortDyadic a (h+1) = groupDyadic a (h+1) + 2 * sortDyadic a h := by
  rw [groupDyadic_step]
  unfold sortDyadic groupDyadic
  rw [sum_range_succ', mul_add]
  simp only [Nat.cast_zero, zero_add, pow_zero, Nat.sub_zero, one_mul]
  suffices (∑ j ∈ range h, (((↑(j+1):ℝ)+1) * (2:ℝ)^(j+1) *
        ((2:ℝ)^(h+1-(j+1)))^a)) =
      2 * (∑ j ∈ range h, (2:ℝ)^j * ((2:ℝ)^(h-j))^a) +
      2 * (∑ j ∈ range h, ((j:ℝ)+1) * (2:ℝ)^j * ((2:ℝ)^(h-j))^a) by
    rw [this]
    ring
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_right, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem singletonSort (hp : xs.Perm ys) (hl : xs.length ≤ 1) :
    Build a xs ys 0 := by
  have h := hp.length_eq
  match xs, ys with
  | [], [] => exact Build.refl _ le_rfl
  | [], _ :: _ | _ :: _, [] => simp at h
  | [x], y :: ys =>
    have hy : ys = [] := by simpa using h.symm
    subst ys
    have he : x = y := by simpa using hp
    subst y
    exact Build.refl _ le_rfl
  | _ :: _ :: _, _ :: _ => simp at hl

theorem binarySort (ha : 0 ≤ a) (hp : xs.Perm ys) (hn : ys.Nodup)
    (hl : ys.length ≤ 2^h) : Build a xs ys (sortDyadic a h) := by
  induction h generalizing xs ys with
  | zero =>
    have h₀ : sortDyadic a 0 = 0 := by simp [sortDyadic]
    rw [h₀]
    exact singletonSort hp (by simpa [hp.length_eq] using hl)
  | succ h ih =>
    rw [sortDyadic_step]
    have hl' : ys.length ≤ 2 * 2^h := by simpa [pow_succ, mul_comm] using hl
    have g : ∀ ts, List.length ts = 2 → Covers ts xs →
        Build a xs (gather ts xs) (groupDyadic a (h+1)) := by
      intro ts ht hc
      refine gatherBuild (w := 1) ha (groupDyadic a) ?_ ?_ ht hc ?_
      · intro u v hu hv
        simpa [groupDyadic] using (singletonSort (a:=a) hu hv)
      · intro i
        rw [groupDyadic_step]
        norm_num
      · simpa [hp.length_eq] using hl
    simpa using sortStep hp hn hl' g (fun hu hd hv => ih hu hd hv)

/-- Sorting bound obtained by two-way destination partition at every depth. -/
theorem binary {a : ℝ} (ha : 0 ≤ a) {n h : ℕ} (hn : n ≤ 2^h) {xs : List ℕ}
    (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤
      6 * ∑ j ∈ Finset.range h, ((j:ℝ)+1) * (2:ℝ)^j * ((2:ℝ)^(h-j))^a :=
  binarySort ha hp List.nodup_range (by simpa using hn)

end Reversals.UB
end
