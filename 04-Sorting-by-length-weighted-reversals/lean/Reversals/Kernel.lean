module

public import Reversals.Scale
public import Reversals.Hill
public import Reversals.Project
public import Reversals.Count
public import Reversals.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Double counting across dyadic sample sizes

Multiply the inequality at size m by (n/m)^a. One move of length l
then contributes at most 160*l^a after summing over all dyadic sizes,
by the telescoping bound. The same computation works for one permutation
or for an arbitrary finite family of inputs.
-/

@[expose] public section
noncomputable section
namespace Reversals.Dyad

open Finset

private def weight (n j : ℕ) (a : ℝ) := ((n:ℝ) / 2^(j+1)) ^ a
private def arg (n l j : ℕ) := (2:ℝ)^(j+1) / n * l

private theorem point {a : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (l j : ℕ) :
    weight n j a * ψ 16 (arg n l j) ≤
      (l:ℝ)^a * (hill (arg n l j) - hill (arg n l (j+1))) := by
  have hd : arg n l (j+1) = 2 * arg n l j := by
    unfold arg
    rw [pow_succ (2:ℝ) (j+1)]
    ring
  by_cases hl : l = 0
  · subst l
    have hw : 0 ≤ weight n j a := by unfold weight; positivity
    have hz : ψ 16 0 ≤ 0 := by exact (min_le_left _ _).trans (by norm_num)
    simpa [arg] using mul_le_mul_of_nonneg_left hz hw
  have hx : 0 < arg n l j := by unfold arg; positivity
  rw [hd]
  have h := pay ha ha' (le_rfl : (16:ℝ) ≤ 16) hx
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ weight n j a by unfold weight; positivity)).trans ?_
  have he : weight n j a * (arg n l j) ^ a = (l:ℝ)^a := by
    unfold weight arg
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← mul_assoc, he]

private theorem one_move {a : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (l h : ℕ) :
    ∑ j ∈ range h, weight n j a * ψ 16 (arg n l j) ≤ 160 * (l:ℝ)^a := by
  refine (sum_le_sum (s := range h) (fun j _ => point hn ha ha' l j)).trans ?_
  rw [← mul_sum, sum_range_sub' (fun j => hill (arg n l j)) h, mul_comm 160]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := (hill_range (x := arg n l 0) (by unfold arg; positivity)).2
  have h2 := (hill_range (x := arg n l h) (by unfold arg; positivity)).1
  linarith

private theorem one_path {a : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (ls : List ℕ) (h : ℕ) :
    ∑ j ∈ range h, weight n j a * (ls.map fun (l : ℕ) => ψ 16 (arg n l j)).sum ≤
      160 * cost a ls := by
  induction ls with
  | nil => simp [show cost a [] = 0 by rfl]
  | cons l ls ih =>
    rw [show cost a (l::ls) = (l:ℝ)^a + cost a ls by rfl]
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    exact add_le_add (one_move hn ha ha' _ _) ih

private theorem weight_eq (n j : ℕ) (a c : ℝ) :
    c * (n:ℝ)^a * (((j:ℝ)+1) * b ((1-a)*((j:ℝ)+1))) =
      weight n j a * (c * ((2^(j+1):ℕ):ℝ) * (((2^(j+1):ℕ).log2):ℝ)) := by
  have h : b ((1-a) * ((j:ℝ)+1)) = 2^(j+1) / ((2:ℝ)^(j+1))^a := by
    rw [show (1-a)*((j:ℝ)+1) = ((j:ℝ)+1) - ((j:ℝ)+1)*a by ring, bsub, bmul,
      ← Nat.cast_add_one, bn]
  rw [h, Nat.log2_two_pow, weight, Real.div_rpow (by positivity) (by positivity)]
  push_cast
  ring

theorem mass_family {α : Type} {n : ℕ} (hn : 2 ≤ n) {a c : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (s : Finset α) (ls : α → List ℕ)
    (hp : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      c * m * (m.log2 : ℝ) * s.card ≤
        ∑ i ∈ s, ((ls i).map fun (l : ℕ) => ψ 16 ((m:ℝ)/n*l)).sum) :
    c * (n:ℝ)^a * mass a n.log2 * s.card ≤ 160 * ∑ i ∈ s, cost a (ls i) := by
  rw [mass, mul_sum, sum_mul]
  let summand (i : α) (j : ℕ) := weight n j a * ((ls i).map fun (l : ℕ) => ψ 16 (arg n l j)).sum
  refine le_trans (b := ∑ j ∈ range n.log2, ∑ i ∈ s, summand i j) ?_ ?_
  · apply sum_le_sum
    intro j hj
    have hl : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (i := 1) (j := j+1) (show 0 < 2 by decide) (by omega)
    have hu : 2^(j+1) ≤ n := (Nat.le_log2 (by omega)).mp (mem_range.mp hj)
    rw [weight_eq, mul_assoc]
    have hm := hp _ hl hu
    have hw : 0 ≤ weight n j a := by unfold weight; positivity
    have he := mul_le_mul_of_nonneg_left hm hw
    rw [mul_sum] at he
    simpa [summand, arg] using he
  · rw [sum_comm, mul_sum]
    exact sum_le_sum fun i _ => one_path hn ha ha' (ls i) _

private theorem nonneg (a : ℝ) (L : List ℕ) : 0 ≤ cost a L := by
  induction L with
  | nil => simp [show cost a [] = 0 by rfl]
  | cons l L ih =>
    rw [show cost a (l::L) = (l:ℝ)^a + cost a L by rfl]
    positivity

theorem mass_pointwise {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (ls : List ℕ)
    (hp : ∀ m : ℕ, 2 ≤ m → m ≤ n →
      1/32768 * m * (m.log2 : ℝ) ≤ (ls.map fun (l : ℕ) => ψ 16 ((m:ℝ)/n*l)).sum) :
    (n:ℝ)^a * mass a n.log2 ≤ 10000000 * cost a ls := by
  have h := mass_family (c := 1/32768) hn ha ha' ({()} : Finset Unit)
    (fun _ => ls) (fun m hm hmn => by simpa using hp m hm hmn)
  simp only [card_singleton, Nat.cast_one, mul_one, sum_singleton] at h
  linarith only [h, nonneg a ls]

theorem mass_lower {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 3/2) (ls : List ℕ → List ℕ)
    (hp : ∀ π ∈ words (List.range n), Path π (List.range n) (ls π)) :
    (n:ℝ)^a * mass a n.log2 * (words (List.range n)).card ≤
      10000000 * ∑ π ∈ words (List.range n), cost a (ls π) := by
  have h := mass_family (c := (1/4096)/2) hn ha ha' (words (List.range n)) ls
    (fun m hm hmn => by
      have hh := projection (by norm_num) (by norm_num) (Count.hard coding_lemma)
        logBound hm hmn ls hp
      norm_num at hh ⊢
      exact hh)
  have hc : 0 ≤ ∑ π ∈ words (List.range n), cost a (ls π) := by
    exact sum_nonneg fun _ _ => nonneg _ _
  linarith only [h,hc]

end Reversals.Dyad
end
end
