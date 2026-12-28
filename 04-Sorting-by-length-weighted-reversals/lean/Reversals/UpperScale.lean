module
public import Reversals.UpperEstimate
public import Reversals.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A uniform bound for the cost of an explicit sorting schedule -/

@[expose] public section
namespace Reversals.UB

open Finset

variable {a : ℝ} {n : ℕ} {xs : List ℕ}

theorem wideBound (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hn : 2 ≤ n)
    (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤ 100000 * scale n a := by
  obtain ⟨d, hd, hb, hdiv⟩ := selectWidth ha ha' (Nat.succ_pos n.log2)
  obtain ⟨ls,hp',hc⟩ := small ha ha' (topCapacity hn) hd hb hp
  refine ⟨ls, hp', hc.trans ?_⟩
  obtain ⟨h₁, ht, _⟩ := Dyad.natlog hn
  have hl := h₁.trans ht
  have hw : 1 ≤ window (lg n) (1-a) := Dyad.window_ge hl (by linarith) (by linarith)
  have hal : 0 ≤ a * lg n := mul_nonneg ha (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hw hal
  have hdiv' : 1 + (↑(n.log2+1):ℝ)/d ≤ 4 * (1 + a * lg n * window (lg n) (1-a)) := by
    have hm := mul_le_mul_of_nonneg_left
      (show (↑(n.log2+1) : ℝ) ≤ 2 * lg n by push_cast; linarith) ha
    linarith only [hm, hmul, hdiv]
  rw [scale, ite_eq_left (show a ≤ 1 by linarith)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (capCost hn) (show (0:ℝ) ≤ 32 by norm_num))
      hdiv' (by positivity) (by positivity)).trans
  have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (show 0 ≤ 1 + a * lg n * window (lg n) (1-a) by linarith)
  linarith only [hnn]

theorem binaryBound (ha : 0 ≤ a) (ha' : a ≤ 2) (hn : 2 ≤ n)
    (hmass : (n:ℝ)^a * Dyad.mass a (n.log2+1) ≤ 1000 * scale n a)
    (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤ 100000 * scale n a := by
  obtain ⟨ls,hp',hc⟩ := binary ha (topCapacity hn) hp
  refine ⟨ls, hp', hc.trans ?_⟩
  have h : (∑ j ∈ range (n.log2+1), ((j:ℝ)+1) * (2:ℝ)^j * ((2:ℝ)^(n.log2+1-j))^a) ≤
      (8 * (n:ℝ)^a) * Dyad.mass a (n.log2+1) := by
    rw [Dyad.mass, Finset.mul_sum]
    exact Finset.sum_le_sum (fun _ hj => onePiece ha ha' hn (mem_range.mp hj))
  have hnn : 0 ≤ (n:ℝ)^a * Dyad.mass a (n.log2+1) := by
    unfold Dyad.mass Dyad.b
    positivity
  linarith only [h, hmass, hnn]

/-- This separates the combinatorial construction from the dyadic sum estimate. -/
theorem upper (hmass : ∀ {n : ℕ}, 2 ≤ n → ∀ {a : ℝ}, 1/2 ≤ a → a ≤ 2 →
    (n:ℝ)^a * Dyad.mass a (n.log2+1) ≤ 1000 * scale n a)
    {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 2 ≤ n) {xs : List ℕ}
    (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤ 100000 * scale n a := by
  rcases le_total a (1/2) with hsmall | hlarge
  · exact wideBound ha hsmall hn hp
  by_cases h₂ : a ≤ 2
  · exact binaryBound ha h₂ hn (hmass hn hlarge h₂) hp
  obtain ⟨ls,hp',hc⟩ := adjacent (a:=a) hp
  refine ⟨ls, hp', hc.trans ?_⟩
  rw [scale, ite_eq_right (show ¬a ≤ 1 by linarith), ite_eq_right h₂]
  linarith only [show 0 ≤ (n:ℝ)^2 * (2:ℝ)^a by positivity]

end Reversals.UB
end
