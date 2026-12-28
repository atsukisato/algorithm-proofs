module

public import Reversals.Optimum
public import Reversals.Mass
public import Reversals.Kernel
public import Reversals.UpperScale
public import Reversals.LowerSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matching finite bounds for the worst case and the uniform mean -/
@[expose] public section
namespace Reversals
open Finset Dyad

lemma scale_positive {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) : 0 < scale n a := by
  obtain ⟨h1,h2,_⟩ := natlog hn
  have hl := h1.trans h2
  rw [scale]
  split
  · have hw := window_ge hl (show 0 ≤ 1-a by linarith) (by linarith)
    positivity
  · split
    · have hw := window_ge hl (show 0 ≤ a-1 by linarith) (by linarith)
      positivity
    · positivity

theorem uniform_upper {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    worst a n ≤ 100000 * scale n a := by
  obtain ⟨x,hx,he⟩ := (worst_spec a n).1
  obtain ⟨ls,hp,hc⟩ := UB.upper mass_upper ha hn (mem_words_iff_perm.mp hx)
  rw [← he]
  exact le_trans ((optimal_spec ha hx).2 ⟨ls,hp,rfl⟩) hc

private lemma total_lower {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (ls : List ℕ → List ℕ) (hp : ∀ π ∈ words (List.range n), Path π (List.range n) (ls π)) :
    scale n a * (words (List.range n)).card ≤
      10000000000 * ∑ π ∈ words (List.range n), cost a (ls π) := by
  have hs := mul_pos (scale_positive hn ha) (words_card_pos (List.range n))
  rcases le_total a (1/2) with ha'|ha'
  · linarith only [hs, LB.small coding_lemma hn ha ha' ls hp]
  rcases le_total a (3/2) with ha''|ha''
  · have hm := mul_le_mul_of_nonneg_right (mass_low hn ha' ha'')
      (words_card_pos (List.range n)).le
    linarith only [hm, mass_lower hn ha' ha'' ls hp]
  · have hpr := projection (by norm_num) (by norm_num) (Count.hard coding_lemma)
      logBound (le_refl 2) hn ls hp
    have he : Nat.log2 2 = 1 := by decide
    norm_num [he] at hpr
    have h := LB.large hn ha'' ls hp (by
      norm_num
      exact le_trans (by gcongr; norm_num) hpr)
    linarith only [hs,h]

theorem uniform_lower {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    scale n a / 10000000000 ≤ mean a n := by
  obtain ⟨ls,hls⟩ := optimal_paths ha n
  have h := total_lower hn ha ls (fun x hx => (hls x hx).1)
  rw [sum_congr rfl (fun x hx => (hls x hx).2)] at h
  rw [mean, le_div_iff₀ (words_card_pos _)]
  linarith only [h]

/-- A sufficient condition on one input, independent of the exponent. -/
theorem pointwise_lower {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {π ls : List ℕ} (hp : Path π (List.range n) ls)
    (hl : (1/32768:ℝ)*n*n.log2 ≤ (((ls.map Nat.log2).sum:ℕ):ℝ))
    (hpj : ∀ m : ℕ, 2 ≤ m → m ≤ n → (1/32768:ℝ)*m*m.log2 ≤
      (ls.map fun l : ℕ => ψ 16 ((m:ℝ)/n*l)).sum) :
    scale n a / 10000000000 ≤ cost a ls := by
  have hs := scale_positive hn ha
  rcases le_total a (1/2) with ha' | ha'
  · linarith only [hs,LB.smallOne hn ha ha' hp (by linarith only [hl])]
  rcases le_total a (3/2) with ha'' | ha''
  · linarith only [mass_low hn ha' ha'', mass_pointwise hn ha' ha'' ls hpj]
  · have h2 := hpj 2 le_rfl hn
    have he : Nat.log2 2 = 1 := by decide
    have h := LB.largeOne hn ha'' hp (by norm_num [he] at h2 ⊢; exact h2)
    linarith only [hs,h]

end Reversals
end
