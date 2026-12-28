module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! Cubic levels and deterministic increments for the compaction stages. -/

@[expose] public section
namespace HalfSelection

def level (t : ℕ) : ℕ := 64 * t^3

/-- Maximum number of occupied packets at the start of a step. -/
def cap (N t x : ℕ) : ℕ := N * t / ((t+1) * 2^x)

structure Step (t j : ℕ) : Prop where
  large : 1024 ≤ t
  low : level (t+1) ≤ level t + j
  high : level t + j ≤ level (t+2)

variable {t j : ℕ}

lemma Step.range (h : Step t j) : 192*t^2 ≤ j ∧ j ≤ 2048*t^2 := by
  obtain ⟨ht, hl, hh⟩ := h
  unfold level at hl hh
  constructor <;> nlinarith

lemma Step.big (h : Step t j) : 8192*t^2 + 5*j + 2 ≤ 2^j := by
  have ht := h.large
  obtain ⟨hl, hu⟩ := h.range
  have h1 : 15 ≤ j := by nlinarith
  have h2 : j ≤ 2^(j-7) := by
    have hg : 8 ≤ j-7 := by omega
    have aux : ∀ a : ℕ, 8 ≤ a → a + 7 ≤ 2^a := by
      intro a ha
      induction a, ha using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ]; omega
    have := aux (j-7) hg
    omega
  have h3 := Nat.mul_le_mul_left (2^7) h2
  rw [← pow_add, Nat.add_sub_of_le (show 7 ≤ j by omega)] at h3
  omega

end HalfSelection
