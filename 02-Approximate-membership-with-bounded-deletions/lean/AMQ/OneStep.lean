module

public import AMQ.Gate
public import AMQ.After

@[expose] public section

/-!
# One stage for an unbounded normalized budget

A strict gap below one leaves an event of positive mass with fewer lost
keys than inserted keys. A common integral removal count on this event
keeps the resulting loss of charge large enough for the terminal test.
-/

namespace AMQ.Arena

open Real
open scoped Classical

variable {τ Ω : Type} {u m b d : ℕ} {a : Arena τ u m 1 b d} [Fintype Ω]
    {p : Law Ω} {x : Ω → a.Row 1} {δ z r : ℝ}

private theorem one_charge {e : ℕ} (hδ : 0 < δ) (hR : a.rate 1 a.n ≤ 2)
    (hS : 4*((largeCap δ:ℝ)+3)/δ ≤ budget a.n d a.ε)
    (he : e ≤ a.n) (hl : e/(d:ℝ) ≤ 1-δ/4) :
    a.rate 0 (a.n-e) + (largeCap δ:ℝ) ≤ -1 := by
  have hs : 0 ≤ budget a.n d a.ε := le_trans (by positivity) hS
  have hc : (largeCap δ:ℝ)+3 ≤ budget a.n d a.ε * (1-e/(d:ℝ)) := by
    have hh := (div_le_iff₀ hδ).mp hS
    have hfrac : δ/4 ≤ 1-e/(d:ℝ) := by linarith only [hl]
    linarith only [hh,mul_le_mul_of_nonneg_left hfrac hs]
  rw [rate_succ a (le_refl 1) he]
  linarith only [hc,hR]

private theorem one_round (d : ℕ) (hd : 0 < d) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ e : ℕ, e ≤ d ∧ e/(d:ℝ) ≤ 1-δ/4 ∧
      ∀ j : ℕ, j/(d:ℝ) ≤ 1-δ/4 → j ≤ e := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let e := ⌊(1-δ/4)*d⌋₊
  have he : (e:ℝ) ≤ (1-δ/4)*d := Nat.floor_le
    (mul_nonneg (by linarith only [hδ']) hd'.le)
  refine ⟨e,?_,(div_le_iff₀ hd').mpr he,fun j hj =>
    Nat.le_floor ((div_le_iff₀ hd').mp hj)⟩
  exact_mod_cast he.trans (mul_le_of_le_one_left hd'.le (by linarith only [hδ]))

/-- In a single sufficiently large step the normalized excess plus the
initial score exceeds one minus any prescribed positive tolerance. -/
theorem one_step
    (hv : ∀ i, (x i).Valid (le_refl 1) a.n) (hr : Rich p x a.n r) (hr' : 0 ≤ r)
    (hz : ∀ i, (x i).score (le_refl 1) ≤ z)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hP : (largeCap δ:ℝ)+3 < a.P)
    (hR : -1 ≤ a.rate 1 a.n)
    (hS : 4*((largeCap δ:ℝ)+3)/δ ≤ budget a.n d a.ε)
    (hg : OneGate a.n b d a.K a.H r δ) :
    1-δ < a.rate 1 a.n + z := by
  by_contra! hbad
  obtain ⟨hstep,hd,hend⟩ := hg
  have hu : z ≤ 1 + (1:ℝ) := by linarith only [hR,hδ,hbad]
  have hz' : z < a.P := by linarith only [hP,hu,Nat.cast_nonneg (α := ℝ) (largeCap δ)]
  have hD : a.rate 1 a.n + z ≤ 1 := by linarith only [hbad,hδ]
  have hη : largeError δ ≤ 1 := by unfold largeError; linarith only [hδ']
  obtain ⟨Ξ,inst,q,y,l,hy,hry,hl,hlz,hf,havg,he⟩ :=
    split_low (h := 0) hv hr hr' hz hz' hu hD (largeError_pos hδ) hη hstep
  obtain ⟨E,hE,hgood⟩ := large_jump q hδ hδ' (fun i => (y i).x.score (Nat.zero_le 1))
    (fun i => (y i).loss (Nat.zero_le 1)) hbad hl hlz hR hf havg he
  obtain ⟨e,he',hfrac,hround⟩ := one_round d a.hd hδ hδ'
  have hn := he'.trans hd
  obtain ⟨Ω',fi,q',x',hx',hrich,hscore⟩ :=
    Landing.after hy hry hr' (band_pos 1 (largeError δ)) (largeProb_pos hδ) hE
      (fun i hi => hround _ (hgood i hi).1) hn (by simp) (fun i hi => (hgood i hi).2)
  have htest := terminal_test hx' hrich hscore (by linarith only [hP])
    (Nat.sub_le _ _) (hend e he')
  have hbound : a.rate 1 a.n ≤ 2 := by linarith only [hl,hlz,hD]
  exact htest.not_ge (one_charge hδ hbound hS hn hfrac)

end AMQ.Arena
