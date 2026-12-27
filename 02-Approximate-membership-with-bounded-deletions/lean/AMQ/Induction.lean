module

public import AMQ.After

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

set_option maxHeartbeats 600000 in
/-- The resampling proof for bounded step size. All measures, alphabets
and entropy comparisons used by this induction are finite. -/
theorem bounded {x : Ω → a.Row h} {hk : h ≤ k} {C s₀ δ : ℝ} {single : Bool}
    (hv : ∀ i, (x i).Valid hk N) (hr : Rich p x N r) (hr' : 0 ≤ r)
    (hz : ∀ i, (x i).score hk ≤ z)
    (hle : N ≤ a.n) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hP : C+1 < a.P) (hC : 1 ≤ C) (hs₀ : 0 < s₀)
    (hs : s₀ ≤ budget a.n d a.ε) (hsC : budget a.n d a.ε ≤ C)
    (hone : single = true → d=1)
    (hR : -C + h * budget a.n d a.ε ≤ a.rate h N)
    (hg : Gate a.n k b d a.K a.H s₀ C h N r δ) :
    target single h (budget a.n d a.ε) - δ < a.rate h N + z := by
  induction h generalizing Ω N r δ z with
  | zero =>
    rw [target_zero,zero_sub]
    rw [Gate] at hg
    by_cases h : z < a.P
    · exact terminal_test hv hr hz h hle hg
    push_cast at hR
    linarith
  | succ h ih =>
    let s := budget a.n d a.ε
    have hs' := hs₀.le.trans hs
    by_contra! hbad
    have hD := (show a.rate (h+1) N+z ≤ 1 by
      linarith only [hbad,target_lt_one single (h+1) hs',hδ])
    have hb : -C ≤ a.rate (h+1) N :=
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs')).trans hR
    have hcap : z ≤ C+1 := by linarith
    have hη := jumpError_pos hC hδ
    have hη' : jumpError C δ ≤ 1 := by
      unfold jumpError
      rw [div_le_iff₀ (by linarith : 0 < 3*(C+1))]
      linarith
    rw [Gate] at hg
    obtain ⟨hstep,hroom,hnext⟩ := hg
    obtain ⟨Ξ,inst,q,y,l,hy,hry,hl,hlz,hfloor,hcost,hloss⟩ :=
      split_low hv hr hr' hz (hcap.trans_lt hP) hcap hD hη hη' hstep
    obtain ⟨E,e,hprob,hbound,he⟩ := jump_step q single h hs₀ hC hs hsC hδ a.hd hone
      (fun j => (y j).x.score (Nat.le_of_succ_le hk))
      (fun j => (y j).loss (Nat.le_of_succ_le hk)) hbad hl hlz hb hfloor hcost hloss
    have heN : e ≤ N := by omega
    have hp := jumpProb_pos s₀ hC hδ
    have ht := band_pos C (jumpError C δ)
    let z' := target single h s - δ/4 - a.rate h (N-e)
    have hscore (j) (hj : E j) : (y j).x.score (Nat.le_of_succ_le hk) ≤ z' := by
      unfold z' s
      rw [rate_succ a hk heN]
      linarith only [(he j hj).2]
    obtain ⟨Ξ',inst',q',x',hv',hrx,hz'⟩ :=
      Landing.after hy hry hr' ht hp hprob (fun j hj => (he j hj).1) heN (by omega) hscore
    have hn : -C + h*budget a.n d a.ε ≤ a.rate h (N-e) := by
      rw [rate_succ a hk heN]
      rw [Nat.cast_succ] at hR
      linarith only [hR,mul_nonneg hs' (show 0 ≤ (e:ℝ)/d by positivity)]
    have hi := ih (hk := Nat.le_of_succ_le hk) hv' hrx (next_nonneg hr' ht hp) hz'
      (by omega) (by positivity : 0 < δ/4) (by linarith) hn (hnext e hbound)
    unfold z' s at hi
    linarith
end
end AMQ.Arena
