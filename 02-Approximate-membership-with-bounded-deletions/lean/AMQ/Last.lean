module

public import AMQ.Arena

@[expose] public section

/-!
# Terminal entropy budget

At depth zero all insertion blocks have been inserted. The score
bounds the logarithm of the accepted fraction for the remaining old
set. Only the insertion blocks are charged at the acceptance cap.
-/

namespace AMQ.Arena

noncomputable section

open Real Finset Terminal
open scoped Classical

variable {τ Ω : Type} {u m k b d N : ℕ} {a : Arena τ u m k b d}
  {hk : 0 ≤ k} {z r : ℝ}

/-- A zero-size acceptance set is possible only when N is zero.
Separating that case avoids taking a logarithmic ratio at zero. -/
private theorem accepted_cost (x : a.Row 0) (hx : x.Valid hk N)
    (hscore : x.score hk ≤ z) (hz : z < a.P) :
    log ((a.A x.T x.F).card.choose N) ≤ N * (log a.H + z) - log N.factorial := by
  let L := (a.A x.T x.F).card
  have hN : N ≤ L := hx.size.symm.le.trans
    ((card_le_card hx.safe).trans (card_le_card (safe_subset _ _ _ _ _ _ _)))
  have hbound := Law.log_choose_upper hN
  rcases Nat.eq_zero_or_pos L with h0 | hp
  · have hn : N = 0 := Nat.eq_zero_of_le_zero (hN.trans h0.le)
    simpa only [hn,Nat.cast_zero,zero_mul] using hbound
  have hp' : (0 : ℝ) < L := by exact_mod_cast hp
  have hcap : (L : ℝ) ≤ a.K := by exact_mod_cast x.good hk (hscore.trans_lt hz)
  have hr : (L : ℝ) / a.H - 1 ≤ z := by
    unfold Row.score at hscore
    rwa [avgCost, ite_eq_right (not_lt.mpr hcap)] at hscore
  have ht := (log_le_sub_one_of_pos (div_pos hp' a.pos)).trans hr
  rw [Real.log_div hp'.ne' a.pos.ne'] at ht
  exact hbound.trans (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (show log L ≤ log a.H + z by linarith) (Nat.cast_nonneg _)) _)

variable [Fintype Ω] {p : Law Ω} {x : Ω → a.Row 0}

private theorem insertion_cost (p : Law Ω) (hx : ∀ i, (x i).Valid hk N)
    (hscore : ∀ i, (x i).score hk ≤ z) (hz : z < a.P) :
    p.H (fun i => (x i).Z) (fun i => (((x i).T,(x i).F),(x i).S)) ≤
      k * (d : ℝ) * log a.K := by
  let code := fun c : (τ × Fin (2^m)) × Finset (Fin u) =>
    Fintype.piFinset (fun _ : Fin k => Fintype.piFinset (fun _ : Fin d => a.A c.1.1 c.1.2))
  have hmem (i : Ω) : (x i).Z ∈ code (((x i).T,(x i).F),(x i).S) := by
    refine Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr fun l => ?_
    have h := (hx i).past j (by simp) l
    simpa only [Row.keep,Safe] using h
  have hcard (i : Ω) : (code (((x i).T,(x i).F),(x i).S)).card ≤ (a.K^d)^k := by
    unfold code
    rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left ((x i).good hk ((hscore i).trans_lt hz)) d) k
  have h := p.H_le_const (fun i => (x i).Z) (fun i => (((x i).T,(x i).F),(x i).S))
    code hmem hcard
  rwa [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, ← mul_assoc] at h

/-- At the terminal stage the normalized charge is bounded below by
the negative entropy deficit, including the insertion-alphabet cost. -/
theorem last (hx : ∀ i, (x i).Valid hk N) (hr : Rich p x N r)
    (hscore : ∀ i, (x i).score hk ≤ z) (hz : z < a.P) :
    0 ≤ a.n * a.rate 0 N + N * z + k * (d : ℝ) * log (a.K / a.H) + r := by
  let T := fun i => (x i).T
  let F := fun i => (x i).F
  let S := fun i => (x i).S
  let Z := fun i => (x i).Z
  let C := fun i => (T i,F i)
  let X := fun i => (S i,Z i)
  have hf : p.H F T ≤ m * log 2 := by
    have h := p.H_le_const F T (fun _ => univ) (K := 2^m)
      (fun _ => mem_univ _) (fun _ => by simp)
    rwa [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  have hs : p.H S C ≤ N * (log a.H + z) - log N.factorial := by
    have hmem (i) : S i ∈ (a.A (T i) (F i)).powersetCard N :=
      mem_powersetCard.mpr ⟨(hx i).safe.trans (safe_subset _ _ _ _ _ _ _),(hx i).size⟩
    refine (p.H_code S C (fun c => (a.A c.1 c.2).powersetCard N) hmem).trans ?_
    rw [← p.avg_const (N * (log a.H + z) - log N.factorial)]
    refine p.avg_mono fun i => ?_
    rw [card_powersetCard]
    exact accepted_cost (x i) (hx i) (hscore i) hz
  have hi : p.H Z (fun i => (C i,S i)) ≤ k * (d : ℝ) * log a.K :=
    insertion_cost p hx hscore hz
  have hcost : p.H X T - p.H F T ≤ p.H X C :=
    p.H_change X T C F (fun _ _ h e => Prod.ext h e)
  have hc : p.H X C = p.H S C + p.H Z (fun i => (C i,S i)) := p.chain S Z C
  have ht : (N+k*(d:ℝ))*log a.V.card - log N.factorial - r ≤ p.H X T := hr.source
  have hn : (0 : ℝ) < a.n := by exact_mod_cast a.hn
  have hv : (0 : ℝ) < a.V.card := by exact_mod_cast a.hv
  have hK : (0 : ℝ) < a.K := by exact_mod_cast a.hK
  have hlog : log a.H = log a.ε + log a.V.card := Real.log_mul a.he.ne' hv.ne'
  rw [rate, Nat.sub_zero, mul_div_cancel₀ _ hn.ne', Real.log_div one_ne_zero a.he.ne',
    log_one, Real.log_div hK.ne' a.pos.ne', hlog]
  rw [hlog] at hs
  linarith only [hf,hs,hi,hcost,hc,ht]

end
end AMQ.Arena
