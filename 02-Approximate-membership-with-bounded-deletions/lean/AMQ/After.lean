module

public import AMQ.Gate
public import AMQ.Last

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

theorem log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  · exact log_nonneg (by exact_mod_cast h)

theorem next_nonneg {τ' φ : ℝ} {K e : ℕ} (hr : 0 ≤ r) (ht : 0 < τ') (hp : 0 < φ) :
    0 ≤ nextErr r τ' h K N d e φ := by
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hc := log_nat_nonneg (K.choose d)
  have he := log_nat_nonneg (N.choose e)
  unfold nextErr
  positivity

theorem Landing.after {τ' φ : ℝ} {e : ℕ} {y : Ω → a.Landing h} {E : Ω → Prop}
    (hy : ∀ i, (y i).Valid hk N)
    (hr : Landing.Rich p y N ((r+log 2)/τ'+a.certCost (h+1))) (hr' : 0 ≤ r)
    (ht : 0 < τ') (hp : 0 < φ) (hz : φ ≤ p.prob E)
    (hl : ∀ i, E i → (y i).loss (Nat.le_of_succ_le hk) ≤ e)
    (he : e ≤ N) (hq : h*(b*d) ≤ N-e)
    (hf : ∀ i, E i → (y i).x.score (Nat.le_of_succ_le hk) ≤ z) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (q : Law Ξ) (x : Ξ → a.Row h),
      (∀ i, (x i).Valid (Nat.le_of_succ_le hk) (N-e)) ∧
      Arena.Rich q x (N-e) (nextErr r τ' h a.K N d e φ) ∧
      ∀ i, (x i).score (Nat.le_of_succ_le hk) ≤ z := by
  obtain ⟨x,hx,hx',hscore,_⟩ := Landing.trim hy hr (hp.trans_le hz) hl he hq
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hc : 0 ≤ a.certCost (h+1) := cert_nonneg
  have hle : ((r+log 2)/τ'+a.certCost (h+1)+log 2)/p.prob E + log (N.choose e) +
      log (a.K.choose d) ≤ nextErr r τ' h a.K N d e φ := by
    exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hz)
      le_rfl) le_rfl
  exact ⟨_,_,p.restrict E (hp.trans_le hz),x,hx,
    ⟨(sub_le_sub_left hle _).trans hx'.source,(sub_le_sub_left hle _).trans hx'.labels⟩,
    fun i => (hscore i).trans_le (hf i i.property)⟩

theorem terminal_test {x : Ω → a.Row 0} {δ : ℝ}
    (hv : ∀ i, (x i).Valid (Nat.zero_le k) N) (hr : Rich p x N r)
    (hz : ∀ i, (x i).score (Nat.zero_le k) ≤ z) (hz' : z < a.P) (hle : N ≤ a.n)
    (hg : TerminalOK a.n k d a.K N a.H r δ) : -δ < a.rate 0 N + z := by
  obtain ⟨i⟩ := p.sample_exists
  have hl := ((x i).floor (Nat.zero_le k)).trans (((x i).low_le _).trans (hz i))
  exact lt_of_not_ge fun h => hg _ _ hl hle h (last hv hr hz hz')
end
end AMQ.Arena
