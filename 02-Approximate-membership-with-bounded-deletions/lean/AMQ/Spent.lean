module

public import AMQ.Branch
public import AMQ.PrefixBound
public import AMQ.EntropyBudget

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

def waste (n k b d h M K : ℕ) (H r ρ : ℝ) : ℝ :=
  ((n:ℝ)-M + M*(((h+1:ℕ):ℝ)*d/H) +
    (((h*(b*d):ℕ):ℝ) + d + ((k-(h+1):ℕ):ℝ)*d)*log (K/H) +
      2*((h+1:ℕ):ℝ)*log (K.choose d)+2*r+d*ρ)/n

variable {E : Ω → Cert u h} {i : Fin b}

theorem Pick.joint (hp : Pick p x E hk N r z ρ i) (hs : h*(b*d)+d ≤ N) :
    log (N.descFactorial (h*(b*d)+d)) - (r+d*ρ) ≤
      p.H (fun j => ((x j).U,(x j).W i)) (fun j => (x j).base) := by
  let q := h*(b*d)
  have hn : (0:ℝ) < N.descFactorial q := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show q ≤ N by unfold q; omega)
  have hd : (0:ℝ) < (N-q).descFactorial d := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show d ≤ N-q by unfold q; omega)
  have hl := log_le_log hd (show ((N-q).descFactorial d : ℝ) ≤ ((N-q:ℕ):ℝ)^d by
    exact_mod_cast Nat.descFactorial_le_pow (N-q) d)
  rw [log_pow] at hl
  have he := p.H_refine (fun j => (x j).W i)
    (Z := fun j => ((x j).base,(x j).U))
    (Y := fun j => ((x j).ctx (E j),(x j).S)) (by
      intro i j hij
      simp only [Row.base,Row.ctx,Prod.mk.injEq] at *
      tauto)
  change log (N.descFactorial (q+d)) - _ ≤ _
  rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_right q d),
    Nat.add_sub_cancel_left,Nat.cast_mul,log_mul hd.ne' hn.ne',p.chain]
  dsimp only [q] at *
  linarith only [hp.rest,hp.deficit,hl,he]

theorem Pick.ref (hp : Pick p x E hk N r z ρ i) (hs : M+h*(b*d)+d=N) :
    d * log (M+d : ℕ) -
      p.H (fun j => (x j).W i) (fun j => ((x j).ctx (E j),(x j).pool)) ≤ d*ρ := by
  rw [show M+d=N-h*(b*d) by omega]
  refine le_trans (sub_le_sub_left ?_ _) hp.deficit
  apply p.H_refine
  intro w j hj
  simp only [Row.ctx,Row.pool,Prod.mk.injEq] at *
  exact ⟨hj.1,by rw [hj.1.2.2.2.1,hj.2]⟩

theorem Pick.budget (hp : Pick p x E hk N (r+a.certCost (h+1)) z ρ i)
    (he : Ticket x E hk) (hr : Rich p x N r)
    (hv : ∀ j, (x j).Valid hk N)
    (hc : ∀ j, (a.A (x j).T (x j).F).card ≤ a.K)
    (hsize : M+h*(b*d)+d=N) (hM : M ≤ a.n)
    (hl : -1 ≤ l) (hu : ∀ j, (x j).low hk ≤ l) :
    M * p.H (fun j => (x j).W i) (fun j => (x j).ctx (E j)) -
      d * (∑ w, p.entryH (fun j => (hv j).tail_size i hsize) (fun j => (x j).ctx (E j))
        (fun j => (x j).W i) w) ≤
      d * (a.n*(a.rate (h+1) N + l + waste a.n k b d h M a.K a.H r ρ)) := by
  have B : p.EntropyBudget (fun j => (x j).T) (fun j => (x j).F) (fun j => (x j).Z)
      (fun j => (x j).U) (fun j => (x j).W i) E (fun j => (x j).S)
      (fun j => (x j).Y i) a.A a.V N M (k-(h+1)) a.V.card a.K (a.certCost (h+1)) r := by
    refine ⟨hsize,Nat.sub_le _ _,a.hv,a.hK,rfl,hc,?_,?_,fun j => (hv j).ins,
      fun j => (hv j).labels.tail.mem,fun j t' => (mem_sdiff.mp ((hv j).labels.head_mem i t')).1,
      ?_,fun j => (hv j).tail_size i hsize,hr.source,?_⟩
    · intro j
      exact (hv j).safe.trans (safe_subset _ _ _ _ _ _ _)
    · intro j w hw t'
      exact safe_subset _ _ _ _ _ _ _ ((hv j).past w hw t')
    · intro j
      ext t'
      simp only [Row.Y, Row.pool, mem_sdiff,mem_union]
      tauto
    · exact he.cost p hc _ (fun c => a.A c.1 c.2.1) (fun _ => rfl)
  have ht := B.tail a.he (hp.joint (by omega))
  have ha := he.block p i hv hu
  have hn : (0:ℝ) < a.n := by exact_mod_cast a.hn
  have hs : (M:ℝ) * l ≤ a.n * l + (a.n - (M:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ a.n-(M:ℝ) from
      sub_nonneg.mpr (by exact_mod_cast hM))]
  unfold rate waste
  rw [mul_add (a.n:ℝ),mul_add (a.n:ℝ),mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']
  simp only [entryH,Row.ctx,H,certCost] at ht ha ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d)]
end
end AMQ.Arena
