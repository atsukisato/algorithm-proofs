module

public import AMQ.StepData
public import AMQ.Crossing
public import AMQ.Select

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

variable {C : ℝ}
theorem cert_nonneg : 0 ≤ a.certCost h := by
  unfold certCost
  apply mul_nonneg (by positivity)
  rcases Nat.eq_zero_or_pos (a.K.choose d) with hx|hx
  · simp [hx]
  · exact log_nonneg (by exact_mod_cast hx)

set_option maxHeartbeats 800000 in
theorem forward (hv : ∀ j, (x j).Valid hk N)
    (hr : Rich p x N r) (hz : ∀ j, (x j).score hk ≤ z)
    (hz' : z < a.P) (hu : z ≤ C+1) (hD : a.rate (h+1) N + z ≤ 1)
    (hl : -1 ≤ l) (hlz : l ≤ z)
    (hlow : ∀ j, l ≤ (x j).low hk ∧ (x j).low hk ≤ l+η/2)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hn : StepOK a.n k b d h N a.K a.H r C η) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (q : Law Ξ) (y : Ξ → a.Landing h),
      (∀ j, (y j).Valid hk N) ∧ Landing.Rich q y N (r+a.certCost (h+1)) ∧
      (∀ j, l ≤ (y j).x.score (Nat.le_of_succ_le hk)) ∧
      q.avg (fun j => (y j).x.score (Nat.le_of_succ_le hk)) ≤ z+η ∧
      q.avg (fun j => ((y j).loss (Nat.le_of_succ_le hk) : ℝ) / d) ≤
        a.rate (h+1) N + l + η := by
  obtain ⟨M,J,L,w,ρ,t,scale,θ,ξ,hs,hM,hs',hL,hw,hzL,hρ,hJ,hJM,hξ,
    hscale,ht,ht',hpar,hfinal⟩ := hn
  have hc (j) := (x j).good hk ((hz j).trans_lt hz')
  obtain ⟨E,he⟩ := get_ticket hv (by omega) hc
  obtain ⟨i,hp⟩ := he.pick hr hv hc hz hs' hL hw hzL
    ((add_le_add (div_le_div_of_nonneg_right (show z+1 ≤ C+2 by linarith) hL.le)
      le_rfl).trans hρ)
  let hY := fun j => (hv j).tail_size i hs
  let C₀ := fun j => (x j).ctx (E j)
  let W := fun j => (x j).W i
  let S := fun j => (x j).pool
  have hc' (j) := (x j).crossSafe_eq hk (E j) i
  have hsafe (j) : (x j).Y i ⊆ a.crossSafe hk (C₀ j) (W j) := by
    unfold C₀ W
    rw [hc']
    intro c hh
    exact (hv j).kept i (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hh).1).1,
      (mem_sdiff.mp hh).2⟩)
  have hb := hp.budget he hr hv hc hs hM (show -1 ≤ l+η/2 by linarith)
    (fun j => (hlow j).2)
  obtain ⟨j,_,hj⟩ := p.prefix_bound hY C₀ W S (fun c => a.A c.1 c.2.1) (a.crossSafe hk)
    (fun j => ((hv j).pool_size.trans (by omega)))
    (fun _ => rfl) (fun j => (hv j).labels.head_mem i) hsafe
    (fun j => sdiff_subset.trans ((hv j).safe.trans (safe_subset _ _ _ _ _ _ _)))
    (fun j => Nat.cast_le.mpr (hc j)) hJ hJM hξ hscale ht ht' (hp.ref hs) hpar hb
  have hnn : 0 ≤ p.prefixLoss hY C₀ W S (a.crossSafe hk) j := by
    unfold prefixLoss avg
    exact sum_nonneg fun v _ => mul_nonneg ((p.prefixPair hY C₀ j).pos v).le (by positivity)
  have hf := hfinal (a.rate (h+1) N + (l+η/2)) _ (by linarith) hnn hj
  obtain ⟨Ξ,inst,q,y,hy,hr',hl',hz'',heq⟩ := crossing hv hc hr hp
    (le_add_of_nonneg_right cert_nonneg) (fun j => (hlow j).1) hY (a.crossSafe hk) hc' j
  refine ⟨Ξ,inst,q,y,hy,hr',hl',hz'',heq.trans_le ?_⟩
  exact hf.trans_eq (by ring)


def band (C η : ℝ) := 1/((⌊(C+1- -1)/(η/2)⌋₊:ℝ)+1)
theorem band_pos (C η : ℝ) : 0 < band C η := by unfold band; positivity

theorem split_low (hv : ∀ j, (x j).Valid hk N)
    (hr : Rich p x N r) (hr' : 0 ≤ r) (hz : ∀ j, (x j).score hk ≤ z)
    (hz' : z < a.P) (hu : z ≤ C+1) (hD : a.rate (h+1) N + z ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hn : StepOK a.n k b d h N a.K a.H ((r+log 2)/band C η) C η) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (q : Law Ξ) (y : Ξ → a.Landing h) (l : ℝ),
      (∀ j, (y j).Valid hk N) ∧
      Landing.Rich q y N ((r+log 2)/band C η+a.certCost (h+1)) ∧
      -1 ≤ l ∧ l ≤ z ∧ (∀ j, l ≤ (y j).x.score (Nat.le_of_succ_le hk)) ∧
      q.avg (fun j => (y j).x.score (Nat.le_of_succ_le hk)) ≤ z+η ∧
      q.avg (fun j => ((y j).loss (Nat.le_of_succ_le hk) : ℝ) / d) ≤
        a.rate (h+1) N + l + η := by
  have hall : 1 ≤ p.prob (fun _ => True) := by simp [prob,p.total]
  obtain ⟨E,l,_,hE,hl,_,he⟩ := p.select_interval _ (fun j => (x j).low hk) one_pos hall
    (fun j _ => ⟨(x j).floor hk, ((x j).low_le hk).trans ((hz j).trans hu)⟩) (half_pos hη)
  have hp := (band_pos C η).trans_le hE
  have hh := hr.restrict hv hp
  have hrle := div_le_div_of_nonneg_left (add_nonneg hr' (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    (band_pos C η) hE
  have hx : Rich (p.restrict E hp) (fun i => x i) N ((r+log 2)/band C η) :=
    ⟨(sub_le_sub_left hrle _).trans hh.source,(sub_le_sub_left hrle _).trans hh.labels⟩
  obtain ⟨i⟩ := (p.restrict E hp).sample_exists
  have hlz : l ≤ z := (he i i.property).1.trans (((x i).low_le hk).trans (hz i))
  obtain ⟨Ξ,inst,q,y,hy,hry,hl',hz'',he'⟩ := forward (Ω := {i // E i}) (x := fun i => x i.val) (fun i => hv i.val) hx (fun i => hz i.val)
    hz' hu hD hl hlz (fun i => he i i.property) hη hη' hn
  exact ⟨Ξ,inst,q,y,l,hy,hry,hl,hlz,hl',hz'',he'⟩

theorem rate_succ (a : Arena τ u m k b d) (hk : h+1 ≤ k) {e : ℕ} (he : e ≤ N) :
    a.rate h (N-e) = a.rate (h+1) N - budget a.n d a.ε * (1-e/(d:ℝ)) := by
  have hd : (0:ℝ) < d := by exact_mod_cast a.hd
  have hn : (0:ℝ) < a.n := by exact_mod_cast a.hn
  unfold rate budget
  rw [Nat.cast_sub he,show k-h=k-(h+1)+1 by omega,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
end
end AMQ.Arena
