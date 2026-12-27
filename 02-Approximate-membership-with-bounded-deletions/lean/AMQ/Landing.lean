module

public import AMQ.Arena

@[expose] public section

/-!
# Retaining a fixed number of old labels at a stage transition

The row contains the new machine state, whereas F denotes the state
before applying the block B. The old set may still contain unsafe labels.
Remove these, and if necessary discard additional labels without touching
any remaining branch labels. The state and the continuation do not change.
-/

namespace AMQ.Arena

noncomputable section
open Real Finset Terminal
open scoped Classical

variable {τ : Type} {u m k b d h N e : ℕ}

/-- A stage immediately after the update, before trimming the old set. -/
structure Landing (a : Arena τ u m k b d) (h : ℕ) where
  x : a.Row h
  F : Fin (2^m)
  B : Finset (Fin u)

namespace Landing

variable {a : Arena τ u m k b d} (y : a.Landing h)

def loss (hk : h ≤ k) := (y.x.S \ y.x.keep hk).card

structure Valid (hk : h+1 ≤ k) (N : ℕ) : Prop where
  size : y.x.S.card = N
  old : y.x.S ⊆ a.V
  ins : ∀ i j, y.x.Z i j ∈ a.V
  sep : ∀ i j, y.x.Z i j ∉ y.x.S
  labels : Terminal.Valid y.x.S y.x.R
  past : ∀ i : Fin k, i.val < k-h → ∀ j, y.x.Z i j ∈ y.x.keep (Nat.le_of_succ_le hk)
  future : FreshOK a.A a.advance y.x.T y.x.F y.x.Z y.x.R (Nat.le_of_succ_le hk)
  kept : ∀ i, flat y.x.R i ∈ y.x.keep (Nat.le_of_succ_le hk)
  step : y.x.F = a.advance y.x.T y.F y.B (fresh y.x.Z h hk)
  count : y.B.card = d
  block : y.B ⊆ a.A y.x.T y.F
  cap : (a.A y.x.T y.F).card ≤ a.K

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (y : Ω → a.Landing h)

/-- Before shortening the old set, use the state before the transition
as the conditioning variable for the remaining reservoir. -/
structure Rich (N : ℕ) (r : ℝ) : Prop where
  source : (N+k*(d:ℝ))*log a.V.card - log N.factorial - r ≤
    p.H (fun i => ((y i).x.S,(y i).x.Z)) (fun i => (y i).x.T)
  labels : log (N.descFactorial (h*(b*d))) - r ≤ p.H (fun i => flat (y i).x.R)
    (fun i => ((y i).x.T,(y i).F,(y i).x.Z,(y i).x.S))

variable {p y} {hk : h+1 ≤ k} {r : ℝ}

theorem Rich.restrict (hr : Rich p y N r) (hy : ∀ i, (y i).Valid hk N)
    {E : Ω → Prop} (hz : 0 < p.prob E) :
    Rich (p.restrict E hz) (fun i => y i) N ((r+log 2)/p.prob E) := by
  constructor
  · exact p.condition_source E hz (fun i => (y i).x.T) (fun i => (y i).x.Z)
      (fun i => (y i).x.S) a.V (fun i => (hy i).size) rfl
      (fun i => (hy i).old) (fun i => (hy i).ins) hr.source
  · exact p.condition_labels E hz (fun i => (y i).x.T) (fun i => (y i).F)
      (fun i => (y i).x.Z) (fun i => (y i).x.S) (fun i => flat (y i).x.R)
      (fun i => (hy i).size) (fun i => (hy i).labels.inj) (fun i => (hy i).labels.mem)
      hr.labels

omit [Fintype Ω] in
private theorem select {z : a.Landing h} (hv : z.Valid hk N)
    (hl : z.loss (Nat.le_of_succ_le hk) ≤ e) (hq : h*(b*d) ≤ N-e) :
    ∃ S', S' ⊆ z.x.S ∧ S'.card = N-e ∧ S' ⊆ z.x.keep (Nat.le_of_succ_le hk) ∧
      ∀ i, flat z.x.R i ∈ S' := by
  let R := univ.image (flat z.x.R)
  let K := z.x.keep (Nat.le_of_succ_le hk)
  have hsub : R ⊆ z.x.S ∩ K :=
    image_subset_iff.mpr fun i _ => mem_inter.mpr ⟨hv.labels.mem i,hv.kept i⟩
  have hr : R.card ≤ N-e := by
    rw [show R = univ.image (flat z.x.R) from rfl, card_image_of_injective _ hv.labels.inj,
      card_univ,Fintype.card_fin]
    exact hq
  have hlarge : N-e ≤ (z.x.S ∩ K).card := by
    have hcard := card_sdiff_add_card_inter z.x.S K
    change (z.x.S \ K).card ≤ e at hl
    rw [hv.size] at hcard
    omega
  obtain ⟨S',hs,hk',hc⟩ := exists_subsuperset_card_eq hsub hr hlarge
  exact ⟨S',hk'.trans inter_subset_left,hc,hk'.trans inter_subset_right,
    fun i => hs (mem_image_of_mem _ (mem_univ i))⟩


private theorem trim_law (hy : ∀ i, (y i).Valid hk N) (hr : Rich p y N r)
    (hl : ∀ i, (y i).loss (Nat.le_of_succ_le hk) ≤ e)
    (he : e ≤ N) (hq : h*(b*d) ≤ N-e) :
    ∃ x : Ω → a.Row h,
      (∀ i, (x i).Valid (Nat.le_of_succ_le hk) (N-e)) ∧
      Arena.Rich p x (N-e) (r + log (N.choose e) + log (a.K.choose d)) ∧
      (∀ i, (x i).score (Nat.le_of_succ_le hk) = (y i).x.score (Nat.le_of_succ_le hk)) ∧
      (∀ i, (x i).low (Nat.le_of_succ_le hk) = (y i).x.low (Nat.le_of_succ_le hk)) := by
  choose S' hs hn hsafe hlabels using fun i => select (hy i) (hl i) hq
  let x : Ω → a.Row h := fun i => { (y i).x with S := S' i }
  refine ⟨x,?_,⟨?_,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · intro i
    exact ⟨hn i, (hs i).trans (hy i).old, (hy i).ins,
      fun j l hj => (hy i).sep j l (hs i hj),
      ⟨(hy i).labels.inj,hlabels i⟩,hsafe i,(hy i).past,(hy i).future⟩
  · have hsource := p.trim_source (fun i => (y i).x.T) (fun i => (y i).x.Z)
      (fun i => (y i).x.S) S' a.V he (fun i => (hy i).size) hn hs rfl
      (fun i => (hy i).old) hr.source
    obtain ⟨i⟩ := p.sample_exists
    have hd : d ≤ a.K := (hy i).count.symm.le.trans
      ((card_le_card (hy i).block).trans (hy i).cap)
    have hc := log_nonneg (show (1 : ℝ) ≤ a.K.choose d by
      exact_mod_cast (Nat.choose_pos hd : 1 ≤ a.K.choose d))
    exact le_trans (sub_le_sub_left (le_add_of_nonneg_right hc) _) hsource
  · have hstep (i j : Ω) (ht : (y i).x.T = (y j).x.T) (hf : (y i).F = (y j).F)
        (hz : (y i).x.Z = (y j).x.Z) (hb : (y i).B = (y j).B) :
        (y i).x.F = (y j).x.F := by
      rw [(hy i).step,(hy j).step,ht,hf,hz,hb]
    have hres := p.trim_labels (fun i => (y i).x.T) (fun i => (y i).F)
      (fun i => (y i).x.F) (fun i => (y i).x.Z) (fun i => (y i).x.S) S'
      (fun i => (y i).B) a.A (fun i => flat (y i).x.R) he (fun i => (hy i).size)
      hn hs (fun i => (hy i).count) (fun i => (hy i).block) (fun i => (hy i).cap)
      hstep (fun i => (hy i).labels.inj) hlabels hr.labels
    rw [show r + log (N.choose e) + log (a.K.choose d) =
      r + log (a.K.choose d) + log (N.choose e) by ring, ← sub_sub, ← sub_sub]
    exact hres

/-- Restrict to an event where at most e labels are unsafe, then keep
exactly N-e old labels. The scores are identical at every retained sample. -/
theorem trim (hy : ∀ i, (y i).Valid hk N) (hr : Rich p y N r)
    {E : Ω → Prop} (hz : 0 < p.prob E)
    (hl : ∀ i, E i → (y i).loss (Nat.le_of_succ_le hk) ≤ e)
    (he : e ≤ N) (hq : h*(b*d) ≤ N-e) :
    ∃ x : {i // E i} → a.Row h,
      (∀ i, (x i).Valid (Nat.le_of_succ_le hk) (N-e)) ∧
      Arena.Rich (p.restrict E hz) x (N-e)
        ((r+log 2)/p.prob E + log (N.choose e) + log (a.K.choose d)) ∧
      (∀ i, (x i).score (Nat.le_of_succ_le hk) = (y i.val).x.score (Nat.le_of_succ_le hk)) ∧
      (∀ i, (x i).low (Nat.le_of_succ_le hk) = (y i.val).x.low (Nat.le_of_succ_le hk)) :=
  trim_law (y := fun i : {i // E i} => y i.val) (fun i => hy i.val)
    (hr.restrict hy hz) (fun i => hl i.val i.property) he hq

end Landing
end
end AMQ.Arena
