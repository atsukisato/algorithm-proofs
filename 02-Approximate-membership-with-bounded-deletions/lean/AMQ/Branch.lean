module

public import AMQ.Arena
public import AMQ.Reservoir

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

namespace Row
variable (y : a.Row (h+1))
def U := flat (rest y.R)
def pool := y.S \ univ.image y.U
def W := head y.R
def Y (i : Fin b) := y.pool \ univ.image (y.W i)
def child (hk : h+1 ≤ k) (i : Fin b) : a.Row h :=
  ⟨y.T,a.advance y.T y.F (block y.R i) (fresh y.Z h hk),y.Z,y.S,rest y.R⟩
def value (hk : h+1 ≤ k) (i : Fin b) :=
  (y.child hk i).score (Nat.le_of_succ_le hk)
def base := (y.T,y.F,y.Z,y.S)
def ctx (E : Fin (h+1) → Finset (Fin u)) := (y.T,y.F,y.Z,y.U,E)

variable {y}
theorem Valid.pool_size (hv : y.Valid hk N) : y.pool.card = N-h*(b*d) := by
  have he : univ.image y.U ⊆ y.S :=
    image_subset_iff.mpr fun j _ => hv.labels.tail.mem j
  rw [pool,card_sdiff_of_subset he,hv.size,
    U,card_image_of_injective _ hv.labels.tail.inj,card_univ,Fintype.card_fin]

theorem Valid.tail_size (hv : y.Valid hk N) (i : Fin b) (hs : M+h*(b*d)+d = N) :
    (y.Y i).card = M := by
  have he : univ.image (y.W i) ⊆ y.pool :=
    image_subset_iff.mpr fun j _ => hv.labels.head_mem i j
  rw [Y,card_sdiff_of_subset he,hv.pool_size,show (univ.image (y.W i)).card = d
    from (hv.labels.block_ok i).2]
  omega

theorem Valid.kept (hv : y.Valid hk N) (i : Fin b) :
    y.S \ block y.R i ⊆ (y.child hk i).keep (Nat.le_of_succ_le hk) := by
  intro c hc
  have hm := hv.safe (mem_sdiff.mp hc).1
  rw [keep,Safe] at hm
  exact ((mem_filter.mp hm).2 i).resolve_left (mem_sdiff.mp hc).2

theorem split_iff (y w : a.Row (h+1)) :
    flat y.R = flat w.R ↔ (y.U,y.W) = (w.U,w.W) := by
  constructor
  · intro he
    have eq : y.R = w.R := (flatEquiv u b d _).injective he
    simp only [U,W,eq]
  · intro he
    rcases Prod.mk.inj he with ⟨hU,hW⟩
    funext j
    obtain ⟨i,rfl⟩ := (position b d h).surjective j
    cases i with
    | inl i => rw [flat_rest,flat_rest]; exact congrFun hU i
    | inr i => rw [flat_head,flat_head]; exact congrFun (congrFun hW i.1) i.2

end Row

def certCost (a : Arena τ u m k b d) (j : ℕ) := j * log (a.K.choose d)
abbrev Cert (u h : ℕ) := Fin (h+1) → Finset (Fin u)

structure Ticket (x : Ω → a.Row (h+1)) (E : Ω → Cert u h) (hk : h+1 ≤ k) : Prop where
  subset : ∀ i j, E i j ⊆ a.A (x i).T (x i).F
  size : ∀ i j, (E i j).card = d
  cover : ∀ i, (x i).S ⊆ Terminal.V a.A a.advance (x i).T (x i).F (x i).Z (E i) hk
  small : ∀ i, log (Terminal.V a.A a.advance (x i).T (x i).F (x i).Z (E i) hk).card ≤
    log a.H + (x i).low hk + ((h+1:ℕ):ℝ)*d/a.H

omit [Fintype Ω] in
theorem get_ticket (hv : ∀ i, (x i).Valid hk N) (hN : 0 < N)
    (hc : ∀ i, (a.A (x i).T (x i).F).card ≤ a.K) :
    ∃ E : Ω → Cert u h, Ticket x E hk := by
  choose E hE ha hb using fun i =>
    certificate a.A a.advance a.K a.H a.P (x i).T (x i).F (x i).Z (x i).R hk a.hb
      (hv i).labels (hv i).safe (card_pos.mp (by rw [(hv i).size]; exact hN))
      (by exact_mod_cast hc i) a.pos a.cap
  exact ⟨E,fun i j => (hE i j).1,fun i j => (hE i j).2,ha,hb⟩

variable {E : Ω → Cert u h}
theorem Ticket.cost (he : Ticket x E hk) (p : Law Ω)
    (hc : ∀ i, (a.A (x i).T (x i).F).card ≤ a.K)
    {β : Type} (C : Ω → β) (A : β → Finset (Fin u))
    (ha : ∀ i, A (C i) = a.A (x i).T (x i).F) :
    p.H E C ≤ a.certCost (h+1) := by
  apply (p.H_subadditive E C).trans
  have ht := sum_le_sum (s := univ) fun j _ => p.H_subset (fun i => E i j) C A
    (fun i => he.size i j) (fun i => by rw [ha]; exact he.subset i j)
    (fun i => by rw [ha]; exact hc i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ht


theorem Ticket.block (he : Ticket x E hk) (p : Law Ω) (i : Fin b)
    (hv : ∀ j, (x j).Valid hk N) (hu : ∀ j, (x j).low hk ≤ l) :
    p.H (fun j => (x j).W i) (fun j => (x j).ctx (E j)) ≤
      d*(log a.H+l+((h+1:ℕ):ℝ)*d/a.H) := by
  let C := fun j => (x j).ctx (E j)
  let B := fun c : τ × Fin (2^m) × (Fin k → Fin d → Fin u) ×
      (Fin (h*(b*d)) → Fin u) × Cert u h =>
    Terminal.V a.A a.advance c.1 c.2.1 c.2.2.1 c.2.2.2.2 hk
  have hp (j) : log (B (C j)).card ≤ log a.H+l+((h+1:ℕ):ℝ)*d/a.H :=
    (he.small j).trans (by linarith only [hu j])
  have hbound (a' : Fin d) : p.H (fun j => (x j).W i a') C ≤
      log a.H+l+((h+1:ℕ):ℝ)*d/a.H := by
    have hc := p.H_code (fun j => (x j).W i a') C B fun j =>
      he.cover j (mem_sdiff.mp ((hv j).labels.head_mem i a')).1
    exact hc.trans ((p.avg_mono hp).trans_eq (p.avg_const _))
  refine (p.H_subadditive _ C).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun a' _ => hbound a')

def spread (N h b d : ℕ) :=
  log (N-h*(b*d) : ℕ) - log (N-h*(b*d)-b*d : ℕ)

structure Pick (p : Law Ω) (x : Ω → a.Row (h+1)) (E : Ω → Cert u h)
    (hk : h+1 ≤ k) (N : ℕ) (r z ρ : ℝ) (i : Fin b) : Prop where
  rest : log (N.descFactorial (h*(b*d))) - r ≤
    p.H (fun j => (x j).U) (fun j => (x j).base)
  deficit : d * log (N-h*(b*d) : ℕ) -
    p.H (fun j => (x j).W i) (fun j => ((x j).ctx (E j),(x j).S)) ≤ d*ρ
  cost : p.avg (fun j => (x j).value hk i) ≤ z

theorem Ticket.split (he : Ticket x E hk) (hr : Rich p x N r)
    (hc : ∀ i, (a.A (x i).T (x i).F).card ≤ a.K) :
    log (N.descFactorial (h*(b*d)+b*d)) - (r+a.certCost (h+1)) ≤
      p.H (fun i => ((x i).U,(x i).W))
        (fun i => (((x i).T,(x i).F,(x i).Z,E i),(x i).S)) := by
  have h₁ := hr.labels
  rw [← Nat.succ_mul]
  have h₂ := he.cost p hc (fun i => (x i).base) (fun c => a.A c.1 c.2.1) (fun _ => rfl)
  have h₃ := p.H_change (fun i => flat (x i).R) (fun i => (x i).base)
    (fun i => (((x i).T,(x i).F,(x i).Z,E i),(x i).S)) E (by
      intro i j hij hE
      simp only [Row.base,Prod.mk.injEq] at *
      tauto)
  have h₄ := p.H_congr (X := fun i => flat (x i).R) (Z := fun i => (((x i).T,
      (x i).F,(x i).Z,E i),(x i).S)) (Z' := fun i => (((x i).T,(x i).F,(x i).Z,E i),(x i).S))
      (X' := fun i => ((x i).U,(x i).W)) (fun _ _ => Iff.rfl)
      (fun i j _ => Row.split_iff (x i) (x j))
  rw [← h₄]
  refine le_trans ?_ h₃
  rw [sub_add_eq_sub_sub]
  exact sub_le_sub h₁ h₂


theorem Row.scores (p : Law Ω) (hv : ∀ j, (x j).score hk ≤ z)
    (hc : ∀ j, (a.A (x j).T (x j).F).card ≤ a.K) :
    ∑ i : Fin b, p.avg (fun j => (x j).value hk i) ≤ b * z := by
  have his (j) : ∑ i, (x j).value hk i ≤ b*z := by
    have hs := hv j
    rw [score, avgCost_step _ _ _ _ _ _ _ _ _ _ (by exact_mod_cast hc j),
      div_le_iff₀ (by exact_mod_cast a.hb),mul_comm] at hs
    exact hs
  simp only [avg]
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact (p.avg_mono his).trans_eq (p.avg_const _)

set_option maxHeartbeats 600000 in
theorem Ticket.pick (he : Ticket x E hk) (hr : Rich p x N r)
    (hv : ∀ j, (x j).Valid hk N)
    (hc : ∀ i, (a.A (x i).T (x i).F).card ≤ a.K)
    (hz : ∀ j, (x j).score hk ≤ z)
    (hs : h*(b*d)+b*d < N) {L w : ℝ} (hL : 0 < L)
    (hw : r+a.certCost (h+1) + b*(d:ℝ)*spread N h b d ≤ b*(d:ℝ)*w)
    (hz' : L*w ≤ η) (hρ : (z+1)/L+w ≤ ρ) :
    ∃ i, Pick p x E hk N (r+a.certCost (h+1)) (z+η) ρ i := by
  let C := fun j => ((x j).T,(x j).F,(x j).Z,E j)
  let S := fun j => (x j).S
  let U := fun j => (x j).U
  let W := fun j => (x j).W
  have hS : ∀ j, (S j).card = N := fun j => (hv j).size
  have hu : ∀ j, Function.Injective (U j) := fun j => (hv j).labels.tail.inj
  have hu' : ∀ j a', U j a' ∈ S j := fun j => (hv j).labels.tail.mem
  have hi : ∀ j, Function.Injective (fun a' : Fin b × Fin d => W j a'.1 a'.2) :=
    fun j => (hv j).labels.head_inj
  have hm : ∀ j i a', W j i a' ∈ S j \ univ.image (U j) :=
    fun j => (hv j).labels.head_mem
  have ent := he.split hr hc
  have hrest := (p.reservoir_bounds U W S C hS hu hu' hi hm hs ent).1
  have hd : (0:ℝ) < d := by exact_mod_cast a.hd
  have hb : (0:ℝ) < b := by exact_mod_cast a.hb
  have hf (i : Fin b) : -1 ≤ p.avg (fun j => (x j).value hk i) := by
    rw [← p.avg_const (-1)]
    exact p.avg_mono fun j => ((Row.floor _ _).trans (Row.low_le _ _))
  obtain ⟨i,h₁,h₂⟩ := p.reservoir_select U W S C hS hu hu' hi hm hs ent
    (fun i => p.avg (fun j => (x j).value hk i)) a.hb (div_pos hL hd) hf
    (Row.scores p hz hc) hw
  refine ⟨i,?_,?_,?_⟩
  · refine hrest.trans (p.H_refine _ ?_)
    intro i j h
    simp only [C,S,Row.base,Prod.mk.injEq] at *
    tauto
  · have heq : p.H (fun j => (x j).W i) (fun j => ((x j).ctx (E j),(x j).S)) =
        p.H (fun j => W j i) (fun j => ((C j,U j),S j)) := by
      refine p.H_congr ?_ (fun _ _ _ => Iff.rfl)
      intro i j
      simp only [C,U,S,Row.ctx,Prod.mk.injEq]
      tauto
    rw [heq]
    refine h₂.trans ?_
    rw [show (z- -1)/(L/d)+b*d*w/b = (d:ℝ)*((z+1)/L+w) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hρ hd.le
  · refine h₁.trans ?_
    rw [show L/d*(b*d*w/b) = L*w by field_simp]
    exact add_le_add le_rfl hz'
end
end AMQ.Arena
