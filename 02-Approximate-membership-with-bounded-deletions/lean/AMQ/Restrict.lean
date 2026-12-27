module

public import AMQ.Coding

@[expose] public section

/-!
# Information and restriction for finite laws

Restriction to an event can reveal one bit. When every conditional
alphabet has a known size, the entropy deficit on the event is bounded
by the original deficit plus that bit, divided by the event mass.
-/

namespace AMQ.Law

noncomputable section

open scoped Classical
open Finset Real

variable {Ω A B C D : Type} [Fintype Ω] (p : Law Ω)

/-- Conditional entropy decreases when the conditioning is refined. -/
theorem H_cond_le (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.H X (fun x => (Z x,Y x)) ≤ p.H X Z := by
  let W (x : Ω) := (Z x,Y x)
  let q (w : C × B) (a : A) := p.mass (fun x => (Z x,X x)) (w.1,a) / p.mass Z w.1
  have hq : ∀ w a, 0 ≤ q w a := fun _ _ =>
    div_nonneg (p.mass_nonneg _ _) (p.mass_nonneg _ _)
  have hp : ∀ x, 0 < q (W x) (X x) := fun x =>
    div_pos (p.mass_pos (fun i => (Z i,X i)) x) (p.mass_pos Z x)
  let _ : DecidableEq (C × B) := Classical.typeDecidableEq _
  have ht (w) (hw : w ∈ univ.image W) : ∑ a ∈ univ.image X, q w a ≤ 1 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    simp only [q, W, div_eq_mul_inv, ← sum_mul, p.sum_mass_pair,
      mul_inv_cancel₀ (p.mass_pos Z x).ne', le_refl]
  refine (p.H_cross X W q hq hp ht).trans_eq (p.avg_congr fun x => ?_)
  change -log (p.mass (fun i => (Z i,X i)) (Z x,X x) / p.mass Z (Z x)) = _
  rw [log_div (p.mass_pos (fun i => (Z i,X i)) x).ne' (p.mass_pos Z x).ne', neg_sub]

theorem H_refine (X : Ω → A) {Y : Ω → B} {Z : Ω → C}
    (h : ∀ x y, Y x = Y y → Z x = Z y) :
    p.H X Y ≤ p.H X Z := by
  refine le_trans (le_of_eq ?_) (p.H_cond_le X Y Z)
  refine p.H_congr ?_ (fun _ _ _ => Iff.rfl)
  intro x y
  rw [Prod.mk.injEq]
  exact ⟨fun he => ⟨h x y he,he⟩, And.right⟩

/-- Conditional mutual information, in nats. -/
def I (X : Ω → A) (Y : Ω → B) (Z : Ω → C) : ℝ :=
  p.H X Z - p.H X (fun x => (Z x,Y x))

theorem I_le_H (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.I X Y Z ≤ p.H X Z := sub_le_self _ (p.H_nonneg _ _)

theorem I_symm (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.I X Y Z = p.I Y X Z := by
  unfold I
  linarith only [p.chain X Y Z, p.chain Y X Z, p.H_swap X Y Z]

def prob (E : Ω → Prop) : ℝ := ∑ x ∈ univ.filter E, p.w x

theorem prob_eq (E : Ω → Prop) : p.prob E = ∑ x, if E x then p.w x else 0 := by
  rw [prob, sum_filter]

theorem prob_pos (E : Ω → Prop) (h : ∃ x, E x) : 0 < p.prob E := by
  obtain ⟨x,hx⟩ := h
  exact (p.pos x).trans_le (single_le_sum (fun y _ => (p.pos y).le)
    (mem_filter.mpr ⟨mem_univ x,hx⟩))

/-- Restriction and renormalization on the positive-probability event E. -/
def restrict (E : Ω → Prop) (hz : 0 < p.prob E) : Law {i // E i} where
  w x := p.w x / p.prob E
  pos x := div_pos (p.pos x) hz
  total := by
    have h : ∀ i, i ∈ univ.filter E ↔ E i := by simp
    simp only [div_eq_mul_inv, ← sum_mul, ← sum_subtype _ h p.w]
    exact mul_inv_cancel₀ hz.ne'

theorem restrict_avg (E : Ω → Prop) (hz : 0 < p.prob E) (f : Ω → ℝ) :
    p.prob E * (p.restrict E hz).avg (fun x => f x) = p.avg (fun x => if E x then f x else 0) := by
  unfold avg
  simp only [restrict, mul_ite, mul_zero, ← sum_filter]
  rw [sum_subtype _ (show ∀ x, x ∈ univ.filter E ↔ E x by simp), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hz.ne']

theorem mass_restrict (E : Ω → Prop) (hz : 0 < p.prob E) (X : Ω → A) (a : A) :
    p.prob E * (p.restrict E hz).mass (fun i => X i) a =
      ∑ i, if E i ∧ X i = a then p.w i else 0 := by
  have h := p.restrict_avg E hz (fun i => if X i = a then 1 else 0)
  simp only [avg, mul_ite, mul_one, mul_zero] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  by_cases hi : E i <;> simp [hi]

private def info (X : Ω → A) (Z : Ω → C) (i : Ω) :=
  log (p.mass Z (Z i)) - log (p.mass (fun j => (Z j,X j)) (Z i,X i))

/-- Decomposition of the part of the expected deficit coming from a
fibre of a flag. The factor from conditioning cancels in the log ratio. -/
private theorem deficit_part (E : Ω → Prop) (hz : 0 < p.prob E)
    (X : Ω → A) (Z : Ω → C) (K : Ω → ℝ) (flag : Ω → B)
    (hflag : ∀ i j, E i → (flag j = flag i ↔ E j)) :
    p.avg (fun i => if E i then K i - p.info X (fun j => (Z j,flag j)) i else 0) =
      p.prob E * ((p.restrict E hz).avg (fun i => K i) -
        (p.restrict E hz).H (fun i => X i) (fun i => Z i)) := by
  rw [← p.restrict_avg E hz (fun i => K i - p.info X (fun j => (Z j,flag j)) i),
    avg_sub]
  refine congrArg (fun a => p.prob E * ((p.restrict E hz).avg (fun i => K i) - a))
    ((p.restrict E hz).avg_congr fun i => ?_)
  let q := p.restrict E hz
  have hZ : p.mass (fun j => (Z j,flag j)) (Z i,flag i) =
      p.prob E * q.mass (fun j => Z j) (Z i) := by
    rw [p.mass_restrict E hz Z]
    exact sum_congr rfl fun j _ => by simp [hflag i j i.property, and_comm]
  have hJ : p.mass (fun j => ((Z j,flag j),X j)) ((Z i,flag i),X i) =
      p.prob E * q.mass (fun j => (Z j,X j)) (Z i,X i) := by
    rw [p.mass_restrict E hz (fun j => (Z j,X j))]
    exact sum_congr rfl fun j _ => by simp [hflag i j i.property, and_assoc, and_left_comm]
  unfold info
  rw [hZ, hJ, log_mul hz.ne' (q.mass_pos (fun j => Z j) i).ne',
    log_mul hz.ne' (q.mass_pos (fun j => (Z j,X j)) i).ne', add_sub_add_left_eq_sub]

private theorem support_sub (E : Ω → Prop) (hz : 0 < p.prob E)
    (X : Ω → A) (Z : Ω → C) (K : Ω → ℝ) (S : C → Finset A)
    (h : ∀ i, X i ∈ S (Z i)) (hK : ∀ i, ((S (Z i)).card : ℝ) ≤ exp (K i)) :
    0 ≤ p.prob E * ((p.restrict E hz).avg (fun i => K i) -
      (p.restrict E hz).H (fun i => X i) (fun i => Z i)) := by
  refine mul_nonneg hz.le (sub_nonneg.mpr ?_)
  refine ((p.restrict E hz).H_code (fun i => X i) (fun i => Z i) S
    (fun i => h i)).trans ((p.restrict E hz).avg_mono fun i => ?_)
  have hpos : (0:ℝ) < (S (Z i)).card := by
    exact_mod_cast card_pos.mpr ⟨X i,h i⟩
  exact (log_le_log hpos (hK i)).trans_eq (log_exp _)

/-- On an event of mass z, a conditional entropy deficit of δ becomes at
most (δ + log 2)/z. Revealing the flag costs at most one bit, and the
complement contributes a nonnegative deficit by the support bound. -/
theorem H_restrict (E : Ω → Prop) (hz : 0 < p.prob E)
    (X : Ω → A) (Z : Ω → C) (K : Ω → ℝ) (S : C → Finset A)
    (h : ∀ i, X i ∈ S (Z i)) (hK : ∀ i, ((S (Z i)).card : ℝ) ≤ exp (K i))
    {δ : ℝ} (hd : p.avg K - δ ≤ p.H X Z) :
    (p.restrict E hz).avg (fun i => K i) - (δ + log 2)/p.prob E ≤
      (p.restrict E hz).H (fun i => X i) (fun i => Z i) := by
  let flag (i : Ω) := decide (E i)
  let V (i : Ω) := (Z i,flag i)
  let D (i : Ω) := K i - p.info X V i
  have hbit : p.H flag Z ≤ log 2 := by
    have h' := p.H_le_const flag Z (fun _ => univ) (K := 2)
      (fun _ => mem_univ _) (fun _ => by simp)
    simpa only [Nat.cast_ofNat] using h'
  have htot : p.avg D ≤ δ + log 2 := by
    unfold D
    rw [avg_sub]
    change p.avg K - p.H X (fun i => (Z i,flag i)) ≤ δ + log 2
    linarith only [hbit, hd, p.chain flag X Z, p.chain X flag Z, p.H_swap flag X Z,
      p.H_nonneg flag (fun i => (Z i,X i))]
  let bad := fun i => ¬ E i
  have hnot : 0 ≤ p.avg (fun i => @ite ℝ (bad i) (Classical.propDecidable _) (D i) 0) := by
    by_cases hs : ∃ i, ¬ E i
    · have hz' := p.prob_pos bad hs
      have he := p.deficit_part bad hz' X Z K flag (fun i j hi => by
        change ¬ E i at hi
        simp [flag, bad, hi])
      exact (p.support_sub bad hz' X Z K S h hK).trans_eq he.symm
    · push Not at hs
      simp [bad, hs]
  have hpart : p.avg (fun i => if E i then D i else 0) +
      p.avg (fun i => @ite ℝ (bad i) (Classical.propDecidable _) (D i) 0) = p.avg D := by
    rw [← avg_add]
    exact p.avg_congr (fun i => by by_cases hi : E i <;> simp [bad,hi])
  have he := p.deficit_part E hz X Z K flag (fun i j hi => by simp [flag, hi])
  rw [sub_le_comm, le_div_iff₀ hz, mul_comm, ← he]
  change p.avg (fun i => if E i then D i else 0) ≤ _
  linarith only [htot, hnot, hpart]

end
end AMQ.Law
