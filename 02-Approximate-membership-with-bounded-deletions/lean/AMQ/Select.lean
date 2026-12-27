module

public import AMQ.Restrict
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Selecting events of controlled mass

A lower bound on a score turns a mean gap into positive probability of
a pointwise gap. Partitioning a bounded interval then localizes another
observable at an explicit additional cost in probability.
-/

namespace AMQ.Law

open scoped Classical
open Finset

variable {Ω : Type} [Fintype Ω] (p : Law Ω) {B z δ ρ L H : ℝ}

theorem prob_nonneg (E : Ω → Prop) : 0 ≤ p.prob E :=
  sum_nonneg fun x _ => (p.pos x).le

theorem avg_indicator (E : Ω → Prop) :
    p.avg (fun x => if E x then 1 else 0) = p.prob E := by
  simp only [avg, prob_eq, mul_ite, mul_one, mul_zero]

private theorem prob_gap (f : Ω → ℝ) (hf : ∀ x, -B ≤ f x) (havg : p.avg f ≤ z - δ) :
    δ ≤ (z+B)*p.prob (fun x => f x ≤ z) := by
  let E := fun x => f x ≤ z
  have hcell (x : Ω) : z - (z+B)*(if E x then 1 else 0) ≤ f x := by
    split
    · linarith only [hf x]
    · next hx => simpa using (le_of_not_ge hx : z ≤ f x)
  have h := (p.avg_mono hcell).trans havg
  rw [avg_sub, avg_const, avg_mul, avg_indicator] at h
  unfold E at h
  linarith only [h]

/-- The portion of a law whose score does not exceed a threshold. -/
theorem prob_low (f : Ω → ℝ) (hf : ∀ x, -1 ≤ f x) (hz : -1 < z)
    (havg : p.avg f ≤ z - δ) : δ/(z+1) ≤ p.prob (fun x => f x ≤ z) := by
  rw [div_le_iff₀ (by linarith : 0 < z+1), mul_comm]
  exact p.prob_gap f hf havg

/-- A negative mean with slack yields a pointwise violation on an event
whose mass is at least δ/B. -/
theorem prob_violation (f : Ω → ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (hf : ∀ x, -B ≤ f x) (havg : p.avg f ≤ -2*δ) :
    δ/B ≤ p.prob (fun x => f x ≤ -δ) := by
  rw [div_le_iff₀ hB, mul_comm]
  have h := p.prob_gap (z := -δ) (δ := δ) f hf (by linarith)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (p.prob_nonneg _))

/-- A subevent of large mass on which X lies in a short interval.
The last interval can consist just of the upper endpoint. -/
theorem select_interval (E : Ω → Prop) (X : Ω → ℝ) (hρ : 0 < ρ)
    (hE : ρ ≤ p.prob E) (hX : ∀ x, E x → L ≤ X x ∧ X x ≤ H) (hδ : 0 < δ) :
    ∃ (E' : Ω → Prop) (lo : ℝ), (∀ x, E' x → E x) ∧
      ρ / ((⌊(H-L)/δ⌋₊:ℝ)+1) ≤ p.prob E' ∧ L ≤ lo ∧ lo ≤ H ∧
      ∀ x, E' x → lo ≤ X x ∧ X x ≤ lo + δ := by
  let n := ⌊(H-L)/δ⌋₊
  let bucket (x : Ω) := ⌊(X x-L)/δ⌋₊
  let piece (i : ℕ) (x : Ω) := E x ∧ bucket x = i
  have hsum : ∑ i ∈ range (n+1), p.prob (piece i) = p.prob E := by
    simp_rw [prob_eq]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : E x
    · have hi : bucket x ≤ n := Nat.floor_mono
        (div_le_div_of_nonneg_right (sub_le_sub_right (hX x hx).2 L) hδ.le)
      simp [piece,hx,hi]
    · simp [piece,hx]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hex : ∃ i ∈ range (n+1), ρ/((n:ℝ)+1) ≤ p.prob (piece i) := by
    by_contra! h
    have he := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero n)) h
    rw [hsum, sum_const, card_range, nsmul_eq_mul, Nat.cast_succ,
      mul_div_cancel₀ _ hn.ne'] at he
    exact he.not_ge hE
  obtain ⟨i,_,hm⟩ := hex
  have inside (x : Ω) (hx : piece i x) : L+i*δ ≤ X x ∧ X x ≤ L+i*δ+δ := by
    have lower : (bucket x:ℝ) ≤ (X x-L)/δ :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr (hX x hx.1).1) hδ.le)
    have upper : (X x-L)/δ < (bucket x:ℝ)+1 := Nat.lt_floor_add_one _
    rw [hx.2, le_div_iff₀ hδ] at lower
    rw [hx.2, div_lt_iff₀ hδ] at upper
    constructor <;> linarith only [lower,upper]
  refine ⟨piece i,L+i*δ,fun _ h => h.1,hm,le_add_of_nonneg_right (by positivity),?_,inside⟩
  have hpos : 0 < p.prob (piece i) := (div_pos hρ hn).trans_le hm
  have hex' : ∃ x, piece i x := by
    by_contra! h
    simp [prob_eq,h] at hpos
  obtain ⟨x,hx⟩ := hex'
  exact (inside x hx).1.trans (hX x hx.1).2

end AMQ.Law
