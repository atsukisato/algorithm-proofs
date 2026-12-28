module
public import PopStack.AnchorsPaths
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Int.LeastGreatest

/-! # A bounded deficit forces permanent alternation on the line. -/
@[expose] public section
namespace PopStack.ThresholdLine
open Filter
variable (w : ThresholdLine)

def Bounded (i : ℤ) : Prop := ∃ b : ℤ, ∀ t, w.deficit t i ≤ b

def Center (t : ℕ) (i : ℤ) : Prop := w.down t (i-1) ∧ w.down t i

/-- A bound at one cut transfers to all cuts by the spatial increments. -/
theorem bounded_at {i : ℤ} (h : w.Bounded i) (j : ℤ) : w.Bounded j := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b + 2 * |i-j|, fun t => ?_⟩
  specialize hb t
  rcases le_total i j with le | le
  · have a := w.span t i j le
    have d := w.span 0 i j le
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    unfold deficit at *
    omega
  · have a := w.span t j i le
    have d := w.span 0 j i le
    rw [abs_of_nonneg (sub_nonneg.mpr le)]
    unfold deficit at *
    omega

/-- Each parity subsequence of the integer deficit attains its maximum. -/
private theorem stabilized {i : ℤ} (h : w.Bounded i) (r : ℕ) (hr : 1 ≤ r) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, w.deficit (r+2*t) i = w.deficit (r+2*t₀) i := by
  obtain ⟨b, hb⟩ := h
  let P := fun z : ℤ => ∃ t : ℕ, z = w.deficit (r+2*t) i
  have upper : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb _
  obtain ⟨_, ⟨s, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd upper ⟨_, 0, rfl⟩
  refine ⟨s, fun t ht => le_antisymm (hm _ ⟨t,rfl⟩) ?_⟩
  have a := w.mono_parity (by omega : 1 ≤ r+2*s) i (t-s)
  rwa [show r+2*s+2*(t-s)=r+2*t by omega] at a

theorem saturated {i : ℤ} (h : w.Bounded i) :
    ∀ᶠ t : ℕ in atTop, w.gain t i + w.gain (t+1) i = 1 := by
  obtain ⟨s, hs⟩ := w.stabilized h 1 le_rfl
  obtain ⟨r, hr⟩ := w.stabilized h 2 (by decide)
  filter_upwards [eventually_ge_atTop (2+2*s+2*r)] with t ht
  have he : w.deficit t i = w.deficit (t+2) i := by
    by_cases odd : t % 2 = 1
    · have eq := (hs ((t-1)/2) (by omega)).trans (hs ((t+1)/2) (by omega)).symm
      rwa [show 1+2*((t-1)/2)=t by omega, show 1+2*((t+1)/2)=t+2 by omega] at eq
    · have eq := (hr ((t-2)/2) (by omega)).trans (hr (t/2) (by omega)).symm
      rwa [show 2+2*((t-2)/2)=t by omega, show 2+2*(t/2)=t+2 by omega] at eq
  unfold deficit at he
  unfold gain
  rw [show t+1+1=t+2 by omega]
  omega

theorem alternating {i : ℤ} (h : w.Bounded i) :
    ∀ᶠ t : ℕ in atTop, (w.down (t+1) i ↔ ¬w.down t i) ∧
      (w.down t i → w.gain t i = 1) := by
  filter_upwards [w.saturated h] with t ht
  by_cases hd : w.down t i
  · have hu := w.inactive hd
    have hz : w.gain (t+1) i = 0 := sub_eq_zero.mpr (w.stable _ _ hu)
    exact ⟨iff_of_false (not_lt.mpr hu.le) (not_not.mpr hd), fun _ => by omega⟩
  · have hz : w.gain t i = 0 := sub_eq_zero.mpr (w.stable _ _ (w.up_of_not_down hd))
    have hd' : w.down (t+1) i := by
      by_contra he
      have hz' : w.gain (t+1) i = 0 :=
        sub_eq_zero.mpr (w.stable _ _ (w.up_of_not_down he))
      omega
    exact ⟨iff_of_true hd' hd, fun d => (hd d).elim⟩

theorem center_before {i : ℤ} {t : ℕ} (h : w.Center (t+1) i) :
    ¬ w.down t (i-1) ∧ ¬ w.down t i ∧ w.x (t+1) i = w.x t i := by
  have hl : ¬w.down t (i-1) := fun d => (not_lt.mpr (w.inactive d).le) h.1
  have hr : ¬w.down t i := fun d => (not_lt.mpr (w.inactive d).le) h.2
  exact ⟨hl, hr, w.singleton hl hr⟩

theorem fixed_center {i : ℤ} {t : ℕ} (ht : 1 ≤ t) (h : w.Center t i) :
    w.x (t+1) i = w.x t i := by
  obtain ⟨l, r, run, hl, hr⟩ := w.cover t i
  have a : l ≠ i := by
    rintro rfl
    have d := h.1
    simp only [down, sub_add_cancel] at d
    exact (not_lt.mpr run.left.le) d
  have b : r ≠ i := by
    rintro rfl
    exact (not_lt.mpr run.right.le) h.2
  have hu := w.short ht run
  rw [w.flip _ _ _ _ run hl hr, show l+r-i=i by omega]

/-- Under boundedness, a site that is a center infinitely often
eventually carries the same label forever. -/
theorem permanent {i : ℤ} (h : w.Bounded i)
    (often : ∀ t, ∃ s ≥ t, w.Center s i) :
    ∃ s, ∀ t ≥ s, w.x t i = w.x s i := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (w.alternating h)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (w.alternating (w.bounded_at h (i-1)))
  obtain ⟨s, hs, hcen⟩ := often (a+b+1)
  have key (t : ℕ) (ht : s ≤ t) : (w.down t (i-1) ↔ w.down t i) ∧ w.x t i = w.x s i := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨iff_of_true hcen.1 hcen.2, rfl⟩
    | succ t ht ih =>
      obtain ⟨e, v⟩ := ih
      constructor
      · exact (hb t (by omega)).1.trans ((not_congr e).trans (ha t (by omega)).1.symm)
      · by_cases d : w.down t i
        · exact (w.fixed_center (by omega : 1 ≤ t) (i:=i) ⟨e.mpr d,d⟩).trans v
        · exact (w.singleton (fun h' => d (e.mp h')) d).trans v
  exact ⟨s, fun t ht => (key t ht).2⟩

/-- The exceptional pivots of a fixed low band disappear pointwise. -/
theorem no_late_low {i : ℤ} (h : ¬w.Bounded i) (g : ∃ K, w.GoodCut K i) :
    ∀ᶠ t : ℕ in atTop, ¬(w.Center t i ∧ w.x t i ≤ w.q) := by
  obtain ⟨K,hg⟩ := g
  by_contra hf
  apply h
  refine ⟨K+2, fun t => (w.recurrent hg ?_ t).2⟩
  intro s
  have ex : ∃ n ≥ s+1, w.Center n i ∧ w.x n i ≤ w.q := by
    by_contra he
    exact hf (eventually_atTop.mpr ⟨s+1, fun n hn hcen => he ⟨n,hn,hcen⟩⟩)
  obtain ⟨n, hn, hc, hv⟩ := ex
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨hl, _, he⟩ := w.center_before hc
    rw [he] at hv
    exact ⟨n, by omega, by simpa using w.up_of_not_down hl, hv⟩

end PopStack.ThresholdLine
end
