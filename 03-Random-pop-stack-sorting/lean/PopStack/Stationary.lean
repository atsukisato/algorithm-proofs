module

public import PopStack.Phases
public import PopStack.AnchorsTracks
public import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Stationary sites and the signed imbalance

The conclusions compare real thresholds on the same trajectory. They are
pointwise statements. The eventual time can depend on the trajectory, the
thresholds and the finite set of sites, with no assumption of uniform
convergence over thresholds or over all sites.
-/

@[expose] public section
namespace PopStack.ThresholdLine

open Finset Filter
open scoped Classical

variable (w : ThresholdLine)

/-- A fixed label eventually occupies site i at every time. -/
def Settles (i : ℤ) (y : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, w.x t i = y

def Stationary (i : ℤ) : Prop := ∃ y : ℝ, w.Settles i y

theorem settles_unique {i : ℤ} {x y : ℝ} (hx : w.Settles i x) (hy : w.Settles i y) :
    x = y := by
  obtain ⟨_, hu, hv⟩ := (Eventually.and hx hy).exists
  exact hu.symm.trans hv

theorem stationary_common (v : ThresholdLine) (hx : v.x = w.x) (i : ℤ) :
    v.Stationary i ↔ w.Stationary i := by
  unfold Stationary Settles
  rw [hx]

private theorem deficit_le_time (t : ℕ) (i : ℤ) : w.deficit t i ≤ t := by
  induction t with
  | zero => simp [deficit]
  | succ t ih =>
    have h := w.gain_nonneg t i
    unfold gain at h
    unfold deficit at ih ⊢
    omega

theorem bounded_iff_saturated (i : ℤ) :
    w.Bounded i ↔ ∀ᶠ t : ℕ in atTop, w.gain t i + w.gain (t+1) i = 1 := by
  refine ⟨w.saturated, ?_⟩
  intro h
  obtain ⟨s, hs⟩ := eventually_atTop.mp h
  refine ⟨s+1, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases e : t ≤ s+1
    · have h₀ := w.deficit_le_time t i
      omega
    have h₁ := ih (t-2) (by omega)
    have h₂ := hs (t-2) (by omega)
    unfold gain at h₂
    rw [show t-2+1+1 = t by omega] at h₂
    unfold deficit at h₁ ⊢
    omega

private theorem transfer_gain (v u : ThresholdLine) (hv : v.x = w.x) (hu : u.x = w.x)
    (hq : w.q ≤ v.q) (hq' : v.q ≤ u.q) {i : ℤ} {t : ℕ} (ht : 1 ≤ t)
    (h : w.gain t i = 1) (h' : u.gain t i = 1) : v.gain t i = 1 := by
  obtain ⟨l, r, run, hl, hr⟩ := w.cover t i
  rcases hr.eq_or_lt with he | he
  · subst i
    simp [gain, w.stable _ _ run.right] at h
  have rv : LineRun (v.x t) l r := hv.symm ▸ run
  have ru : LineRun (u.x t) l r := hu.symm ▸ run
  rw [w.gain_of_run ht run hl he] at h
  rw [u.gain_of_run ht ru hl he, hu] at h'
  rw [v.gain_of_run ht rv hl he, hv]
  have low : w.x t r ≤ w.q := by
    by_contra hn
    rw [ite_eq_right hn] at h
    split at h <;> omega
  have high : ¬w.x t l ≤ u.q := by
    intro h₀
    rw [ite_eq_left h₀] at h'
    split at h' <;> omega
  rw [ite_eq_left (low.trans hq), ite_eq_right (fun h₀ => high (h₀.trans hq'))]
  rfl

/-- The thresholds with bounded deficit form an interval, path by path. -/
theorem bounded_between (v u : ThresholdLine) (hv : v.x = w.x) (hu : u.x = w.x)
    (hq : w.q ≤ v.q) (hq' : v.q ≤ u.q) {i : ℤ}
    (h : w.Bounded i) (h' : u.Bounded i) : v.Bounded i := by
  have sat : ∀ᶠ t : ℕ in atTop, v.gain t i = w.gain t i := by
    filter_upwards [w.alternating h, u.alternating h', eventually_ge_atTop 1] with t a b ht
    by_cases hd : w.down t i
    · have hd' : u.down t i := by simpa only [down, hu] using hd
      exact (w.transfer_gain v u hv hu hq hq' ht (a.2 hd) (b.2 hd')).trans (a.2 hd).symm
    · have h₁ := w.up_of_not_down hd
      have h₂ : v.x t i < v.x t (i+1) := by simpa only [hv] using h₁
      simp [gain, w.stable _ _ h₁, v.stable _ _ h₂]
  obtain ⟨s, hs⟩ := eventually_atTop.mp sat
  apply (v.bounded_iff_saturated i).mpr
  filter_upwards [w.saturated h, eventually_ge_atTop s] with t hp ht
  rwa [hs t ht, hs (t+1) (by omega)]

/-- The actual labels stationary at a single site are determined by the
two adjacent descent bits. The proof uses only maximal-run reversals. -/
theorem stationary_step {t : ℕ} {i : ℤ} (ht : 1 ≤ t) :
    w.x (t+1) i = w.x t i ↔ (w.down t (i-1) ↔ w.down t i) := by
  constructor
  · intro he
    obtain ⟨l, r, run, hl, hr⟩ := w.cover t i
    rw [w.flip t l r i run hl hr] at he
    constructor
    · intro dl
      by_contra no
      have h₁ : i = r := by
        by_contra h₁
        exact no (run.dec i hl (by omega))
      subst r
      have h₂ : l < i := by
        by_contra eq
        have h₃ := run.left
        rw [show l = i by omega] at h₃
        exact not_lt_of_ge h₃.le (by simpa [down] using dl)
      have h₃ := w.run_antitone run (l := l) (r := i-1) le_rfl (by omega) (by omega)
      have h₄ : w.x t i < w.x t (i-1) := by simpa [down] using dl
      rw [add_sub_cancel_right] at he
      exact (ne_of_lt (h₄.trans_le h₃)) he.symm
    · intro dr
      by_contra no
      have h₁ : l = i := by
        by_contra h₁
        exact no (run.dec (i-1) (by omega) (by omega))
      subst l
      have h₂ : i < r := by
        by_contra eq
        have h₃ := run.right
        rw [show r = i by omega] at h₃
        exact not_lt_of_ge h₃.le dr
      have h₃ := w.run_antitone run (l := i+1) (r := r) (by omega) (by omega) le_rfl
      rw [show i+r-i=r by omega] at he
      exact (ne_of_lt (h₃.trans_lt dr)) he
  · intro h
    by_cases d : w.down t i
    · exact w.fixed_center ht ⟨h.mpr d,d⟩
    · exact w.singleton (fun dl => d (h.mp dl)) d

theorem recurrent_of_settles {i : ℤ} {y : ℝ} (hy : w.Settles i y) (h : y ≤ w.q) :
    ∀ t, ∃ s ≥ t, w.stopped s i := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp hy
  intro t
  by_cases d : w.down (a+t) (i-1)
  · exact ⟨a+t+1, by omega, by simpa using w.inactive d,
      (ha _ (by omega)).le.trans h⟩
  · exact ⟨a+t, by omega, by simpa using w.up_of_not_down d,
      (ha _ (by omega)).le.trans h⟩

theorem anchor_of_settles {i : ℤ} {y : ℝ} {K : ℕ} (hy : w.Settles i y) (h : y ≤ w.q)
    (hg : w.GoodCut K i) : w.Anchor K i := ⟨hg, w.recurrent_of_settles hy h⟩

/-- A stationary label cannot be at or below any threshold with
divergent deficit and a good cut. -/
theorem excludes_low {i : ℤ} {y : ℝ} (hy : w.Settles i y)
    (hn : ¬w.Bounded 0) (hg : ∃ K, w.GoodCut K i) : w.q < y := by
  obtain ⟨K, good⟩ := hg
  by_contra h
  have hb : w.Bounded i :=
    ⟨K+2, fun t => (w.recurrent good (w.recurrent_of_settles hy (le_of_not_gt h)) t).2⟩
  exact hn (w.bounded_at hb 0)

theorem excludes_adjacent (h : w.Bounded 0) (i : ℤ) (hi : w.Stationary i) :
    ¬w.Stationary (i+1) := by
  obtain ⟨y, hy⟩ := hi
  rintro ⟨z,hz⟩
  obtain ⟨a, ha⟩ := eventually_atTop.mp hy
  obtain ⟨b, hb⟩ := eventually_atTop.mp hz
  obtain ⟨t, ⟨alt, _⟩, ht⟩ :=
    ((w.alternating (w.bounded_at h i)).and (eventually_ge_atTop (a+b))).exists
  unfold down at alt
  rw [ha (t+1) (by omega), ha t (by omega), hb t (by omega), hb (t+1) (by omega)] at alt
  exact iff_not_self alt

theorem stationary_iff_center (h : w.Bounded 0) (i : ℤ) :
    w.Stationary i ↔ ∀ t, ∃ s ≥ t, w.Center s i := by
  constructor
  · rintro ⟨y, hy⟩ t
    obtain ⟨a, ha⟩ := eventually_atTop.mp hy
    obtain ⟨b, hb⟩ := eventually_atTop.mp (w.alternating (w.bounded_at h i))
    have eq (s : ℕ) (hs : a+1 ≤ s) : w.down s (i-1) ↔ w.down s i :=
      (w.stationary_step (by omega : 1 ≤ s)).mp
        ((ha (s+1) (by omega)).trans (ha s (by omega)).symm)
    let s := a+b+t+1
    have hs : a+1 ≤ s ∧ b ≤ s ∧ t ≤ s := by unfold s; omega
    by_cases d : w.down s i
    · exact ⟨s, hs.2.2, (eq s hs.1).mpr d,d⟩
    · have e := (hb s hs.2.1).1.mpr d
      exact ⟨s+1, by omega, (eq _ (by omega)).mpr e,e⟩
  · intro often
    obtain ⟨a, ha⟩ := w.permanent (w.bounded_at h i) often
    exact ⟨w.x a i, eventually_atTop.mpr ⟨a, ha⟩⟩

/-- Eventually equality of incident bits is equivalent to permanence. -/
theorem stationary_bits (h : w.Bounded 0) (i : ℤ) :
    ∀ᶠ t : ℕ in atTop, (w.down t (i-1) ↔ w.down t i) ↔ w.Stationary i := by
  by_cases e : w.Stationary i
  · obtain ⟨y, hy⟩ := e
    obtain ⟨a, ha⟩ := eventually_atTop.mp hy
    filter_upwards [eventually_ge_atTop (a+1)] with t ht
    exact iff_of_true ((w.stationary_step (by omega : 1 ≤ t)).mp
      ((ha (t+1) (by omega)).trans (ha t (by omega)).symm)) ⟨y, hy⟩
  · have no := mt (w.stationary_iff_center h i).mpr e
    obtain ⟨a, ha⟩ := not_forall.mp no
    filter_upwards [w.alternating (w.bounded_at h i),
       w.alternating (w.bounded_at h (i-1)), eventually_ge_atTop a] with t hr hl ht
    refine iff_of_false ?_ e
    intro he
    by_cases d : w.down t i
    · exact ha ⟨t, ht, he.mpr d, d⟩
    · exact ha ⟨t+1, by omega, hl.1.mpr (fun hd => d (he.mp hd)), hr.1.mpr d⟩

/-- The right movers are the large endpoints of their reversal blocks.
The left movers are the small endpoints. -/
theorem movers (h : w.Bounded 0) (i : ℤ) :
    ∀ᶠ t : ℕ in atTop,
      (¬w.down t (i-1) → w.down t i → w.q < w.x t i) ∧
      (w.down t (i-1) → ¬w.down t i → w.x t i ≤ w.q) := by
  filter_upwards [w.alternating (w.bounded_at h i),
    w.alternating (w.bounded_at h (i-1)), eventually_ge_atTop 1] with t dr dl ht
  obtain ⟨l,r,run,hl,hr⟩ := w.cover t i
  constructor
  · intro h₁ h₂
    have eql : l = i := by
      by_contra he
      exact h₁ (run.dec (i-1) (by omega) (by omega))
    have lt : i < r := by
      by_contra he
      rw [show i = r by omega] at h₂
      exact (not_lt_of_ge run.right.le) h₂
    have hg := dr.2 h₂
    rw [w.gain_of_run ht run hl lt, eql] at hg
    by_contra he
    rw [ite_eq_left (le_of_not_gt he)] at hg
    split at hg <;> omega
  · intro h₁ h₂
    have eqr : r = i := by
      by_contra he
      exact h₂ (run.dec i hl (by omega))
    have lt : l < i := by
      by_contra he
      rw [show i = l by omega] at h₁
      exact (not_lt_of_ge run.left.le) (by simpa [down] using h₁)
    have hg := dl.2 h₁
    rw [w.gain_of_run ht run (by omega : l ≤ i-1) (by omega), eqr] at hg
    by_contra he
    rw [ite_eq_right he] at hg
    split at hg <;> omega

variable (v : ThresholdLine)

/-- Every value in an interior band at late times in a fixed finite
region is exactly the label eventually settling there. -/
theorem band_site (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0) (i : ℤ) :
    ∀ᶠ t : ℕ in atTop,
      (w.q < w.x t i ∧ w.x t i ≤ v.q) ↔
        ∃ y, w.Settles i y ∧ w.q < y ∧ y ≤ v.q := by
  by_cases stat : w.Stationary i
  · obtain ⟨y,hy⟩ := stat
    filter_upwards [show ∀ᶠ t : ℕ in atTop, w.x t i = y from hy] with t ht
    rw [ht]
    constructor
    · exact fun h => ⟨y,hy,h⟩
    · rintro ⟨z,hz,hz'⟩
      rwa [w.settles_unique hy hz]
  · filter_upwards [w.stationary_bits hw i, w.movers hw i, v.movers hv i] with t hb mw mv
    have hn := mt hb.mp stat
    unfold down at *
    rw [hx] at mv
    refine iff_of_false ?_ (fun ⟨y, hy, _⟩ => stat ⟨y,hy⟩)
    intro h
    by_cases d : w.x t (i+1) < w.x t i
    · have nd := fun dl => hn (iff_of_true dl d)
      exact (not_lt_of_ge h.2) (mv.1 nd d)
    · have dl := of_not_not fun n => hn (iff_of_false n d)
      exact (not_lt_of_ge (mw.2 dl d)) h.1

noncomputable def bit (t : ℕ) (i : ℤ) : ℤ := if w.down t i then 1 else 0

noncomputable def low (t : ℕ) (i : ℤ) : ℤ := if w.x t i ≤ w.q then 1 else 0

def LowStationary (i : ℤ) : Prop := ∃ y, w.Settles i y ∧ y ≤ w.q
def HighStationary (i : ℤ) : Prop := ∃ y, w.Settles i y ∧ w.q < y

private theorem classify (i : ℤ) :
    ∀ᶠ t : ℕ in atTop,
      (w.LowStationary i ↔ w.Stationary i ∧ w.x t i ≤ w.q) ∧
      (w.HighStationary i ↔ w.Stationary i ∧ w.q < w.x t i) := by
  by_cases stat : w.Stationary i
  · obtain ⟨y,hy⟩ := stat
    filter_upwards [show ∀ᶠ t : ℕ in atTop, w.x t i = y from hy] with t ht
    have hs : w.Stationary i := ⟨y,hy⟩
    rw [ht, and_iff_right hs, and_iff_right hs]
    refine ⟨⟨?_,fun e => ⟨y,hy,e⟩⟩,⟨?_,fun e => ⟨y,hy,e⟩⟩⟩
    · rintro ⟨z,hz,he⟩
      rwa [w.settles_unique hy hz]
    · rintro ⟨z,hz,he⟩
      rwa [w.settles_unique hy hz]
  · exact Eventually.of_forall (fun _ =>
      ⟨iff_of_false (fun ⟨y,hy,_⟩ => stat ⟨y,hy⟩) (fun h => stat h.1),
       iff_of_false (fun ⟨y,hy,_⟩ => stat ⟨y,hy⟩) (fun h => stat h.1)⟩)

/-- The signed contribution at a moving site is exactly the difference
of the incident bits. This also records the two stationary contributions. -/
theorem signed_site (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0)
    (hq : w.q ≤ v.q) (i : ℤ) :
    ∀ᶠ t : ℕ in atTop, w.low t i + v.low t i - 1 =
      (w.bit t (i-1) - w.bit t i) +
      (if w.LowStationary i then (1 : ℤ) else 0) -
      (if v.HighStationary i then (1 : ℤ) else 0) := by
  filter_upwards [w.stationary_bits hw i, w.movers hw i, v.movers hv i,
    w.classify i, v.classify i] with t hb mw mv cw cv
  simp only [low, cw.1, cv.2, w.stationary_common v hx, hx]
  by_cases stat : w.Stationary i
  · have eq : w.bit t (i-1) = w.bit t i := by simp only [bit, hb.mpr stat]
    rw [eq, sub_self]
    simp only [stat, true_and, zero_add]
    by_cases h : w.x t i ≤ v.q
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h)]
      omega
    · rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h)]
      omega
  simp only [stat, false_and, ite_false, add_zero, sub_zero, bit]
  have hn := mt hb.mp stat
  unfold down at *
  rw [hx] at mv
  by_cases d : w.x t (i+1) < w.x t i
  · have nd := fun dl => hn (iff_of_true dl d)
    have h₁ := mv.1 nd d
    rw [ite_eq_right (not_le_of_gt (hq.trans_lt h₁)), ite_eq_right (not_le_of_gt h₁),
      ite_eq_right nd, ite_eq_left d]
    rfl
  · have dl := of_not_not fun n => hn (iff_of_false n d)
    have h₁ := mw.2 dl d
    rw [ite_eq_left h₁, ite_eq_left (h₁.trans hq), ite_eq_left dl, ite_eq_right d]
    rfl

private theorem telescope (f : ℤ → ℤ) (l r : ℤ) (hlr : l ≤ r) :
    ∑ i ∈ Ioc l r, (f (i-1) - f i) = f l - f r := by
  by_cases e : l = r
  · simp [e]
  have split : Ioc l r = insert r (Ioc l (r-1)) := by
    ext i
    simp only [mem_insert, mem_Ioc]
    omega
  rw [split, sum_insert (by simp), telescope f l (r-1) (by omega)]
  omega
termination_by (r-l).toNat
decreasing_by omega

private theorem low_sum (l r : ℤ) (t : ℕ) :
    ∑ i ∈ Ioc l r, w.low t i = (w.lowCount t l r : ℤ) := by
  simp only [low, lowCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

noncomputable def stationaryBand (l r : ℤ) : Finset ℤ :=
  (Ioc l r).filter fun i => ∃ y, w.Settles i y ∧ w.q < y ∧ y ≤ v.q

/-- Counts in a fixed band converge exactly, simultaneously for every
site in the prescribed finite interval. -/
theorem band_count (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0)
    (hq : w.q ≤ v.q) (l r : ℤ) :
    ∀ᶠ t : ℕ in atTop,
      (w.stationaryBand v l r).card + w.lowCount t l r = v.lowCount t l r := by
  have key : ∀ᶠ t : ℕ in atTop, ∀ i ∈ Ioc l r, (w.q < w.x t i ∧ w.x t i ≤ v.q) ↔
      ∃ y, w.Settles i y ∧ w.q < y ∧ y ≤ v.q :=
    (eventually_all_finset _).mpr (fun i _ => w.band_site v hx hw hv i)
  filter_upwards [key] with t ht
  unfold stationaryBand lowCount
  rw [hx, card_filter, card_filter, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [← ht i hi]
  by_cases e : w.x t i ≤ w.q
  · simp [e, e.trans hq, not_lt_of_ge e]
  · simp [e, lt_of_not_ge e]

noncomputable def stationaryLow (l r : ℤ) : ℕ :=
  ((Ioc l r).filter w.LowStationary).card

noncomputable def stationaryHigh (l r : ℤ) : ℕ :=
  ((Ioc l r).filter w.HighStationary).card

/-- Exact signed balance at all late times. The moving part telescopes
even when the interval contains many separate stationary sites. -/
theorem signed_balance (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0)
    (hq : w.q ≤ v.q) (l r : ℤ) (hlr : l ≤ r) :
    ∀ᶠ t : ℕ in atTop, (w.lowCount t l r : ℤ) + v.lowCount t l r - (r-l) =
      (w.bit t l - w.bit t r) + w.stationaryLow l r - v.stationaryHigh l r := by
  have key : ∀ᶠ t : ℕ in atTop, ∀ i ∈ Ioc l r,
      w.low t i + v.low t i - 1 = (w.bit t (i-1) - w.bit t i) +
      (if w.LowStationary i then (1 : ℤ) else 0) -
      (if v.HighStationary i then (1 : ℤ) else 0) :=
    (eventually_all_finset _).mpr (fun i _ => w.signed_site v hx hw hv hq i)
  filter_upwards [key] with t ht
  have hh := sum_congr (s₁ := Ioc l r) rfl ht
  rw [sum_sub_distrib, sum_add_distrib, w.low_sum l r, v.low_sum l r,
      sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc, Int.toNat_of_nonneg (by omega),
      sum_sub_distrib, sum_add_distrib, telescope _ l r hlr] at hh
  simp only [stationaryLow, stationaryHigh, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact hh

theorem imbalance (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0)
    (hq : w.q ≤ v.q) (l r : ℤ) (hlr : l ≤ r) :
    ∀ᶠ t : ℕ in atTop,
      |(w.lowCount t l r : ℤ) + v.lowCount t l r - (r-l)| ≤
        1 + (w.stationaryLow l r : ℤ) + v.stationaryHigh l r := by
  filter_upwards [w.signed_balance v hx hw hv hq l r hlr] with t ht
  rw [ht, abs_le]
  unfold bit
  split <;> split <;> omega

/-- A finite-time check on the four deficits needed for cancellation.
The time is even, as in the height identity. -/
theorem initial_balance (hx : v.x = w.x) (hw : w.Bounded 0) (hv : v.Bounded 0)
    (hq : w.q ≤ v.q) (l r : ℤ) (hlr : l ≤ r) :
    ∀ᶠ s : ℕ in atTop, (w.lowCount 0 l r : ℤ) + v.lowCount 0 l r - (r-l) =
      (w.bit (2*s) l - w.bit (2*s) r) + w.stationaryLow l r - v.stationaryHigh l r +
      (w.evenShortfall s r - w.evenShortfall s l) +
      (v.evenShortfall s r - v.evenShortfall s l) := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (w.signed_balance v hx hw hv hq l r hlr)
  filter_upwards [eventually_ge_atTop a] with s hs
  have e := ha (2*s) (by omega)
  rw [w.cut_balance s hlr, v.cut_balance s hlr]
  omega

private theorem mirror_run {x : ℤ → ℝ} {l r : ℤ} (h : LineRun x l r) :
    LineRun (fun i => 1 - x (-i)) (-r) (-l) := by
  constructor
  · rw [show -(-r-1)=r+1 by omega, neg_neg]
    exact sub_lt_sub_left h.right _
  · rw [show -(-l+1)=l-1 by omega, neg_neg]
    exact sub_lt_sub_left h.left _
  · intro i h₁ h₂
    have e := h.dec (-(i+1)) (by omega) (by omega)
    rw [show -(i+1)+1= -i by omega] at e
    exact sub_lt_sub_left e _

/-- Complement the labels and reverse the sites. The reflected cut i
corresponds to the original cut −i−1. The no-tie condition is only needed
at the chosen threshold. -/
noncomputable def reflect (avoid : ∀ i : ℤ, w.x 0 i ≠ w.q) : ThresholdLine where
  x t i := 1 - w.x t (-i)
  q := 1 - w.q
  H t i := i + w.H t (-i-1)
  cover t i := by
    obtain ⟨l,r,run,hl,hr⟩ := w.cover t (-i)
    exact ⟨-r,-l,mirror_run run, by omega, by omega⟩
  flip t l r i run hl hr := by
    have h : LineRun (w.x t) (-r) (-l) := by
      simpa using mirror_run run
    rw [w.flip t (-r) (-l) (-i) h (by omega) (by omega), show -r + -l - -i = -(l+r-i) by omega]
  diff t i := by
    obtain ⟨o,ho⟩ := w.origin t (-i)
    have ne : w.x t (-i) ≠ w.q := ho.symm ▸ avoid o
    have h := w.diff t (-i)
    rw [show -(i-1)-1 = -i by omega]
    simp only [sub_le_sub_iff_left]
    rcases lt_or_gt_of_ne ne with hlt|hlt
    · rw [ite_eq_left hlt.le] at h
      rw [ite_eq_right (not_le_of_gt hlt)]
      omega
    · rw [ite_eq_right (not_le_of_gt hlt)] at h
      rw [ite_eq_left hlt.le]
      omega
  stable t i h := by
    have h' : w.x t (-i-1) < w.x t (-i-1+1) := by
      rw [sub_add_cancel, show -i-1 = -(i+1) by omega]
      exact (sub_lt_sub_iff_left _).mp h
    rw [w.stable t (-i-1) h']

theorem reflect_bounded (avoid : ∀ i : ℤ, w.x 0 i ≠ w.q) (i : ℤ) :
    (w.reflect avoid).Bounded i ↔ w.Bounded (-i-1) := by
  have h (t : ℕ) : (w.reflect avoid).deficit t i = w.deficit t (-i-1) := by
    simp [deficit, reflect]
  simp only [Bounded, h]

theorem excludes_high {i : ℤ} {y : ℝ} (hy : w.Settles i y)
    (hn : ¬w.Bounded 0) (avoid : ∀ j : ℤ, w.x 0 j ≠ w.q)
    (hg : ∃ K, (w.reflect avoid).GoodCut K (-i)) : y < w.q := by
  have h : (w.reflect avoid).Settles (-i) (1-y) := by
    filter_upwards [show ∀ᶠ t : ℕ in atTop, w.x t i = y from hy] with t ht
    simp [reflect, ht]
  have h' : ¬ (w.reflect avoid).Bounded 0 :=
    fun hb => hn (w.bounded_at ((w.reflect_bounded avoid 0).mp hb) 0)
  exact (sub_lt_sub_iff_left 1).mp ((w.reflect avoid).excludes_low h h' hg)

end PopStack.ThresholdLine
end
