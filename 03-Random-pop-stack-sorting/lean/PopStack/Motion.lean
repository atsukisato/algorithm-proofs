module

public import PopStack.Speed
public import PopStack.UniformCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strict motion and speed of every initial label

A finite cover of the newly arrived low labels bounds the height gain
without subtracting infinite cardinalities. Uniform displacement and
count bounds then exclude late stops in every fixed linear window.
-/

@[expose] public section
namespace PopStack
open Filter MeasureTheory Finset
open scoped Classical Topology

namespace Tracks

variable {w : ThresholdLine} (p : Tracks w.x)

/-- If U contains every low label that started beyond k and finished
weakly to the left of i, its size bounds the excess over the initial
height at k. The statement does not require k ≤ i or i ≤ k. -/
theorem height_cover (t : ℕ) (i k : ℤ) (U : Finset ℤ)
    (covers : ∀ z, k < z → w.x 0 z ≤ w.q → p.pos t z ≤ i → z ∈ U) :
    w.H t i ≤ w.H 0 k + U.card := by
  induction t generalizing i U with
  | zero =>
    rcases le_total i k with h | h
    · exact (w.span 0 i k h).1.trans (by omega)
    have sub : ((Ioc k i).filter fun z => w.x 0 z ≤ w.q) ⊆ U := by
      intro z hz
      obtain ⟨hm,hy⟩ := mem_filter.mp hz
      obtain ⟨hk,hi⟩ := mem_Ioc.mp hm
      exact covers z hk hy (by rwa [p.start])
    have hd : w.lowCount 0 k i ≤ U.card := card_le_card sub
    have he := w.height_count 0 h
    omega
  | succ t ih =>
    obtain ⟨l,r,h,_,hr⟩ := w.cover t i
    let origin (j : ℤ) := (p.full (t+1) j).choose
    let V := ((Ioc i r).filter fun j => w.x (t+1) j ≤ w.q).image origin
    have hv : V.card ≤ w.lowCount (t+1) i r := card_image_le
    have hp : w.H t r ≤ w.H 0 k + (U ∪ V : Finset ℤ).card := by
      apply ih
      intro z hk hy hz
      have hright : p.pos (t+1) z ≤ r := by
        obtain ⟨a,b,g,hl,hb⟩ := w.cover t (p.pos t z)
        have he : b ≤ r := by
          by_contra hn
          exact not_lt_of_ge h.right.le (g.dec r (by omega) (by omega))
        rw [p.moves g hl hb]
        omega
      rcases le_or_gt (p.pos (t+1) z) i with hm | hm
      · exact mem_union_left _ (covers z hk hy hm)
      apply mem_union_right
      refine mem_image.mpr ⟨p.pos (t+1) z,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hm,hright⟩,by rwa [p.labels]⟩,?_⟩
      apply p.position_injective (t+1)
      exact (p.full (t+1) (p.pos (t+1) z)).choose_spec
    have hh := w.height_count (t+1) hr
    have hu := card_union_le U V
    rw [w.stable _ _ h.right] at hh
    omega

/-- All labels that can contribute to the net gain have their endpoints
in a slightly larger linear window. -/
theorem gain_estimate (C k t : ℕ) (ht : 1 ≤ t) (i : ℤ) (hi : |i| ≤ (C:ℤ)*t)
    (first : ∀ z, i < z → i-t ≤ p.pos 1 z)
    (speed : ∀ z, |p.pos t z| ≤ (((C+3:ℕ):ℤ)*t) →
      |p.pos t z - z| ≤ (t:ℤ) + (↑(t/k):ℤ)) :
    w.H t i - w.H 0 i ≤ (w.lowCount 0 i (i+t+↑(t/k)) : ℤ) := by
  apply sub_le_iff_le_add'.mpr
  apply p.height_cover
  intro z hz hy hend
  have hdist := p.two_per_step le_rfl ht z
  have hb : |p.pos t z| ≤ (((C+3:ℕ):ℤ)*t) := by
    have hf := first z hz
    rw [abs_le] at hi hdist ⊢
    push_cast
    rw [add_mul]
    constructor <;> omega
  have hs := abs_le.mp (speed z hb)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,by omega⟩,hy⟩

theorem moves_left {t : ℕ} {z : ℤ} (ht : 1 ≤ t) (hz : w.x 0 z ≤ w.q)
    (prev : ¬ w.stopped (t-1) (p.pos (t-1) z)) (now : ¬ w.stopped t (p.pos t z)) :
    p.pos (t+1) z < p.pos t z := by
  obtain ⟨l,r,h,hl,hr⟩ := w.cover t (p.pos t z)
  have hs := w.short ht h
  have left : l < p.pos t z := by
    by_contra hn
    have he : l = p.pos t z := by omega
    exact now ⟨he ▸ h.left,by rwa [p.labels]⟩
  rw [p.moves h hl hr]
  by_contra hn
  have hc : w.Center t (p.pos t z) :=
    ⟨h.dec _ (by omega) (by omega),h.dec _ (by omega) (by omega)⟩
  obtain ⟨hu,_,he⟩ := w.center_before (t := t-1) (i := p.pos t z)
    (by rwa [Nat.sub_add_cancel ht])
  rw [Nat.sub_add_cancel ht, p.labels] at he
  have eq : p.pos t z = p.pos (t-1) z := by
    apply p.distinct (t-1)
    rw [p.labels,he]
  apply prev
  rw [← eq]
  exact ⟨by simpa using w.up_of_not_down hu,he.ge.trans hz⟩

end Tracks

namespace ThresholdLine

/-- A late stopped low label needs a gain close to t/2, contradicting
the bound for newly arrived low labels when t ≥ k. -/
theorem no_stop {w : ThresholdLine} (p : Tracks w.x)
    {C k t : ℕ} (hk : 0 < k) (hq : w.q + 4/(k:ℝ) < 1/2) (ht : k ≤ t)
    {i : ℤ} (hi : |i| ≤ (C:ℤ)*t) (good : w.GoodCut (t/k) i)
    (count : (w.lowCount 0 i (i+t+↑(t/k)) : ℝ) ≤ (w.q + 3/k)*t)
    (first : ∀ z, i < z → i-t ≤ p.pos 1 z)
    (speed : ∀ z, |p.pos t z| ≤ (((C+3:ℕ):ℤ)*t) →
      |p.pos t z - z| ≤ (t:ℤ) + (↑(t/k):ℤ)) :
    ¬ w.stopped t i := by
  intro stop
  obtain ⟨_,hp⟩ := w.trace t i stop
  have upper := (w.trace_window good hp).2.2.2
  unfold deficit at upper
  have low := p.gain_estimate C k t (by omega) i hi first speed
  have hlow : (t:ℝ) - 2 * (w.lowCount 0 i (i+t+↑(t/k)) : ℝ) ≤ ((t/k:ℕ):ℝ)+1 := by
    have h : (t:ℤ) - 2 * (w.lowCount 0 i (i+t+↑(t/k)) : ℤ) ≤ ((t/k:ℕ):ℤ)+1 := by omega
    simpa only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_one]
      using (Int.cast_le (R := ℝ)).mpr h
  have hdiv : ((t/k:ℕ):ℝ) ≤ (t:ℝ)/k := Nat.cast_div_le
  have h1 : (1:ℝ) ≤ (t:ℝ)/k := by rw [le_div_iff₀ (by positivity),one_mul]; exact_mod_cast ht
  have hres := mul_lt_mul_of_pos_right hq (show (0:ℝ) < t by exact_mod_cast (hk.trans_le ht))
  simp only [div_eq_mul_inv] at hlow hdiv h1 hres count
  linarith only [hlow,hdiv,h1,hres,count]

end ThresholdLine

namespace IID

/-- Local estimates needed only in the linear window of radius 3t. -/
def CountsHold (ω : Ω) : Prop :=
  ∀ k : ℕ, 10 < k → ∀ᶠ t : ℕ in atTop, ∀ i ∈ Icc (-((3:ℤ)*t)) ((3:ℤ)*t),
    (sample (1/2-5/k) ω).GoodCut (t/k) i ∧
      ((sample (1/2-5/k) ω).lowCount 0 i (i+t+↑(t/k)) : ℝ) ≤ (1/2-5/k + 3/k)*t

def CrossingsHold (ω : Ω) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ i z : ℤ, |i| ≤ (3:ℤ)*t → i < z → i - t ≤ position ω 1 z

def SpeedHolds (ω : Ω) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ t : ℕ in atTop, ∀ z : ℤ, |position ω t z| ≤ (6:ℤ)*t →
    |position ω t z - z| ≤ (t:ℤ) + (↑(t/k):ℤ)

private theorem left_motion {ω : Ω} {p : Tracks (sample 0 ω).x} (hp : p.pos = position ω)
    (hx : (sample 0 ω).x 0 = x ω) (hc : CountsHold ω) (hs : SpeedHolds ω)
    (hf : CrossingsHold ω) (i : ℤ) (hi : x ω i < 1/2) :
    ∀ᶠ t : ℕ in atTop, position ω (t+1) i < position ω t i := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (10:ℝ) (5 / (1/2 - x ω i)))
  have hk₁ : 10 < k := by exact_mod_cast ((le_max_left _ _).trans_lt hk)
  have hk₀ : 0 < k := by omega
  let q := (1:ℝ)/2-5/k
  have hi' : x ω i ≤ q := by
    have hu := (div_lt_iff₀ (by linarith : 0 < 1/2-x ω i)).mp ((le_max_right _ _).trans_lt hk)
    unfold q
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith
  have hq : q + 4/k < 1/2 := by
    unfold q
    linarith only [show 4/(k:ℝ) < 5/k by gcongr; norm_num]
  let w := sample q ω
  have never : ∀ᶠ t : ℕ in atTop, ¬ w.stopped t (p.pos t i) := by
    filter_upwards [hc k hk₁,hf,hs k hk₀,eventually_ge_atTop k,p.eventually_inside i]
      with t hcnt hfirst hspeed ht hpos
    obtain ⟨hg,hu⟩ := hcnt (p.pos t i) (mem_Icc.mpr (abs_le.mp hpos))
    apply ThresholdLine.no_stop (w := w) p hk₀ hq ht (C := 3) hpos hg hu
    · intro z hz
      rw [hp] at hpos hz ⊢
      exact hfirst _ z hpos hz
    · rw [hp]
      exact hspeed
  obtain ⟨s,ht⟩ := eventually_atTop.mp never
  filter_upwards [eventually_ge_atTop (s+1)] with t ht'
  rw [← hp]
  exact p.moves_left (w := w) (by omega)
    (show (sample 0 ω).x 0 i ≤ q by rwa [hx])
    (ht _ (by omega)) (ht _ (by omega))


/-- Signed displacement in the original spatial units, divided by the
number of passes. -/
noncomputable def velocity (ω : Ω) (i : ℤ) (t : ℕ) : ℝ :=
  ((position ω t i : ℝ) - i) / t

private theorem left_speed {ω : Ω} {p : Tracks (sample 0 ω).x} (hp : p.pos = position ω)
    (hs : SpeedHolds ω) (i : ℤ)
    (hl : ∀ᶠ t : ℕ in atTop, position ω (t+1) i < position ω t i) :
    Tendsto (velocity ω i) atTop (𝓝 (-1)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(-1-a))
    have ha' : 0 < -1-a := by linarith
    have hk₀ : 0 < k := Nat.cast_pos.mp ((by positivity : (0:ℝ) < 1/(-1-a)).trans hk)
    have ha₁ : 1/(k:ℝ) < -1-a := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ ha'] at hk
      rwa [mul_comm]
    filter_upwards [hs k hk₀, p.eventually_inside i, eventually_gt_atTop 0] with t ht hpos ht'
    rw [hp] at hpos
    have hd : |position ω t i - i| ≤ (t:ℤ) + (↑(t/k):ℤ) :=
      ht i (hpos.trans (by omega))
    have hu := (abs_le.mp hd).1
    have hu' : -((t:ℝ)+((t/k:ℕ):ℝ)) ≤ (position ω t i:ℝ) - i := by
      simpa only [Int.cast_neg,Int.cast_sub,Int.cast_add,Int.cast_natCast]
        using (Int.cast_le (R := ℝ)).mpr hu
    have hdiv : ((t/k:ℕ):ℝ) ≤ (t:ℝ)/k := Nat.cast_div_le
    have hh := mul_lt_mul_of_pos_right ha₁ (show 0 < (t:ℝ) by positivity)
    rw [velocity,lt_div_iff₀ (by positivity)]
    simp only [div_eq_mul_inv] at hdiv hh
    linarith only [hh,hu',hdiv]
  · intro b hb
    obtain ⟨s,hs'⟩ := eventually_atTop.mp hl
    have hc (t : ℕ) (ht : s ≤ t) : position ω t i + t ≤ position ω s i + s := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih => have := hs' t ht; omega
    let d := (position ω s i:ℝ) + s - i
    have hp' : 0 < b+1 := by linarith
    filter_upwards [eventually_ge_atTop s,eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (d/(b+1)))] with t ht ht' hd
    rw [div_lt_iff₀ hp'] at hd
    have h₁ : (position ω t i:ℝ) + t ≤ (position ω s i:ℝ) + s := by
      simpa only [Int.cast_add,Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr (hc t ht)
    rw [velocity, div_lt_iff₀ (by positivity)]
    unfold d at hd
    linarith

def GoesLeft (ω : Ω) (i : ℤ) : Prop :=
  (∀ᶠ t : ℕ in atTop, position ω (t+1) i < position ω t i) ∧
  Tendsto (velocity ω i) atTop (𝓝 (-1))

def GoesRight (ω : Ω) (i : ℤ) : Prop :=
  (∀ᶠ t : ℕ in atTop, position ω t i < position ω (t+1) i) ∧
  Tendsto (velocity ω i) atTop (𝓝 1)

theorem motion_of_bounds (hc : ∀ᵐ ω ∂μ, CountsHold ω)
    (hf : ∀ᵐ ω ∂μ, CrossingsHold ω) (hs : ∀ᵐ ω ∂μ, SpeedHolds ω) :
    ∀ᵐ ω ∂μ, ∀ i, (x ω i < 1/2 ∧ GoesLeft ω i) ∨ (1/2 < x ω i ∧ GoesRight ω i) := by
  have L : ∀ᵐ ω ∂μ, ∀ i, x ω i < 1/2 → GoesLeft ω i := by
    filter_upwards [hc,hf,hs,ae_position 0] with ω c f v he
    obtain ⟨p,hp,hx⟩ := he
    intro i hi
    have hl := left_motion hp hx c v f i hi
    exact ⟨hl,left_speed hp v i hl⟩
  filter_upwards [L,mirror_preserving.quasiMeasurePreserving.ae L,
    ae_position_mirror,ae_avoid (1/2)] with ω hl hr hm hne
  intro i
  rcases lt_or_gt_of_ne (hne i) with h | h
  · exact Or.inl ⟨h,hl i h⟩
  have hlo : x (mirror ω) (-i) < 1/2 := by
    change 1 - x ω (- -i) < 1/2
    rw [neg_neg]
    linarith
  obtain ⟨h₁,h₂⟩ := hr (-i) hlo
  refine Or.inr ⟨h,?_,?_⟩
  · simpa only [hm,neg_lt_neg_iff] using h₁
  · have he : velocity ω i = fun t => -velocity (mirror ω) (-i) t := by
      funext t
      simp only [velocity,hm,Int.cast_neg]
      ring
    rw [he]
    simpa only [neg_neg] using h₂.neg


/-- The count estimates are needed only at a countable sequence of
thresholds that tends to the median from the left. -/
theorem counts_hold : ∀ᵐ ω ∂μ, CountsHold ω := by
  unfold CountsHold
  rw [ae_all_iff]
  intro k
  by_cases hk : 10 < k
  · have hkr : 10 < (k:ℝ) := by exact_mod_cast hk
    have hp : 0 < (1:ℝ)/2 - 5/k := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    have hu : (1:ℝ)/2 - 5/k < 1/2 := sub_lt_self _ (by positivity)
    filter_upwards [uniform_cut _ hp hu 3 k (by omega)] with ω h
    intro _
    simpa only [Nat.cast_ofNat] using h
  · exact Eventually.of_forall (fun _ h => (hk h).elim)

/-- Sparse odd gaps and sublinear initial runs supply the only
displacement estimate needed by the height calculation. -/
theorem motion_of_gaps (hg : ∀ C k : ℕ, ∀ᵐ ω ∂μ, SparseGaps (sample 0 ω) C k) :
    ∀ᵐ ω ∂μ, ∀ i, (x ω i < 1/2 ∧ GoesLeft ω i) ∨ (1/2 < x ω i ∧ GoesRight ω i) := by
  apply motion_of_bounds counts_hold
  · simpa only [CrossingsHold,Nat.cast_ofNat] using first_crossing_of_short 3 (short_first 3 1)
  · unfold SpeedHolds
    rw [ae_all_iff]
    intro k
    by_cases hk : 0 < k
    · filter_upwards [uniform_speed_of_gaps 6 k hk (hg _ _) (short_first _ _)] with ω h
      intro _
      simpa only [Nat.cast_ofNat] using h
    · exact Eventually.of_forall (fun _ h => (hk h).elim)


/-- Strict motion and unit absolute speed, simultaneously for all
initial labels, in the form used in the statement on the infinite line. -/
theorem infinite_of_gaps (hg : ∀ C k : ℕ, ∀ᵐ ω ∂μ, SparseGaps (sample 0 ω) C k) :
    ∀ᵐ ω ∂μ, ∀ i : ℤ,
      (x ω i < 1/2 → ∀ᶠ t : ℕ in atTop, position ω (t+1) i < position ω t i) ∧
      (1/2 < x ω i → ∀ᶠ t : ℕ in atTop, position ω t i < position ω (t+1) i) ∧
      Tendsto (fun t : ℕ => |(position ω t i:ℝ) - (i:ℝ)| / t) atTop (𝓝 1) := by
  filter_upwards [motion_of_gaps hg] with ω h
  intro i
  rcases h i with ⟨hl,h₁,h₂⟩|⟨hr,h₁,h₂⟩
  · refine ⟨fun _ => h₁,fun h => (hl.asymm h).elim,?_⟩
    simpa only [velocity,abs_div,abs_neg,abs_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h₂.abs
  · refine ⟨fun h => (hr.asymm h).elim,fun _ => h₁,?_⟩
    simpa only [velocity,abs_div,abs_one,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using h₂.abs

end IID

end PopStack
end
