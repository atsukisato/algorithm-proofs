module

public import PopStack.AnchorsPool
public import PopStack.Fluctuations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite contradiction at the two polynomial scales

Restrict to N = m^160. The near window has length m^72, width m^(-64)
and mean m^8. The far window has length m^112, width m^(-96) and
mean m^16. Taking K = m and k = m^3 lets the uniform initial deviation
be as large as a fraction 1/m of the mean per slice. The proof needs
only finite sums on the possible window outcomes.
-/
@[expose] public section
namespace PopStack

open Finset

/-- The exponents u and v give the expected count m^u per slice and
the reciprocal m^v of the full band width. The slice estimates are
needed only off the exceptional event. The size and normalization
requirements hold on every outcome. -/
def AnchorProfile (m u v : ℕ) (bad A : ℝ) : Prop :=
  ∃ (S : ℕ → Finset ℤ) (W : Finset ℤ) (γ C E : ℝ),
    W.card = m^((3+u)+v) ∧ prefixSites S (m^3) ⊆ W ∧
    γ * W.card = (m:ℝ)^u ∧ A * (m:ℝ)^(3+u) = (prefixSites S (m^3)).card ∧
    (bad < 1 → SliceData S W (m^3) m γ C E ∧ C ≤ m ∧ (m:ℝ)*E ≤ (m:ℝ)^u)

/-- A profile certificate can be generated from local initial estimates
and trajectories with settled origins, before applying any count bound. -/
theorem AnchorProfile.of_source {m u v : ℕ} {bad A : ℝ}
    {S : ℕ → Finset ℤ} {W : Finset ℤ} {γ C E : ℝ}
    (length : W.card = m^((3+u)+v)) (sub : prefixSites S (m^3) ⊆ W)
    (mean : γ * W.card = (m:ℝ)^u)
    (norm : A * (m:ℝ)^(3+u) = (prefixSites S (m^3)).card)
    (good : bad < 1 → ∃ (x : ℕ → ℤ → ℝ) (p : Tracks x) (t : ℕ → ThresholdLine)
      (o : ℤ → ℤ), p.SliceSource S W (m^3) m γ C E t o ∧
        C ≤ m ∧ (m:ℝ)*E ≤ (m:ℝ)^u) : AnchorProfile m u v bad A := by
  refine ⟨S,W,γ,C,E,length,sub,mean,norm,?_⟩
  intro hb
  obtain ⟨_,p,_,_,hs,hc,he⟩ := good hb
  exact ⟨p.slice_data hs,hc,he⟩

/-- Common numerical estimate for both profiles. -/
private theorem slice_estimate {m r C E A : ℝ} (hm : 1 ≤ m) (hr : m^5 ≤ r)
    (hc : 0 ≤ C) (hc' : C ≤ m) (he : m*E ≤ r)
    (h : A * (m^3 * r) ≤ m^3*(r+E+8*m) + (2*m+3)*C*(r+2*m^3*m)) :
    m * (A-1) ≤ 24 := by
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := (by positivity : 0 < m^5).trans_le hr
  have h4 : m^4 ≤ r := (pow_le_pow_right₀ hm (by decide : 4 ≤ 5)).trans hr
  have h2 : m^2 ≤ r := (pow_le_pow_right₀ hm (by decide : 2 ≤ 5)).trans hr
  have hb : (2*m+3)*C*(r+2*m^3*m) ≤ 5*m*m*(3*r) := by
    have hh := mul_le_mul (by linarith : 2*m+3 ≤ 5*m) hc' hc (by positivity)
    exact mul_le_mul hh (by linarith only [h4] : r+2*m^3*m ≤ 3*r)
      (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < m^2*r by positivity)
  linarith only [h, hb, mul_le_mul_of_nonneg_left he (sq_nonneg m),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg m)]

/-- Normalized overshoot, with a penalty of at most the reciprocal
width on an exceptional outcome. -/
theorem AnchorProfile.excess {m u v : ℕ} {bad A : ℝ}
    (P : AnchorProfile m u v bad A) (hm : 1 ≤ (m:ℝ))
    (hu : 5 ≤ u) (hv : v ≤ 96) (hb : 0 ≤ bad) :
    (m:ℝ) * max 0 (A-1) ≤ 24 + (m:ℝ)^97 * bad := by
  obtain ⟨S,W,γ,C,E,hw,hsub,hr,ha,hgood⟩ := P
  have hm0 : 0 < (m:ℝ) := by linarith
  by_cases hz : A ≤ 1
  · rw [max_eq_left (sub_nonpos.mpr hz), mul_zero]
    positivity
  rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hz))]
  by_cases h : bad < 1
  · obtain ⟨hdata,hc,he⟩ := hgood h
    have ht := slicing_bound hdata
    rw [← ha, hr, Nat.cast_pow, pow_add (m:ℝ) 3 u] at ht
    have hbound := slice_estimate hm (pow_le_pow_right₀ hm hu) hdata.nonneg.2.1 hc he ht
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  · have hcount : (A * (m:ℝ)^(3+u)) ≤ (m:ℝ)^((3+u)+v) := by
      rw [ha]
      exact_mod_cast (card_le_card hsub).trans hw.le
    rw [pow_add (m:ℝ) (3+u) v, mul_comm ((m:ℝ)^(3+u))] at hcount
    have hcap : A ≤ (m:ℝ)^v := le_of_mul_le_mul_right hcount (by positivity)
    calc
      _ ≤ (m:ℝ) * (m:ℝ)^96 := mul_le_mul_of_nonneg_left
        (by linarith only [hcap, pow_le_pow_right₀ hm hv]) hm0.le
      _ = (m:ℝ)^97 := (pow_succ' _ _).symm
      _ ≤ (m:ℝ)^97 * bad := le_mul_of_one_le_right (by positivity) (le_of_not_gt h)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The near and far counts refer to the same cut and the same exceptional
event. They need not be independent of one another or of that event. -/
def Window.Profiles (w : Window) (m : ℕ) : Prop :=
  ∀ i, AnchorProfile m 5 64 w.exceptional (w.cuts i).nearCount ∧
       AnchorProfile m 13 96 w.exceptional (w.cuts i).farCount

theorem Window.loss_bound {w : Window} {m : ℕ} (hm : 1 ≤ (m:ℝ))
    (hv : w.Valid) (hp : w.Profiles m) :
    (m:ℝ) * w.loss ≤ (m:ℝ)*w.cost + 192 + 9*((m:ℝ)^97*w.exceptional) := by
  have hs (i : Fin 4) :
      (m:ℝ) * (w.cuts i).excess ≤ 48 + 2*((m:ℝ)^97*w.exceptional) := by
    obtain ⟨hn,hf⟩ := hp i
    have ha := hn.excess hm (by decide) (by decide) hv.1
    have hb := hf.excess hm (by decide) (by decide) hv.1
    unfold Cut.excess
    linarith only [ha,hb]
  have he : (m:ℝ) * w.exceptional ≤ (m:ℝ)^97 * w.exceptional := by
    have hl := pow_le_pow_right₀ hm (show 1 ≤ 97 by decide)
    rw [pow_one] at hl
    exact mul_le_mul_of_nonneg_right hl hv.1
  have ht := sum_le_sum (s := univ) (fun i _ => hs i)
  rw [← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  norm_num at ht
  unfold loss
  linarith only [ht, he]

section Weighted

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (w : Ω → Window)

/-- Simple average bounds on the final signed count and the three raw
costs. No anchor error term appears in these hypotheses. -/
structure WindowEstimates (m : ℕ) : Prop where
  final : (m:ℝ) * ∑ a, p a * |(w a).finalImbalance| ≤ 3
  distance : ∀ i, (m:ℝ) * ∑ a, p a * ((w a).cuts i).distance ≤ 1
  strip : ∀ i, (m:ℝ) * ∑ a, p a * ((w a).cuts i).strip ≤ 2
  slack : ∀ i, (m:ℝ) * ∑ a, p a * ((w a).cuts i).slack ≤ 1
  rare : (m:ℝ)^97 * ∑ a, p a * (w a).exceptional ≤ 1

theorem WindowEstimates.total_cost {m : ℕ} (h : WindowEstimates p w m) :
    (m:ℝ) * ∑ a, p a * (w a).cost ≤ 39 := by
  have hcut (i : Fin 4) :
      (m:ℝ) * ∑ a, p a * ((w a).cuts i).cost ≤ 9 := by
    simp only [Cut.cost, mul_add, sum_add_distrib]
    have hs : (∑ a, p a * (6*((w a).cuts i).slack)) =
        6 * ∑ a, p a * ((w a).cuts i).slack := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [hs]
    linarith only [h.distance i, h.strip i, h.slack i]
  have ht := sum_le_sum (s := univ) (fun i _ => hcut i)
  rw [← mul_sum, sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  norm_num at ht
  simp only [Window.cost, mul_add, sum_add_distrib, Finset.mul_sum]
  simp only [Finset.mul_sum] at ht
  have hf := h.final
  simp only [Finset.mul_sum] at hf
  linarith only [ht, hf]

/-- Explicit finite contradiction for the scales N=m^160. The hypotheses
are local counting, two cut inequalities, and individual moment estimates.
There is no assumption about the probability of finding an anchor. -/
theorem window_impossible {m : ℕ} (hm : 3072 < m)
    (hp : ∀ a, 0 ≤ p a) (hone : ∑ a, p a = 1)
    (hv : ∀ a, (w a).Valid)
    (h₂ : 1 / 2 ≤ ∑ a, p a * (w a).initial^2)
    (h₄ : ∑ a, p a * (w a).initial^4 ≤ 3)
    (hmass : ∑ a, p a * (w a).mass = 8)
    (hprof : ∀ a, (w a).Profiles m)
    (hest : WindowEstimates p w m) : False := by
  have hbig : (3072 : ℝ) < m := by exact_mod_cast hm
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hlow := fluctuation_bound p w hp hone hv h₂ h₄ hmass
  have hh (a : Ω) : (m:ℝ) * (p a * (w a).loss) ≤
      (m:ℝ) * (p a * (w a).cost) + 192 * p a + 9*((m:ℝ)^97*(p a * (w a).exceptional)) := by
    linarith only [mul_le_mul_of_nonneg_left
      (Window.loss_bound hm1 (hv a) (hprof a)) (hp a)]
  have hhigh := sum_le_sum (s := univ) (fun a _ => hh a)
  simp only [sum_add_distrib, ← Finset.mul_sum, hone] at hhigh
  linarith only [hbig, hest.rare, hest.total_cost p w, hhigh,
    mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (m:ℝ))]

end Weighted

section Initial

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {s : ℕ → Ω → ℝ} {q : ℝ} {N : ℕ}

/-- Distributional update of the signed count of low minus high labels.
An independent fresh label contributes 1 and -1 with probability q each.
Testing the distribution suffices, without any coupling to the cut data. -/
structure SignedWalk (p : Ω → ℝ) (s : ℕ → Ω → ℝ) (q : ℝ) (N : ℕ) : Prop where
  range : 1/4 ≤ q ∧ q ≤ 1/2
  zero : ∀ a, s 0 a = 0
  step : ∀ j < N, ∀ f : ℝ → ℝ,
    (∑ a, p a * f (s (j+1) a)) =
      ∑ a, p a * (q * (f (s j a + 1) + f (s j a - 1)) + (1-2*q)*f (s j a))

namespace SignedWalk

theorem second_fourth (h : SignedWalk p s q N) (hone : ∑ a, p a = 1)
    {n : ℕ} (hn : n ≤ N) :
    (∑ a, p a * (s n a)^2) = 2*q*n ∧
    (∑ a, p a * (s n a)^4) ≤ 3*(n:ℝ)^2 := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    obtain ⟨h₂,h₄⟩ := ih (by omega)
    constructor
    · calc
        _ = _ := h.step n hn (fun z => z^2)
        _ = ∑ a, (p a * (s n a)^2 + (2*q) * p a) := by
          exact sum_congr rfl (fun a _ => by ring)
        _ = _ := by rw [sum_add_distrib, ← mul_sum, h₂, hone, Nat.cast_add, Nat.cast_one]; ring
    · obtain ⟨hl,hr⟩ := h.range
      have hleft : 0 ≤ 2*q*n := by
        exact mul_nonneg (by linarith) (by positivity)
      have hright : 2*q*(n:ℝ) ≤ n := by
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      have hs : (12*q)*(2*q*n) ≤ 6*(n:ℝ) :=
        mul_le_mul (by linarith) hright hleft (by norm_num)
      calc
        _ = _ := h.step n hn (fun z => z^4)
        _ = ∑ a, (p a * (s n a)^4 + (12*q)*(p a * (s n a)^2) + (2*q)*p a) := by
          exact sum_congr rfl (fun a _ => by ring)
        _ ≤ _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₂, hone,
            Nat.cast_add, Nat.cast_one]
          linarith only [hs,hr,h₄]

/-- Normalize by m^80, the square root of the window size m^160. -/
theorem normalized {m : ℕ} {w : Ω → Window} (h : SignedWalk p s q (m^160))
    (hm : 0 < (m:ℝ)) (hone : ∑ a, p a = 1)
    (raw : ∀ a, s (m^160) a = (m:ℝ)^80 * (w a).initial) :
    1 / 2 ≤ ∑ a, p a * (w a).initial^2 ∧
      ∑ a, p a * (w a).initial^4 ≤ 3 := by
  obtain ⟨h₂,h₄⟩ := h.second_fourth hone le_rfl
  have hs (k : ℕ) :
      (∑ a, p a * (s (m^160) a)^k) =
      ((m:ℝ)^80)^k * ∑ a, p a * (w a).initial^k := by
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => by rw [raw, mul_pow]; ring)
  rw [hs 2, Nat.cast_pow, ← pow_mul, show 80*2 = 160 by decide] at h₂
  rw [hs 4, Nat.cast_pow, ← pow_mul, show 80*4 = 320 by decide,
    ← pow_mul, show 160*2 = 320 by decide] at h₄
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^160 by positivity)
    rw [h₂, mul_comm ((m:ℝ)^160)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.range.1]) (by positivity)
  · apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^320 by positivity)
    rwa [mul_comm ((m:ℝ)^320) 3]

end SignedWalk
end Initial

namespace ThresholdLine

/-- Number of labels in the difference of the low sets on (0,L]. -/
noncomputable def stripCount (u v : ThresholdLine) (t : ℕ) (L : ℤ) : ℕ :=
  ((Ioc 0 L).filter fun i => u.q < u.x t i ∧ u.x t i ≤ v.q).card

private theorem strip_difference {u v : ThresholdLine} {i L : ℤ} (t : ℕ)
    (same : u.x = v.x) (ord : u.q ≤ v.q) (hi : i ≤ L) :
    u.lowCount t 0 i ≤ v.lowCount t 0 i ∧
      v.lowCount t 0 i ≤ u.lowCount t 0 i + u.stripCount v t L := by
  unfold lowCount stripCount
  rw [← same]
  let A := (Ioc 0 i).filter fun j => u.x t j ≤ u.q
  let B := (Ioc 0 i).filter fun j => u.x t j ≤ v.q
  let C := (Ioc 0 L).filter fun j => u.q < u.x t j ∧ u.x t j ≤ v.q
  have hs : A ⊆ B := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h1,h2.trans ord⟩
  have hd : B \ A ⊆ C := by
    intro j hj
    obtain ⟨hb,ha⟩ := mem_sdiff.mp hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    have h3 := mem_Ioc.mp h1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h3.1,h3.2.trans hi⟩,
      lt_of_not_ge (fun h => ha (mem_filter.mpr ⟨h1,h⟩)), h2⟩
  refine ⟨card_le_card hs, ?_⟩
  change B.card ≤ A.card + C.card
  have h := card_le_card hd
  have heq := card_sdiff_add_card_eq_card hs
  omega

theorem near_estimate {v : ThresholdLine} {K : ℕ} {i : ℤ} (s : ℕ) (hk : 1 ≤ K)
    (hi : 0 ≤ i) (hv : v.Anchor K i) :
    |v.evenShortfall s 0| ≤ i + 2*(K:ℤ) := by
  have hf := v.shortfall_bound hk hv s
  have h1 := v.span 0 0 i hi
  have h2 := v.span (2*s) 0 i hi
  unfold evenShortfall at hf ⊢
  rw [abs_le]
  omega

theorem far_estimate {u v : ThresholdLine} {K : ℕ} {i L : ℤ} (s : ℕ) (hk : 1 ≤ K)
    (same : u.x = v.x) (ord : u.q ≤ v.q) (hl : 0 ≤ i) (hi : i ≤ L)
    (hu : u.Anchor K i) (hv : v.Anchor K i) :
    |u.evenShortfall s 0 - v.evenShortfall s 0| ≤
      (u.stripCount v 0 L : ℤ) + u.stripCount v (2*s) L + 4*(K:ℤ) := by
  have h₁ := u.shortfall_bound hk hu s
  have h₂ := v.shortfall_bound hk hv s
  have h₃ := u.cut_balance s hl
  have h₄ := v.cut_balance s hl
  have h₅ := strip_difference 0 same ord hi
  have h₆ := strip_difference (2*s) same ord hi
  rw [abs_le]
  omega

end ThresholdLine

/-- All cut terms are normalized by m^80. Absolute values allow the two
possible signs of a boundary term and the reflected line. A positive
count gives a recurrent stop, rather than a bound on the deficit. -/
def Cut.FromLines (c : Cut) (m : ℕ) : Prop :=
  ∃ (u v : ThresholdLine) (s : ℕ),
    u.x = v.x ∧ u.q ≤ v.q ∧
    (m:ℝ)^80 * |c.wide| = (|v.evenShortfall s 0| : ℤ) ∧
    (m:ℝ)^80 * |c.fine - c.wide| = (|u.evenShortfall s 0 - v.evenShortfall s 0| : ℤ) ∧
    (m:ℝ)^80 * c.strip =
      (u.stripCount v 0 ((m:ℤ)^112) : ℝ) + u.stripCount v (2*s) ((m:ℤ)^112) ∧
    (0 < c.nearCount → ∃ i : ℤ, 0 ≤ i ∧ i ≤ (m:ℤ)^72 ∧ v.Anchor m i) ∧
    (0 < c.farCount → ∃ i : ℤ, 0 ≤ i ∧ i ≤ (m:ℤ)^112 ∧ u.Anchor m i ∧ v.Anchor m i)

theorem Cut.FromLines.control {c : Cut} {m : ℕ} (hc : c.FromLines m)
    (hm : 1 ≤ m) (hd : (m:ℝ)^80 * c.distance = (m:ℝ)^72)
    (hb : (m:ℝ)^80 * c.slack = (m:ℝ)) (hs : 0 ≤ c.strip) : c.Control := by
  obtain ⟨u,v,s,hx,hq,h1,h2,h3,hnear,hfar⟩ := hc
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ)^80 := by positivity
  refine ⟨?_,hs,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hmp
    rw [mul_zero,hd]
    positivity
  · apply le_of_mul_le_mul_left _ hmp
    rw [mul_zero,hb]
    positivity
  · intro hn
    obtain ⟨i,hl,hi,ha⟩ := hnear hn
    have he := ThresholdLine.near_estimate s hm hl ha
    have he' : |v.evenShortfall s 0| ≤ (m:ℤ)^72 + 2*(m:ℤ) := by omega
    apply le_of_mul_le_mul_left _ hmp
    rw [h1, mul_add, hd, mul_left_comm _ 2, hb]
    exact_mod_cast he'
  · intro hf
    obtain ⟨i,hl,hi,hu,hv⟩ := hfar hf
    have he := ThresholdLine.far_estimate s hm hx hq hl hi hu hv
    apply le_of_mul_le_mul_left _ hmp
    rw [h2, mul_add, h3, mul_left_comm _ 4, hb]
    exact_mod_cast he

/-- Geometry and conservation for a single outcome of the two-scale
argument. The line trajectories are needed on the good event only. -/
structure Window.FromLines (w : Window) (m : ℕ) : Prop where
  exceptional : 0 ≤ w.exceptional
  balance : w.initial - w.finalImbalance = ∑ i, (w.cuts i).fine
  distance : ∀ i, (m:ℝ)^80 * (w.cuts i).distance = (m:ℝ)^72
  slack : ∀ i, (m:ℝ)^80 * (w.cuts i).slack = (m:ℝ)
  strip : ∀ i, 0 ≤ (w.cuts i).strip
  lines : w.exceptional < 1 → ∀ i, (w.cuts i).FromLines m
  profiles : w.Profiles m

theorem Window.FromLines.valid {w : Window} {m : ℕ} (h : w.FromLines m)
    (hm : 1 ≤ m) : w.Valid := by
  refine ⟨h.exceptional, h.balance, ?_, ?_⟩
  · intro he i
    exact (h.lines he i).control hm (h.distance i) (h.slack i) (h.strip i)
  · intro i
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^80)
    unfold Cut.cost
    rw [mul_zero, mul_add, mul_add, h.distance, mul_left_comm _ 6, h.slack]
    have hs := h.strip i
    positivity

section Raw
variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {w : Ω → Window} {m : ℕ}

/-- Remaining first moments in the units of the underlying counts. The
powers come from δ N = m^64 and δ' L = m^48. No upper estimate on the
anchor counts or their deviations is among these moment conditions. -/
structure WindowMeans (p : Ω → ℝ) (w : Ω → Window) (m : ℕ) : Prop where
  near : ∀ i, ∑ a, p a * ((w a).cuts i).nearCount = 1
  far : ∀ i, ∑ a, p a * ((w a).cuts i).farCount = 1
  final : (m:ℝ)^80 * ∑ a, p a * |(w a).finalImbalance| ≤ 1 + 2*(m:ℝ)^64
  strips : ∀ i, (m:ℝ)^80 * ∑ a, p a * ((w a).cuts i).strip ≤ 2*(m:ℝ)^48
  rare : (m:ℝ)^97 * ∑ a, p a * (w a).exceptional ≤ 1

theorem WindowMeans.mass (h : WindowMeans p w m) : ∑ a, p a * (w a).mass = 8 := by
  simp only [Window.mass, mul_sum, mul_add]
  rw [sum_comm]
  simp only [sum_add_distrib, h.near, h.far, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem normalized_cost {t x : ℝ} (ht : 1 ≤ t) (b : ℝ)
    (h : t^80 * x ≤ b * t^79) : t * x ≤ b := by
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < t^79 by positivity)
  convert h using 1
  ring

theorem WindowMeans.estimates (h : WindowMeans p w m) (hm : 1 ≤ (m:ℝ))
    (hone : ∑ a, p a = 1) (geom : ∀ a, (w a).FromLines m) :
    WindowEstimates p w m := by
  have avgConst (f : Ω → ℝ) (r : ℝ) (hval : ∀ a, (m:ℝ)^80 * f a = r) :
      (m:ℝ)^80 * ∑ a, p a * f a = r := by
    calc
      _ = ∑ a, p a * r := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, hval]
      _ = r := by rw [← sum_mul,hone,one_mul]
  refine ⟨?_,?_,?_,?_,h.rare⟩
  · apply normalized_cost hm
    have he := pow_le_pow_right₀ hm (show 64 ≤ 79 by decide)
    have hg := one_le_pow₀ (n := 79) hm
    linarith only [he,hg,h.final]
  · intro i
    apply normalized_cost hm
    rw [avgConst _ _ (fun a => (geom a).distance i), one_mul]
    exact pow_le_pow_right₀ hm (by decide)
  · intro i
    apply normalized_cost hm
    have he := pow_le_pow_right₀ hm (show 48 ≤ 79 by decide)
    linarith only [he, h.strips i]
  · intro i
    apply normalized_cost hm
    rw [avgConst _ _ (fun a => (geom a).slack i), one_mul]
    simpa only [pow_one] using pow_le_pow_right₀ hm (show 1 ≤ 79 by decide)

/-- A symmetric initial walk and the two families of local stationary
profiles cannot coexist at any m > 3072. All moments used by the argument
are derived from the walk law and the first moments of the band counts. -/
theorem stationary_window_impossible {s : ℕ → Ω → ℝ} {q : ℝ}
    (hm : 3072 < m) (hp : ∀ a, 0 ≤ p a) (hone : ∑ a, p a = 1)
    (hs : SignedWalk p s q (m^160))
    (raw : ∀ a, s (m^160) a = (m:ℝ)^80 * (w a).initial)
    (geom : ∀ a, (w a).FromLines m) (means : WindowMeans p w m) : False := by
  have h1 : 1 ≤ m := by omega
  have hr : 1 ≤ (m:ℝ) := by exact_mod_cast h1
  obtain ⟨h₂,h₄⟩ := hs.normalized (by linarith : 0 < (m:ℝ)) hone raw
  exact window_impossible p w hm hp hone (fun a => (geom a).valid h1) h₂ h₄ means.mass
    (fun a => (geom a).profiles) (means.estimates hr hone geom)

end Raw

end PopStack
end
