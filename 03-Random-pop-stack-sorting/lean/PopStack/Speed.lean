module

public import PopStack.Position
public import PopStack.Records

/-!
# Uniform upper speed on the infinite line

The reference row can depend on the length of the observation window,
provided its index is bounded. We work with labels whose final positions
are prescribed to lie in a growing interval. This form is useful when
bounding the gain at a cut.
-/

@[expose] public section
namespace PopStack
open Filter Finset

/-- A bounded choice of row with few parity changes in the list of descents. -/
def SparseGaps (w : ThresholdLine) (C k : ℕ) : Prop :=
  ∃ R : ℕ, ∀ᶠ t : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
    k * (oddGaps (w.down r) (Icc (-((C:ℤ)*t)) ((C:ℤ)*t))).card ≤ t

/-- The largest first-pass jump from a run touching the window is at most t/k. -/
def ShortRuns (w : ThresholdLine) (C k : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ i l r : ℤ, |i| ≤ (C:ℤ)*t →
    LineRun (w.x 0) l r → l ≤ i → i ≤ r → (k:ℤ)*(r-l) ≤ (t:ℤ)

namespace Tracks

variable {w : ThresholdLine} (p : Tracks w.x)

/-- The descent predicates and the tracked position satisfy the hypotheses
of the record estimate from every reference row after the initial pass. -/
theorem line_trace {r : ℕ} (hr : 1 ≤ r) (i : ℤ) (n : ℕ) :
    DescentTrace (fun s => w.down (r+s)) (fun s => p.pos (r+s) i) n := by
  constructor
  · intro s _ z hz h
    exact not_lt_of_ge (w.inactive h).le hz
  · intro s _ z hz
    exact w.parent hz
  · intro s _
    obtain ⟨l,b,h,hl,hb⟩ := w.cover (r+s) (p.pos (r+s) i)
    have hs := w.short (by omega) h
    rw [← Nat.add_assoc,p.moves h hl hb]
    omega
  · intro s _ he
    obtain ⟨l,b,h,hl,hb⟩ := w.cover (r+s) (p.pos (r+s) i)
    rw [← Nat.add_assoc,p.moves h hl hb] at he
    exact ⟨h.dec _ hl (by omega),h.dec _ (by omega) (by omega)⟩
  · intro s _ he
    obtain ⟨l,b,h,hl,hb⟩ := w.cover (r+s) (p.pos (r+s) i)
    rw [← Nat.add_assoc,p.moves h hl hb] at he
    exact ⟨h.dec _ (by omega) (by omega),h.dec _ (by omega) (by omega)⟩

/-- A coarse estimate in either direction, before using the odd gaps. -/
theorem two_per_step {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (i : ℤ) :
    |p.pos t i - p.pos s i| ≤ 2*((t:ℤ)-s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    obtain ⟨l,b,h,hl,hb⟩ := w.cover t (p.pos t i)
    have hh := w.short (hs.trans ht) h
    rw [p.moves h hl hb]
    rw [abs_le] at ih ⊢
    omega

theorem earlier_in_window {s t C : ℕ} {i : ℤ}
    (hs : 1 ≤ s) (hst : s ≤ t) (he : |p.pos t i| ≤ (C:ℤ)*t) :
    |p.pos s i| ≤ (((C+2:ℕ):ℤ)*t) := by
  have h := p.two_per_step hs hst i
  rw [abs_le] at h he
  rw [abs_le, Nat.cast_add, add_mul]
  omega

theorem record_window {r t C : ℕ} {i : ℤ} (hr : 1 ≤ r) (ht : r ≤ t)
    (he : |p.pos t i| ≤ (C:ℤ)*t) :
    (p.pos t i - p.pos r i).natAbs ≤ t-r +
      (oddGaps (w.down r)
        (Icc (-(((C+4:ℕ):ℤ)*t)) (((C+4:ℕ):ℤ)*t))).card := by
  let J := Icc (-(((C+4:ℕ):ℤ)*t)) (((C+4:ℕ):ℤ)*t)
  have hJ : CutInterval J := by
    intro a ha b hb z hz hz'
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans hz,hz'.trans (mem_Icc.mp hb).2⟩
  have hc : CoversTrace (fun s => w.down (r+s)) (fun s => p.pos (r+s) i) (t-r) J := by
    intro s hs z _ hlo hhi
    dsimp only at hlo hhi
    have h := p.earlier_in_window (s := r+s) (by omega) (by omega) he
    rw [abs_le,Nat.cast_add,add_mul] at h
    unfold J
    rw [mem_Icc,Nat.cast_add,add_mul]
    omega
  have h := displacement_le_oddGaps (p.line_trace hr i (t-r)) hJ hc
  rwa [Nat.add_sub_of_le ht,Nat.add_zero] at h

private theorem first_jump {C k t : ℕ} (hk : 0 < k) (i : ℤ)
    (h : ∀ i l r : ℤ, |i| ≤ (C:ℤ)*t → LineRun (w.x 0) l r → l ≤ i → i ≤ r →
      (k:ℤ)*(r-l) ≤ (t:ℤ)) (he : |p.pos 1 i| ≤ (C:ℤ)*t) :
    |p.pos 1 i - i| ≤ ((t/k:ℕ):ℤ) := by
  obtain ⟨a,b,run,ha,hb⟩ := w.cover 0 (p.pos 0 i)
  have hm : p.pos 1 i = a+b-i := by
    rw [show 1 = (0:ℕ)+1 by decide,p.moves run ha hb,p.start]
  rw [p.start] at ha hb
  have hd := h _ a b he run (by omega) (by omega)
  have hle : (b-a).toNat ≤ t/k := by
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
    have hcast : (k:ℤ)*(↑(b-a).toNat:ℤ) ≤ (t:ℤ) := by
      rwa [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast hcast
  rw [abs_le]
  omega

/-- A long first pass at a distant origin cannot enter the window
through an initially short run. -/
theorem first_crossing {C : ℕ} (h : ShortRuns w C 1) :
    ∀ᶠ t : ℕ in atTop, ∀ i z : ℤ, |i| ≤ (C:ℤ)*t → i < z → i - t ≤ p.pos 1 z := by
  filter_upwards [h] with t ht
  intro i z hi hz
  obtain ⟨a,b,run,ha,hb⟩ := w.cover 0 (p.pos 0 z)
  rw [show 1 = (0:ℕ)+1 by decide,p.moves run ha hb,p.start]
  rw [p.start] at ha hb
  by_cases hl : a ≤ i
  · have hh := ht i a b hi run hl (by omega)
    omega
  omega


private theorem third {t k : ℕ} (hk : 0 < k) : 3*(t/(3*k)) ≤ t/k := by
  rw [Nat.le_div_iff_mul_le hk, mul_comm 3, mul_assoc]
  exact Nat.div_mul_le_self _ _

/-- The record estimate applies simultaneously to all endpoint labels.
The costs of the first reversal, the reference time and the odd gaps
each use at most one third of the available error. -/
theorem uniform_speed {C k : ℕ} (hk : 0 < k)
    (gaps : SparseGaps w (C+4) (3*k)) (small : ShortRuns w (C+2) (3*k)) :
    ∀ᶠ t : ℕ in atTop, ∀ i : ℤ, |p.pos t i| ≤ (C:ℤ)*t →
      |p.pos t i - i| ≤ (t:ℤ) + ((t/k:ℕ):ℤ) := by
  obtain ⟨R,hg⟩ := gaps
  filter_upwards [hg,small,eventually_ge_atTop R,eventually_ge_atTop (R*(3*k))]
    with t h hf ht hlarge
  obtain ⟨r,hr,hr',hd⟩ := h
  intro i he
  have hk' : 0 < 3*k := by omega
  have hrsmall := (Nat.le_div_iff_mul_le hk').mpr hlarge
  have hodd := (Nat.le_div_iff_mul_le hk').mpr ((mul_comm _ _).le.trans hd)
  have hrec := (p.record_window hr (hr'.trans ht) he).trans (Nat.add_le_add_left hodd _)
  have hfirst := p.first_jump hk' i hf (p.earlier_in_window le_rfl (by omega) he)
  have hmid := p.two_per_step le_rfl hr i
  have hall : 3*(t/(3*k)) ≤ t/k := third hk
  rw [abs_le] at hfirst hmid ⊢
  omega

/-- Every fixed origin eventually lies inside a window with slope three,
even when the initial run containing that origin was very long. -/
theorem eventually_inside (i : ℤ) :
    ∀ᶠ t : ℕ in atTop, |p.pos t i| ≤ (3:ℤ)*t := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (p.pos 1 i).natAbs] with t ht h
  have h' := p.two_per_step le_rfl ht i
  rw [abs_le] at h' ⊢
  omega

end Tracks

namespace IID
open MeasureTheory

theorem uniform_speed_of_gaps (C k : ℕ) (hk : 0 < k)
    (hg : ∀ᵐ ω ∂μ, SparseGaps (sample 0 ω) (C+4) (3*k))
    (hs : ∀ᵐ ω ∂μ, ShortRuns (sample 0 ω) (C+2) (3*k)) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ i : ℤ, |position ω t i| ≤ (C:ℤ)*t →
      |position ω t i - i| ≤ (t:ℤ) + ((t/k:ℕ):ℤ) := by
  filter_upwards [ae_position 0,hg,hs] with ω hp hg' hs'
  obtain ⟨p,he,_⟩ := hp
  rw [← he]
  exact p.uniform_speed hk hg' hs'

theorem first_crossing_of_short (C : ℕ)
    (hs : ∀ᵐ ω ∂μ, ShortRuns (sample 0 ω) C 1) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, ∀ i z : ℤ,
      |i| ≤ (C:ℤ)*t → i < z → i - t ≤ position ω 1 z := by
  filter_upwards [ae_position 0,hs] with ω hp hs'
  obtain ⟨p,he,_⟩ := hp
  rw [← he]
  exact p.first_crossing hs'
end IID


/-- In particular, each fixed label has upper asymptotic speed at most
one. This part of the speed estimate uses no assumption on the eventual
direction of motion. -/
theorem Tracks.speed_upper {w : ThresholdLine} (p : Tracks w.x)
    (gaps : ∀ C k, SparseGaps w C k) (small : ∀ C k, ShortRuns w C k)
    (i : ℤ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, |(p.pos t i:ℝ) - (i:ℝ)| / t ≤ 1+ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have hv := p.uniform_speed (C := 3) (k := n+1) (by omega) (gaps _ _) (small _ _)
  filter_upwards [hv,p.eventually_inside i,eventually_gt_atTop 0] with t ht hi ht'
  have hx := ht i (by exact_mod_cast hi)
  have hh : |(p.pos t i:ℝ) - (i:ℝ)| ≤ (t:ℝ) + ((t/(n+1):ℕ):ℝ) := by
    have hy := (Int.cast_le (R := ℝ)).mpr hx
    rwa [Int.cast_abs,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_natCast] at hy
  have hu : ((t/(n+1):ℕ):ℝ) ≤ (t:ℝ) / (n+1:ℕ) := Nat.cast_div_le
  rw [Nat.cast_add,Nat.cast_one] at hu
  rw [div_le_iff₀ (by positivity : (0:ℝ) < t),add_mul,one_mul]
  refine hh.trans (add_le_add_right (hu.trans ?_) _)
  have h := mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) t)
  rwa [div_mul_eq_mul_div,one_mul] at h

end PopStack
end
