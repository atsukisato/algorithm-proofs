module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-scale argument with fourth moments. Normalize all signed
imbalances and cut errors by √N, and each anchor count by its mean. -/
@[expose] public section
namespace PopStack

structure Cut where
  fine : ℝ
  wide : ℝ
  nearCount : ℝ
  farCount : ℝ
  distance : ℝ
  strip : ℝ
  slack : ℝ

def Cut.Control (c : Cut) : Prop :=
  0 ≤ c.distance ∧ 0 ≤ c.strip ∧ 0 ≤ c.slack ∧
  (0 < c.nearCount → |c.wide| ≤ c.distance + 2 * c.slack) ∧
  (0 < c.farCount → |c.fine - c.wide| ≤ c.strip + 4 * c.slack)

def Cut.cost (c : Cut) : ℝ := c.distance + c.strip + 6 * c.slack
def Cut.missing (c : Cut) : ℝ :=
  max 0 (1 - c.nearCount) + max 0 (1 - c.farCount)
def Cut.excess (c : Cut) : ℝ :=
  max 0 (c.nearCount - 1) + max 0 (c.farCount - 1)

theorem Cut.bound {c : Cut} (hc : c.Control) (hm : c.missing < 1) :
    |c.fine| ≤ c.cost := by
  obtain ⟨_, _, _, hn, hf⟩ := hc
  unfold missing at hm
  have np : 0 < c.nearCount := by
    linarith [le_max_right (0:ℝ) (1-c.nearCount), le_max_left (0:ℝ) (1-c.farCount)]
  have fp : 0 < c.farCount := by
    linarith [le_max_left (0:ℝ) (1-c.nearCount), le_max_right (0:ℝ) (1-c.farCount)]
  have h := abs_add_le (c.fine - c.wide) c.wide
  rw [sub_add_cancel] at h
  unfold cost
  linarith [hn np, hf fp]

theorem Cut.identity (c : Cut) :
    c.missing = c.excess + (2 - (c.nearCount + c.farCount)) := by
  have h (z : ℝ) : max 0 (1-z) = max 0 (z-1) + (1-z) := by
    by_cases hz : z ≤ 1
    · rw [max_eq_right (by linarith : 0 ≤ 1-z), max_eq_left (by linarith : z-1 ≤ 0)]
      ring
    · rw [max_eq_left (by linarith : 1-z ≤ 0), max_eq_right (by linarith : 0 ≤ z-1)]
      ring
  unfold missing excess
  rw [h, h c.farCount]
  ring

structure Window where
  initial : ℝ
  finalImbalance : ℝ
  cuts : Fin 4 → Cut
  exceptional : ℝ

def Window.Valid (w : Window) : Prop :=
  0 ≤ w.exceptional ∧
  (w.initial - w.finalImbalance = ∑ i, (w.cuts i).fine) ∧
  (w.exceptional < 1 → ∀ i, (w.cuts i).Control) ∧
  (∀ i, 0 ≤ (w.cuts i).cost)

def Window.cost (w : Window) : ℝ :=
  |w.finalImbalance| + ∑ i, (w.cuts i).cost
def Window.missing (w : Window) : ℝ :=
  w.exceptional + ∑ i, (w.cuts i).missing
def Window.loss (w : Window) : ℝ :=
  w.cost + w.exceptional + ∑ i, (w.cuts i).excess
def Window.mass (w : Window) : ℝ :=
  ∑ i, ((w.cuts i).nearCount + (w.cuts i).farCount)

theorem Window.identity (w : Window) :
    w.cost + w.missing = w.loss + (8 - w.mass) := by
  unfold missing loss mass
  simp_rw [Cut.identity, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Finset.sum_add_distrib]
  ring

theorem Window.balance {w : Window} (hw : w.Valid) (h : w.missing < 1) :
    |w.initial| ≤ w.cost := by
  obtain ⟨hn, he, hc, _⟩ := hw
  have hp (i : Fin 4) : 0 ≤ (w.cuts i).missing :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  unfold missing at h
  have hg : w.exceptional < 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)]
  have hcut (i : Fin 4) : |(w.cuts i).fine| ≤ (w.cuts i).cost := by
    apply Cut.bound (hc hg i)
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => (w.cuts j).missing) (fun j _ => hp j) (Finset.mem_univ i)
    linarith
  rw [sub_eq_iff_eq_add'.mp he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hcut i))))

private theorem quartic (z b : ℝ) (hb : 0 ≤ b) (h : b < 1 → |z| ≤ b) :
    16 * z^2 ≤ z^4 + 64 * b := by
  by_cases ht : b < 1
  · have hz := h ht
    have ha : z ^ 2 ≤ b ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) hz 2
    nlinarith [mul_nonneg hb (sub_nonneg.mpr ht.le), sq_nonneg (z^2)]
  · nlinarith [sq_nonneg (z^2 - 8)]

theorem Window.quartic {w : Window} (hw : w.Valid) :
    16 * w.initial^2 ≤ w.initial^4 + 64 * (w.loss + (8 - w.mass)) := by
  rw [← w.identity]
  have h₁ : 0 ≤ w.cost :=
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hw.2.2.2 i)
  have h₂ : 0 ≤ w.missing := add_nonneg hw.1 (Finset.sum_nonneg fun _ _ =>
    add_nonneg (le_max_left _ _) (le_max_left _ _))
  apply PopStack.quartic _ _ (add_nonneg h₁ h₂)
  intro h
  exact (balance hw (by linarith)).trans (le_add_of_nonneg_right h₂)

/-- A positive lower bound on expected loss for any finite partition
into possible window data. No independence of anchors is used. -/
theorem fluctuation_bound {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (w : Ω → Window)
    (hp : ∀ i, 0 ≤ p i) (hone : ∑ i, p i = 1)
    (hv : ∀ i, (w i).Valid)
    (h₂ : 1 / 2 ≤ ∑ i, p i * (w i).initial^2)
    (h₄ : ∑ i, p i * (w i).initial^4 ≤ 3)
    (hm : ∑ i, p i * (w i).mass = 8) :
    5 / 64 ≤ ∑ i, p i * (w i).loss := by
  have hh : ∀ i, 16 * (p i * (w i).initial^2) ≤
      (p i * (w i).initial^4) + 64 * (p i * (w i).loss + (8 * p i - p i * (w i).mass)) := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (Window.quartic (hv i)) (hp i)]
  have hh' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hone, hm] at hh'
  linarith

end PopStack
