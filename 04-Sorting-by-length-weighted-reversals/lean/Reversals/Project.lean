module

public import Reversals.ProjectMoment
public import Reversals.ProjectOrder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging logarithmic cost over restrictions

A move restricts to a single move or disappears. The uniformity of the
relative order gives a lower bound per sample. The two factorial moments
give an upper bound per input, summed across the very same sample space.
-/
@[expose] public section
namespace Reversals
open Finset

namespace Restriction

theorem path_perm {x y ls : List ℕ} (hp : Path x y ls) : x.Perm y := by
  induction hp with
  | nil => exact .refl _
  | cons u v w _ _ ih =>
    exact (((List.reverse_perm v).symm.append_left u).append_right w).trans ih

/-- Omit the reversal when its restriction has fewer than two symbols. -/
def record (k : ℕ) (tail : List ℕ) : List ℕ :=
  if 2 ≤ k then k :: tail else tail

noncomputable def expense (ls : List ℕ) : ℝ := ((ls.map Nat.log2).sum : ℕ)

theorem expense_record (k : ℕ) (tail : List ℕ) :
    expense (record k tail) = k.log2 + expense tail := by
  by_cases h : 2 ≤ k
  · simp [expense, record, h]
  · have hk : k.log2 = 0 := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
    simp [record, h, hk]

theorem restrict_move (u v w : List ℕ) {y ls : List ℕ} (s : Finset ℕ)
    (hh : Path (keep s (u ++ v.reverse ++ w)) (keep s y) ls) :
    Path (keep s (u ++ v ++ w)) (keep s y) (record (keep s v).length ls) := by
  simp only [keep, List.filter_append, List.filter_reverse] at hh ⊢
  unfold record
  split
  · exact Path.cons _ _ _ ‹_› hh
  · have short (z : List ℕ) (hz : ¬ 2 ≤ z.length) : z.reverse = z := by
      cases z with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => rfl
        | cons b t => simp at hz
    rw [short _ ‹_›] at hh
    exact hh

theorem path_samples {C : ℝ} (hC : 0 ≤ C) (hL : LogBound C)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {x y ls : List ℕ}
    (hp : Path x y ls) (hy : y.Perm (List.range n)) :
    ∃ p : Finset ℕ → List ℕ, (∀ s, Path (keep s x) (keep s y) (p s)) ∧
      (∑ s ∈ (range n).powersetCard m, expense (p s)) ≤ ((range n).powersetCard m).card *
        (ls.map fun (l : ℕ) => ψ (2*C) ((m:ℝ)/n*l)).sum := by
  induction hp with
  | nil x => exact ⟨fun _ => [], fun s => .nil _, by simp [expense]⟩
  | @cons u v w y ls hv ht ih =>
    obtain ⟨p, ph, pu⟩ := ih hy
    refine ⟨fun s => record (keep s v).length (p s),
      fun s => restrict_move u v w s (ph s), ?_⟩
    have hperm := (path_perm (Path.cons u v w hv ht)).trans hy
    have hnd := hperm.symm.nodup List.nodup_range
    have hvn : v.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    have hvs : v.toFinset ⊆ range n := by
      intro a ha
      rw [mem_range, ← List.mem_range, ← hperm.mem_iff]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp ha))
    have hvl := List.toFinset_card_of_nodup hvn
    have hcost := sample_cost hC hL hvs (by omega) hm hmn
    rw [hvl] at hcost
    simp only [expense_record, keep_length _ hvn, sum_add_distrib, List.map_cons,
      List.sum_cons, mul_add]
    exact add_le_add hcost pu

theorem fixed_sample {c : ℝ} (hc : 0 ≤ c) (hh : HardHalf c)
    {n m : ℕ} (hm : 2 ≤ m) {s : Finset ℕ} (hs : s ∈ (range n).powersetCard m)
    (p : List ℕ → List ℕ)
    (hp : ∀ x ∈ words (List.range n), Path (keep s x) (keep s (List.range n)) (p x)) :
    c / 2 * m * (m.log2 : ℝ) * (words (List.range n)).card ≤
      ∑ x ∈ words (List.range n), expense (p x) := by
  obtain ⟨hsn, hsm⟩ := mem_powersetCard.mp hs
  have hlen : (keep s (List.range n)).length = m := by
    rw [keep_length _ List.nodup_range, List.toFinset_range, inter_eq_right.mpr hsn, hsm]
  obtain ⟨g, hg, hfrac, hglo⟩ := hh m hm _ (List.nodup_range.filter _) hlen
  let F := words (List.range n)
  let G := F.filter fun x => keep s x ∈ g
  have hf : (F.card : ℝ) ≤ 2 * G.card := by
    exact_mod_cast fraction_half List.nodup_range g hg hfrac
  calc
    _ ≤ c / 2 * m * (m.log2 : ℝ) * (2 * G.card) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ∑ _x ∈ G, c * m * (m.log2 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ G, expense (p x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx, hxg⟩ := mem_filter.mp hx
      exact hglo _ hxg _ (hp _ hx)
    _ ≤ ∑ x ∈ F, expense (p x) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)

end Restriction
open Restriction

/-- For arbitrary sorting paths, the mean aggregate charge at sample size
$m$ dominates the logarithmic cost of a random word of size $m$. -/
theorem projection {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hh : HardHalf c)
    (hL : LogBound C) {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (paths : List ℕ → List ℕ)
    (hp : ∀ π ∈ words (List.range n), Path π (List.range n) (paths π)) :
    c / 2 * m * (m.log2 : ℝ) * (words (List.range n)).card ≤
      ∑ π ∈ words (List.range n), ((paths π).map fun (l : ℕ) => ψ (2*C) ((m:ℝ)/n*l)).sum := by
  let F := words (List.range n)
  let T := (range n).powersetCard m
  let f := fun x => ((paths x).map fun (l : ℕ) => ψ (2*C) ((m:ℝ)/n*l)).sum
  have hT : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    (powersetCard_nonempty.mpr (by simpa)))
  have h : ∀ x, ∃ p : Finset ℕ → List ℕ, x ∈ F →
      (∀ s, Path (keep s x) (keep s (List.range n)) (p s)) ∧
      (∑ s ∈ T, expense (p s)) ≤ T.card * f x := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨p, hpp⟩ := path_samples hC hL hm hmn (hp x hx) (.refl _)
      exact ⟨p, fun _ => hpp⟩
    · exact ⟨fun _ => [], fun hh' => (hx hh').elim⟩
  choose p hpp using h
  apply (mul_le_mul_iff_right₀ hT).mp
  calc
    _ = ∑ _s ∈ T, c / 2 * m * (m.log2 : ℝ) * F.card := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ T, ∑ x ∈ F, expense (p x s) := by
      refine sum_le_sum fun s hs => fixed_sample hc hh hm hs (fun x => p x s) ?_
      exact fun x hx => (hpp _ hx).1 s
    _ = ∑ x ∈ F, ∑ s ∈ T, expense (p x s) := sum_comm
    _ ≤ ∑ x ∈ F, T.card * f x := sum_le_sum fun x hx => (hpp _ hx).2
    _ = T.card * (∑ x ∈ F, f x) := (mul_sum _ _ _).symm

end Reversals
end
