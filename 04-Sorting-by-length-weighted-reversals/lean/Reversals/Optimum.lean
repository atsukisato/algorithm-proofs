module

public import Reversals.ProjectDefs
import Reversals.UpperMoves

/-! # The minimum, maximum and uniform mean

The minimum ranges over all legal paths. It is attained because every
move costs at least one, there is a sorting path, and only finitely many
lists of move lengths have cost at most the cost of this path.
-/

@[expose] public section
noncomputable section
namespace Reversals
open Finset

def optimal (a : ℝ) (n : ℕ) (x : List ℕ) :=
  sInf {v : ℝ | ∃ ls, Path x (List.range n) ls ∧ cost a ls = v}

def worst (a : ℝ) (n : ℕ) :=
  sSup {v : ℝ | ∃ x ∈ words (List.range n), optimal a n x = v}

def mean (a : ℝ) (n : ℕ) :=
  (∑ x ∈ words (List.range n), optimal a n x) / (words (List.range n)).card

theorem mem_words_iff_perm {x y : List ℕ} : x ∈ words y ↔ x.Perm y :=
  List.mem_toFinset.trans List.mem_permutations

theorem words_nonempty (y : List ℕ) : (words y).Nonempty :=
  ⟨y, mem_words_iff_perm.mpr (.refl _)⟩

theorem words_card_pos (y : List ℕ) : 0 < ((words y).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (words_nonempty y))

namespace Opt

/-- Lists of at most k lengths, all bounded by n. -/
private def lengths (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => insert [] (((range (n+1)) ×ˢ lengths n k).image (fun p => p.1 :: p.2))

private theorem lengths_mem {n k : ℕ} {ls : List ℕ} (hk : ls.length ≤ k)
    (hn : ∀ l ∈ ls, l ≤ n) : ls ∈ lengths n k := by
  induction k generalizing ls with
  | zero => simp_all [lengths]
  | succ k ih =>
    rw [lengths, mem_insert]
    cases ls with
    | nil => exact Or.inl rfl
    | cons l ls =>
      have hl := hn l List.mem_cons_self
      refine Or.inr (mem_image.mpr ⟨(l,ls), mem_product.mpr ⟨mem_range.mpr ?_, ?_⟩, rfl⟩)
      · exact Nat.lt_add_one_of_le hl
      · exact ih (Nat.le_of_succ_le_succ hk) (fun i hi => hn i (List.mem_cons_of_mem _ hi))

theorem path_lengths {x y ls : List ℕ} (p : Path x y ls) :
    x.length = y.length ∧ ∀ l ∈ ls, 2 ≤ l ∧ l ≤ y.length := by
  induction p with
  | nil => simp
  | cons u v w hv _ ih =>
    obtain ⟨he, hall⟩ := ih
    simp only [List.length_append, List.length_reverse] at he ⊢
    refine ⟨he, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨hv, by omega⟩
    · exact hall l hl

theorem length_le_cost {x y ls : List ℕ} {a : ℝ} (ha : 0 ≤ a) (p : Path x y ls) :
    (ls.length : ℝ) ≤ cost a ls := by
  induction p with
  | nil => change ((0 : ℕ):ℝ) ≤ 0; simp
  | @cons u v w y ls hv _ ih =>
    have h : 1 ≤ (v.length : ℝ) := by exact_mod_cast (show 1 ≤ v.length by omega)
    rw [List.length_cons, Nat.cast_succ, add_comm,
      show cost a (v.length :: ls) = (v.length:ℝ)^a + cost a ls by rfl]
    exact add_le_add (Real.one_le_rpow h ha) ih

theorem attained {a : ℝ} (ha : 0 ≤ a) {n : ℕ} {x : List ℕ}
    (hx : x ∈ words (List.range n)) :
    ∃ l, Path x (List.range n) l ∧ ∀ ls, Path x (List.range n) ls → cost a l ≤ cost a ls := by
  classical
  obtain ⟨l₀, p₀, _⟩ := UB.adjacent (a := a) (mem_words_iff_perm.mp hx)
  obtain ⟨k, hk⟩ := exists_nat_gt (cost a l₀)
  let candidates := (lengths n k).filter (Path x (List.range n))
  have hit {l : List ℕ} (p : Path x (List.range n) l) (hc : cost a l ≤ cost a l₀) :
      l ∈ candidates := by
    refine mem_filter.mpr ⟨lengths_mem ?_ ?_, p⟩
    · exact_mod_cast ((length_le_cost ha p).trans hc).trans hk.le
    · intro i hi
      simpa using ((path_lengths p).2 i hi).2
  have h₀ := hit p₀ le_rfl
  obtain ⟨l, hl, hmin⟩ := candidates.exists_min_image (cost a) ⟨l₀,h₀⟩
  refine ⟨l, (mem_filter.mp hl).2, fun ls p => ?_⟩
  rcases le_total (cost a ls) (cost a l₀) with h | h
  · exact hmin ls (hit p h)
  · exact (hmin l₀ h₀).trans h

end Opt

theorem optimal_spec {a : ℝ} (ha : 0 ≤ a) {n : ℕ} {x : List ℕ}
    (hx : x ∈ words (List.range n)) :
    IsLeast {v : ℝ | ∃ ls, Path x (List.range n) ls ∧ cost a ls = v} (optimal a n x) := by
  obtain ⟨l, hl, hmin⟩ := Opt.attained ha hx
  have h : IsLeast {v : ℝ | ∃ ls, Path x (List.range n) ls ∧ cost a ls = v} (cost a l) := by
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro _ ⟨ls,p,rfl⟩
    exact hmin ls p
  rw [optimal, h.csInf_eq]
  exact h

theorem worst_spec (a : ℝ) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ x ∈ words (List.range n), optimal a n x = v} (worst a n) := by
  obtain ⟨x, hx, hmax⟩ := (words (List.range n)).exists_max_image
    (optimal a n) (words_nonempty _)
  have h : IsGreatest {v : ℝ | ∃ y ∈ words (List.range n), optimal a n y = v} (optimal a n x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy
  rw [worst, h.csSup_eq]
  exact h

theorem mean_le_worst (a : ℝ) (n : ℕ) : mean a n ≤ worst a n := by
  rw [mean, div_le_iff₀ (words_card_pos _), mul_comm, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x hx => (worst_spec a n).2 ⟨x, hx, rfl⟩

theorem optimal_paths {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∃ ls : List ℕ → List ℕ, ∀ x ∈ words (List.range n),
      Path x (List.range n) (ls x) ∧ cost a (ls x) = optimal a n x := by
  classical
  have h : ∀ x, ∃ l, x ∈ words (List.range n) →
      Path x (List.range n) l ∧ cost a l = optimal a n x := by
    intro x
    by_cases hx : x ∈ words (List.range n)
    · obtain ⟨l,hp,he⟩ := (optimal_spec ha hx).1
      exact ⟨l, fun _ => ⟨hp,he⟩⟩
    · exact ⟨[], fun hf => (hx hf).elim⟩
  exact Classical.axiomOfChoice h

end Reversals
end
end
