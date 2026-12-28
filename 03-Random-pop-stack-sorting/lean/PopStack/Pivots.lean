module

public import PopStack.Holes
public import PopStack.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A criterion involving only pivots

At row r, the number of jumps by two is twice the number of pivots.
We combine the local parity bound with an unconditional average
estimate on holes. The selected row can depend on the input length.
-/

@[expose] public section
namespace PopStack

open Filter Finset

noncomputable def pivotTotal (n r : ℕ) : ℕ :=
  ∑ π : Perms n, (pivotCuts (desc (row (input π) r)) (cuts n)).card

def SparsePivots : Prop :=
  ∀ c : ℕ, 0 < c → ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    c * pivotTotal n r ≤ Fintype.card (Perms n) * n

private theorem some_row (n R b c : ℕ) (hb : 2 ≤ b) (hr : 2*R ≤ b)
    (hc : 60*c ≤ b) (hn : b^4 ≤ n) :
    ∃ r ∈ Ico R (b^3), 3*c * (∑ π : Perms n, Holes.holes π r) ≤ Fintype.card (Perms n) * n := by
  have h₀ : 2*R ≤ b^3 := hr.trans (Nat.le_self_pow (by decide) b)
  have h₁ : R < b^3 := by
    have h := Nat.le_self_pow (show 3 ≠ 0 by decide) b
    omega
  let F := fun r => ∑ π : Perms n, Holes.holes π r
  let K := Fintype.card (Perms n)
  have ub : ∑ r ∈ Ico R (b^3), F r ≤ 10 * b^2 * n * K := by
    apply le_trans _ (Holes.average_holes n b hb hn)
    conv => rhs; rw [sum_comm]
    exact sum_le_sum_of_subset (f := F) (fun r hr' => mem_range.mpr (mem_Ico.mp hr').2)
  by_contra bad
  have strict : ∑ _r ∈ Ico R (b^3), K*n < ∑ r ∈ Ico R (b^3), 3*c * F r :=
    sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr h₁)
      (fun r hr' => lt_of_not_ge fun e => bad ⟨r, hr', e⟩)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.card_Ico, ← mul_sum] at strict
  have hc' := Nat.mul_le_mul_right (b^2*n*K) hc
  have h₃ : b^3 ≤ 2*(b^3-R) := by omega
  have h₄ := Nat.mul_le_mul_right (K*n) h₃
  linarith only [strict, Nat.mul_le_mul_left (3*c) ub, hc', h₄]

/-- Sparsity of pivots alone implies sparsity of the full local score. -/
theorem sparse_of_pivots (h : SparsePivots) : SparseScores localCount := by
  intro c hc
  obtain ⟨r₀, h₀⟩ := eventually_atTop.1 (h (3*c) (by omega))
  let R := r₀+1
  let b := 60*c + 2*R
  have he : ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc R (b^3),
      3*c * pivotTotal n r ≤ Fintype.card (Perms n) * n := by
    apply (eventually_all_finset _).2
    intro i hi
    have hi' := (mem_Icc.mp hi).1
    exact h₀ i (by dsimp [R] at hi'; omega)
  refine ⟨b^3, ?_⟩
  filter_upwards [he, eventually_ge_atTop (b^4)] with n hn hn'
  obtain ⟨r, hr, cost⟩ := some_row n R b c (by dsimp [b]; omega) (by dsimp [b]; omega)
    (by dsimp [b]; omega) hn'
  obtain ⟨lo, up⟩ := mem_Ico.mp hr
  have p := hn r (mem_Icc.mpr ⟨lo, up.le⟩)
  have q := hn (r+1) (mem_Icc.mpr ⟨by omega, up⟩)
  refine ⟨r, by dsimp [R] at lo; omega, up.le, ?_⟩
  have eq : (∑ π : Perms n, localCount π r) = pivotTotal n r + pivotTotal n (r+1) +
      (∑ π : Perms n, Holes.holes π r) := by
    simp only [localCount, sum_add_distrib, pivotTotal, Holes.holes]
  rw [eq]
  linarith only [cost, p, q]

end PopStack
end
