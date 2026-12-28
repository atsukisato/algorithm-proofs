module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Two exceptional events for the first pass

An exchange of two entries gives the sampling-without-replacement upper
bound for missing high ranks. Independently, omitting disjoint pairs of
comparisons bounds the chance that a specified window has no ascent.
Both results are exact finite cardinality inequalities.
-/

@[expose] public section
namespace PopStack

open Finset
open scoped Classical

variable {n : ℕ}

/-- None of the first `k` positions carries one of the largest `m` ranks. -/
def PrefixMiss (m k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val < k → (π i).val < n - m

/-- Strict descent throughout the interval of positions `[a, a+k)`. -/
def NoAscent (a k : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, a ≤ i.val → i < j → j.val < a + k → π j < π i

private theorem prefix_step (m k : ℕ) (hk : k < n) :
    n * (univ.filter (PrefixMiss (n := n) m (k+1))).card ≤
      (n-m) * (univ.filter (PrefixMiss (n := n) m k)).card := by
  let x : Fin n := ⟨k, hk⟩
  let P := {π : Equiv.Perm (Fin n) // PrefixMiss m (k+1) π}
  let Q := {π : Equiv.Perm (Fin n) // PrefixMiss m k π}
  let f : Fin n × P → Fin (n-m) × Q := fun c =>
    (⟨(c.2.val x).val, c.2.property x (by dsimp [x]; omega)⟩,
      ⟨(Equiv.swap x c.1).trans c.2.val, by
        intro i hi
        apply c.2.property
        rw [Equiv.swap_apply_def]
        have hix : i ≠ x := by intro h; subst i; exact (Nat.lt_irrefl k) hi
        rw [ite_eq_right hix]
        split <;> (try dsimp [x]) <;> omega⟩)
  have hinj : Function.Injective f := by
    intro a b he
    have hx : a.2.val x = b.2.val x :=
      Fin.ext (congrArg (fun c => c.1.val) he)
    have hπ : (Equiv.swap x a.1).trans a.2.val = (Equiv.swap x b.1).trans b.2.val :=
      congrArg (fun c => c.2.val) he
    have hj : a.1 = b.1 := by
      apply ((Equiv.swap x a.1).trans a.2.val).injective
      conv => rhs; rw [hπ]
      simp only [Equiv.trans_apply, Equiv.swap_apply_right, hx]
    apply Prod.ext hj
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rw [hj] at hπ
    simpa only [Equiv.trans_apply, Equiv.swap_apply_self] using
      DFunLike.congr_fun hπ (Equiv.swap x b.1 i)
  simpa only [P, Q, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype] using
    Fintype.card_le_of_injective f hinj

/-- The probability that a prefix misses the top ranks is at most
`((n-m)/n)^k`. The statement is cross-multiplied to include empty inputs. -/
theorem prefix_miss_bound (m k : ℕ) (hk : k ≤ n) :
    n^k * (univ.filter (PrefixMiss (n := n) m k)).card ≤
      (n-m)^k * Fintype.card (Equiv.Perm (Fin n)) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_zero, Nat.one_mul, Nat.one_mul, ← card_univ]
    exact card_filter_le _ _
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    refine (Nat.mul_le_mul_left _ (prefix_step m k hk)).trans ?_
    rw [Nat.mul_left_comm, Nat.mul_right_comm ((n-m)^k), Nat.mul_comm _ (n-m)]
    exact Nat.mul_le_mul_left _ (ih (by omega))

private theorem ascent_step (a k : ℕ) (hk : a + k + 2 ≤ n) :
    2 * (univ.filter (NoAscent (n := n) a (k+2))).card ≤
      (univ.filter (NoAscent (n := n) a k)).card := by
  let x : Fin n := ⟨a + k, by omega⟩
  let y : Fin n := ⟨a + k + 1, by omega⟩
  let P := {π : Equiv.Perm (Fin n) // NoAscent a (k+2) π}
  let Q := {π : Equiv.Perm (Fin n) // NoAscent a k π}
  let act : Bool → Equiv.Perm (Fin n) := fun b =>
    if b then Equiv.swap x y else Equiv.refl _
  have hfix (b : Bool) (i : Fin n) (hi : i.val < a + k) : act b i = i := by
    have h₁ : i ≠ x := by intro h; subst i; dsimp [x] at hi; omega
    have h₂ : i ≠ y := by intro h; subst i; dsimp [y] at hi; omega
    cases b <;> simp [act, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  let f : Bool × P → Q := fun c =>
    ⟨(act c.1).trans c.2.val, by
      intro i j hi hij hj
      simp only [Equiv.trans_apply, hfix _ _ hj, hfix _ _ (lt_trans hij hj)]
      exact c.2.property i j hi hij (by omega)⟩
  have hbit (c : Bool × P) : (f c).val x < (f c).val y ↔ c.1 = true := by
    have hx : c.2.val y < c.2.val x :=
      c.2.property x y (by dsimp [x]; omega) (by change a+k < a+k+1; omega)
        (by dsimp [y]; omega)
    dsimp only [f, Equiv.trans_apply]
    cases c.1
    · simp [act, hx.not_gt]
    · simp [act, hx]
  have hinj : Function.Injective f := by
    intro u v he
    have h₁ : u.1 = v.1 := by
      have h := hbit u
      rw [he, hbit] at h
      exact Bool.eq_iff_iff.mpr h.symm
    apply Prod.ext h₁
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h : (act u.1).trans u.2.val = (act v.1).trans v.2.val := congrArg Subtype.val he
    rw [h₁] at h
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
      DFunLike.congr_fun h ((act v.1).symm i)
  simpa only [P, Q, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype] using
    Fintype.card_le_of_injective f hinj

/-- A decreasing interval of length `k` has probability at most `2^(-⌊k/2⌋)`. -/
theorem no_ascent_bound (a k : ℕ) (hk : a + k ≤ n) :
    2^(k/2) * (univ.filter (NoAscent (n := n) a k)).card ≤
      Fintype.card (Equiv.Perm (Fin n)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 =>
      rw [show _ / 2 = (0:ℕ) by decide, Nat.pow_zero, Nat.one_mul, ← card_univ]
      exact card_filter_le _ _
    | k+2 =>
      rw [show (k+2)/2 = k/2 + 1 by omega, Nat.pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (ascent_step a k (by omega : a + k + 2 ≤ n))).trans
        (ih k (by omega) (by omega))

end PopStack
end
