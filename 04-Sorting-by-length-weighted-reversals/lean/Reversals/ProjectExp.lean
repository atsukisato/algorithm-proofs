module

public import Reversals.ProjectBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous counting over all sample sizes

At a fixed size, some partition detects many easy restrictions among
exceptional inputs. A count of products bounds the size of this event.
-/
@[expose] public section
namespace Reversals.Restriction
open Finset
open scoped Classical

theorem large_score {n m k : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (hk : 5*(n/m) ≤ 6*k) :
    3^(n/m) * 2^(n/1920) ≤ base m ^ k := by
  let b := n/m
  let u := m/64
  have hb : 1 ≤ b := Nat.div_pos hmn (by omega)
  have hm' : n ≤ 2*m*b := by
    have h1 := Nat.lt_mul_div_succ n (show 0 < m by omega)
    have h2 := Nat.mul_le_mul_left m (show b+1 ≤ 2*b by omega)
    calc
      n ≤ m*(b+1) := h1.le
      _ ≤ m*(2*b) := h2
      _ = _ := by ring
  have hu : n ≤ 128*(u*b+b) := by
    calc
      n ≤ 2*m*b := hm'
      _ ≤ 2*(64*u + 64)*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
        unfold u; omega))
      _ = _ := by ring
  have hu' : 30*(n/1920) ≤ 2*(u*b+b) := by omega
  have hexp : 48*b + (n/1920)*30 ≤ (2+u)*k*30 := by
    have hmul := Nat.mul_le_mul_left u hk
    change u * (5*b) ≤ u * (6*k) at hmul
    have hb' : 5*b ≤ 6*k := hk
    nlinarith [Nat.zero_le (u*b)]
  apply (Nat.pow_le_pow_iff_left (by decide : (30:ℕ) ≠ 0)).mp
  rw [mul_pow, ← pow_mul, ← pow_mul, base, ← pow_mul, ← pow_mul, ← mul_assoc]
  calc
    _ = (3^30)^b * 2^((n/1920)*30) := by rw [← pow_mul, mul_comm 30 b]
    _ ≤ (2^48)^b * 2^((n/1920)*30) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(48*b + (n/1920)*30) := by rw [pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- A first-moment conversion for a score bounded by b. -/
theorem many_large {D : Finset (List ℕ)} {b : ℕ} (hb : 0 < b) (f : List ℕ → ℕ)
    (hmax : ∀ x, f x ≤ b) (havg : 7*b*D.card ≤ 8*∑ x ∈ D, f x) :
    D.card ≤ 4 * (D.filter fun x => 5*b ≤ 6*f x).card := by
  have ht : 24 * (∑ x ∈ D, f x) ≤
      D.card*(20*b) + (D.filter fun x => 5*b ≤ 6*f x).card * (4*b) := by
    rw [← smul_eq_mul D.card, ← smul_eq_mul _ (4*b), ← sum_const, ← sum_const, sum_filter,
      ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    have := hmax x
    split <;> omega
  apply (mul_le_mul_iff_left₀ hb).mp
  nlinarith

theorem exceptional_tail (hc : Coding) {n m : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (exceptional n m).card * 2^(n/1920) ≤ 4 * (words (List.range n)).card := by
  let b := n/m
  let D := exceptional n m
  let W := words (List.range n)
  obtain ⟨z, hz, hw⟩ := witness hmn
  let A := chunk m z
  let f := score (List.range n) A b
  let E := D.filter fun x => 5*b ≤ 6*f x
  have hmax (x : List ℕ) : f x ≤ b := (card_filter_le _ _).trans_eq (card_range _)
  have hsize : D.card ≤ 4 * E.card :=
    many_large (Nat.div_pos hmn (by omega)) f hmax hw
  have hsub : E ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
  have hlen : ∀ i < b, (keep (A i) (List.range n)).length = m := by
    intro i hi
    obtain ⟨hs, he⟩ := mem_powersetCard.mp (chunk_mem hi hz)
    rw [keep_length _ List.nodup_range, List.toFinset_range, inter_eq_right.mpr hs]
    exact he
  have hnd := (mem_words.mp hz).symm.nodup List.nodup_range
  have hbound := moment_bound hc List.nodup_range hm A b hlen
    (fun _ _ hij _ => chunk_disjoint hnd m hij)
  have hk : 3^b * (E.card * 2^(n/1920)) ≤ 3^b * W.card := by
    calc
      _ = ∑ _x ∈ E, 3^b * 2^(n/1920) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ x ∈ E, base m ^ f x := sum_le_sum fun x hx =>
        large_score hm hmn (mem_filter.mp hx).2
      _ ≤ ∑ x ∈ W, base m ^ f x := sum_le_sum_of_subset hsub
      _ ≤ _ := hbound
  calc
    _ ≤ 4 * E.card * 2^(n/1920) := Nat.mul_le_mul_right _ hsize
    _ = 4 * (E.card * 2^(n/1920)) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ ((mul_le_mul_iff_right₀ (by positivity : 0 < (3:ℕ)^b)).mp hk)

/-- A single set of typical words, chosen before the exponent or a path. -/
noncomputable def typical (n : ℕ) : Finset (List ℕ) :=
  words (List.range n) \ (Icc 2 n).biUnion (exceptional n)

theorem typical_tail (hc : Coding) (n : ℕ) :
    (words (List.range n) \ typical n).card * 2^(n/1920) ≤
      4*n*(words (List.range n)).card := by
  have hsub : words (List.range n) \ typical n ⊆ (Icc 2 n).biUnion (exceptional n) := by
    intro x hx
    obtain ⟨hx, hh⟩ := mem_sdiff.mp hx
    by_contra h
    exact hh (mem_sdiff.mpr ⟨hx, h⟩)
  calc
    _ ≤ (∑ m ∈ Icc 2 n, (exceptional n m).card) * 2^(n/1920) :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _m ∈ Icc 2 n, 4 * (words (List.range n)).card := by
      rw [sum_mul]
      exact sum_le_sum fun m hm => exceptional_tail hc (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
    _ ≤ n*(4*(words (List.range n)).card) := by
      rw [sum_const, smul_eq_mul, Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem absorb_linear {k : ℕ} (hk : 32 ≤ k) : 15360*(k+1) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    omega

theorem typical_tail_large (hc : Coding) {n : ℕ} (hn : 122880 ≤ n) :
    (words (List.range n) \ typical n).card * 2^(n/3840) ≤ (words (List.range n)).card := by
  let k := n/3840
  have h : 4*n ≤ 2^k := by
    have hk : 32 ≤ k := by unfold k; omega
    exact le_trans (by unfold k; omega) (absorb_linear hk)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℕ)^k)).mp
  calc
    _ = (words (List.range n) \ typical n).card * 2^(k+k) := by rw [mul_assoc, pow_add]
    _ ≤ (words (List.range n) \ typical n).card * 2^(n/1920) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
    _ ≤ _ := (typical_tail hc n).trans ((Nat.mul_le_mul_right _ h).trans_eq (mul_comm _ _))

end Reversals.Restriction
end
