module

public import PopStack.RecordsFinite
public import PopStack.Exceptions
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Median flow on a uniform finite permutation

A cut with no descent in either of two successive rows is a hole.
We bound the time average of their number by an elementary second
moment estimate on the initial median walk.
-/

@[expose] public section
namespace PopStack
namespace Holes

open Finset
open scoped Classical

variable {n : ℕ}

private theorem height_jump (xs : List ℕ) (q i : ℕ) :
    height xs q i ≤ height xs q (i+1) ∧ height xs q (i+1) ≤ height xs q i + 1 := by
  by_cases h : i < xs.length
  · unfold height
    rw [List.take_succ_eq_append_getElem h, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    split <;> omega
  · unfold height
    rw [List.take_of_length_le (by omega : xs.length ≤ i), List.take_of_length_le (by omega)]
    omega

private theorem height_lip (xs : List ℕ) (q i j : ℕ) (h : i ≤ j) :
    height xs q i ≤ height xs q j ∧ height xs q j + i ≤ height xs q i + j := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih =>
    have aux := height_jump xs q j
    omega

private theorem height_tail (u v : List ℕ) (q i : ℕ) (h : u.length ≤ i) :
    height (u ++ v) q i = u.countP (fun x => decide (x ≤ q)) + height v q (i - u.length) := by
  simp only [height, List.take_append, List.take_of_length_le h, List.countP_append]

private theorem height_boundary_scan (a : ℕ) (z xs : List ℕ) (q i : ℕ)
    (hs : (a :: z).Pairwise (· < ·)) (hn : ¬desc (z.reverse ++ a :: xs) i) :
    height (scan a z xs) q (i+1) = height (z.reverse ++ a :: xs) q (i+1) := by
  induction xs generalizing a z i with
  | cons b xs ih =>
    rw [scan]
    split
    next hb =>
      have hs' : (b :: a :: z).Pairwise (· < ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hz
        · exact hb
        · exact hb.trans ((List.pairwise_cons.mp hs).1 _ hz)
      simpa using ih b (a :: z) i hs' (by simpa using hn)
    next =>
      have eq : z.reverse ++ a :: b :: xs = (a :: z).reverse ++ b :: xs := by simp
      rw [eq] at hn ⊢
      rcases lt_trichotomy i z.length with hi | hi | hi
      · exfalso
        apply hn
        have h₁ : i < (a :: z).reverse.length := by simp; omega
        have h₂ : i+1 < (a :: z).reverse.length := by simp; omega
        have hp : (a :: z).reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hs
        unfold desc
        rw [Int.toNat_natCast, List.getElem?_append_left h₁, List.getElem?_append_left h₂,
            List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
        exact ⟨by omega, _, _, rfl, rfl, List.pairwise_iff_getElem.mp hp _ _ h₁ h₂ (by omega)⟩
      · subst i
        rw [height_tail _ _ _ _ (by simp), height_tail _ _ _ _ (by simp)]
        simp [height, List.countP_cons]
      · unfold desc at hn
        simp only [Int.toNat_natCast] at hn
        rw [List.getElem?_append_right (by simp; omega),
            List.getElem?_append_right (by simp; omega), List.length_reverse] at hn
        let j := i - (a :: z).length
        have eq' : i + 1 - (a :: z).length = j + 1 := by dsimp [j]; simp; omega
        rw [eq'] at hn
        have h : ¬ desc (b :: xs) j := by
          unfold desc
          simp only [Int.toNat_natCast]
          exact fun e => hn ⟨by omega, e.2⟩
        have ih' := ih b [] j (by simp) (by simpa using h)
        rw [height_tail _ _ _ _ (by simp; omega), height_tail _ _ _ _ (by simp; omega),
            List.length_reverse, List.countP_reverse, eq', ih']
        simp
  | nil =>
    rw [scan]
    have eq : z.reverse ++ [a] = (a :: z).reverse := by simp
    rw [eq] at hn ⊢
    by_cases hi : z.length ≤ i
    · simp only [height, List.take_of_length_le (by simp; omega : (a :: z).length ≤ i + 1),
        List.take_of_length_le (by simp; omega : (a :: z).reverse.length ≤ i + 1),
        List.countP_reverse]
    · exfalso
      apply hn
      have h₁ : i < (a :: z).reverse.length := by simp; omega
      have h₂ : i+1 < (a :: z).reverse.length := by simp; omega
      have hp : (a :: z).reverse.Pairwise (fun a b => b < a) := List.pairwise_reverse.mpr hs
      unfold desc
      rw [Int.toNat_natCast, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
      exact ⟨by omega, _, _, rfl, rfl, List.pairwise_iff_getElem.mp hp _ _ h₁ h₂ (by omega)⟩

theorem height_boundary (xs : List ℕ) (q i : ℕ) (hn : ¬desc xs i) :
    height (pop xs) q (i+1) = height xs q (i+1) := by
  cases xs with
  | nil => rfl
  | cons a xs => simpa [pop] using height_boundary_scan a [] xs q i (by simp) (by simpa using hn)

noncomputable def active (xs : List ℕ) (i : ℕ) : ℕ := if desc xs i then 1 else 0

theorem height_inc (xs : List ℕ) (q i : ℕ) :
    height (pop (pop xs)) q (i+1) ≤ height (pop xs) q (i+1) + active (pop xs) i := by
  unfold active
  split
  next h =>
    by_cases h₁ : desc (pop xs) ((i : ℤ)+1)
    · cases i with
      | zero =>
        exact List.countP_le_length.trans (by simp)
      | succ i =>
        have h₂ : ¬desc (pop xs) i :=
          fun e => desc_short xs i e (by simpa using h) (by simpa [Int.add_assoc] using h₁)
        have hb := height_boundary _ q _ h₂
        have h₃ := height_jump (pop xs) q (i+1)
        have h₄ := height_jump (pop (pop xs)) q (i+1)
        omega
    · have hb := height_boundary (pop xs) q (i+1) (by simpa using h₁)
      have h₃ := height_jump (pop xs) q (i+1)
      have h₄ := height_jump (pop (pop xs)) q (i+1)
      omega
  next h => exact le_of_eq (height_boundary _ q _ h)

noncomputable def hole (xs : List ℕ) (s i : ℕ) : ℕ :=
  if ¬desc (row xs s) i ∧ ¬desc (row xs (s+1)) i then 1 else 0

noncomputable def timeHoles (xs : List ℕ) (t i : ℕ) : ℕ :=
  ∑ s ∈ range t, hole xs s i

theorem timeHoles_le (xs : List ℕ) (t i : ℕ) : timeHoles xs t i ≤ t := by
  induction t with
  | zero => simp [timeHoles]
  | succ t ih =>
    unfold timeHoles at *
    rw [sum_range_succ]
    have h : hole xs t i ≤ 1 := by unfold hole; split <;> omega
    omega

theorem timeHoles_bound (xs : List ℕ) (q t i : ℕ) :
    timeHoles xs (t+1) i + 2*height (row xs (t+1)) q (i+1) +
      active (row xs (t+1)) i ≤ t+1 + 2*height (pop xs) q (i+1) := by
  have step (s : ℕ) :
      hole xs s i + active (row xs s) i + active (row xs (s+1)) i ≤ 1 := by
    have h : desc (row xs (s+1)) i → ¬desc (row xs s) i := desc_inactive _ _
    unfold hole active
    split_ifs <;> simp_all
  induction t with
  | zero =>
    have h := step 0
    simp only [timeHoles]
    change hole xs 0 i + 2 * height (pop xs) q (i+1) + active (row xs (0+1)) i ≤ _
    omega
  | succ t ih =>
    have hinc : height (row xs (t+1+1)) q (i+1) ≤
        height (row xs (t+1)) q (i+1) + active (row xs (t+1)) i :=
      height_inc (row xs t) q i
    have h := step (t+1)
    unfold timeHoles at *
    rw [sum_range_succ]
    omega

/-- A minimizing initial cut for the deterministic lower bound on flow. -/
theorem path (xs : List ℕ) (q t i : ℕ) (hi : t ≤ i) :
    ∃ j, i ≤ j+t ∧ j ≤ i+t ∧
      2 * height xs q j + i + t ≤ 2 * height (row xs t) q i + j := by
  induction t generalizing i with
  | zero => exact ⟨i, le_rfl, le_rfl, by rw [row]; omega⟩
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨j, hj, hj', h⟩ := ih i (by omega)
      obtain ⟨k, hk, hk', h'⟩ := ih (i+2) (by omega)
      have hp := height_pop (row xs t) q i
      rw [row]
      by_cases h₁ : height (row xs t) q i + 1 ≤ height (row xs t) q (i+2)
      · exact ⟨j, by omega, by omega, by omega⟩
      · exact ⟨k, by omega, by omega, by omega⟩

private theorem first (π : Equiv.Perm (Fin n)) (q i m : ℕ)
    (h : ¬NoAscent i m π) :
    height (pop (input π)) q (i+1) ≤ height (input π) q (i+1) + m := by
  by_contra bad
  apply h
  intro k j hk hk' hj
  have hd : ∀ p : ℕ, k.val ≤ p → p < j.val → desc (input π) p := by
    intro p hp hp'
    by_contra no
    have eq := height_boundary (input π) q p no
    have h₁ := height_lip (input π) q (i+1) (p+1) (by omega)
    have h₂ := height_lip (pop (input π)) q (i+1) (p+1) (by omega)
    omega
  have inv := desc_chain (xs := input π) k.val j.val hk' (by simp) hd
  change (π j).val < (π k).val
  simpa [input] using inv

def walk (π : Equiv.Perm (Fin n)) (i : ℕ) : ℤ :=
  2 * (height (input π) ((n-1)/2) i : ℤ) - i

private theorem walk_lip (π : Equiv.Perm (Fin n)) (i j : ℕ) (h : i ≤ j) :
    walk π i ≤ walk π j + ((j : ℤ) - i) ∧ walk π j ≤ walk π i + ((j : ℤ) - i) := by
  have aux := height_lip (input π) ((n-1)/2) i j h
  unfold walk
  omega

private theorem walk_total (π : Equiv.Perm (Fin n)) :
    -1 ≤ walk π n ∧ walk π n ≤ 1 := by
  have num (q k : ℕ) : (List.range k).countP (fun x => decide (x ≤ q)) = min k (q+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.countP_append, ih]
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
      split <;> omega
  unfold walk height
  rw [List.take_of_length_le (input_length π).le, (input_perm π).countP_eq, num]
  omega

def sign (π : Equiv.Perm (Fin n)) (i : ℕ) : ℤ := walk π (i+1) - walk π i

private theorem sign_eval (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < n) :
    sign π i = if (π ⟨i, hi⟩).val ≤ (n-1)/2 then 1 else -1 := by
  unfold sign walk height
  rw [List.take_succ_eq_append_getElem (by simpa using hi), List.countP_append]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
  simp only [input, List.getElem_ofFn]
  split <;> omega


abbrev count (n : ℕ) : ℤ := Fintype.card (Equiv.Perm (Fin n))

private theorem diag (hi : i < n) :
    ∑ π : Equiv.Perm (Fin n), sign π i * sign π i = count n := by
  have h (π : Equiv.Perm (Fin n)) : sign π i * sign π i = 1 := by
    rw [sign_eval _ _ hi]
    split <;> decide
  simp [h, count]

private theorem exchange {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (hij : i ≠ j) (hik : i ≠ k) :
    ∑ π : Equiv.Perm (Fin n), sign π i * sign π j =
      ∑ π : Equiv.Perm (Fin n), sign π i * sign π k := by
  let σ := Equiv.swap (⟨j, hj⟩ : Fin n) ⟨k, hk⟩
  let e := Equiv.mulRight σ
  have fix : σ ⟨i, hi⟩ = ⟨i, hi⟩ :=
    Equiv.swap_apply_of_ne_of_ne (fun h => hij (congrArg Fin.val h)) (fun h => hik (congrArg Fin.val h))
  have swap : σ ⟨j, hj⟩ = ⟨k, hk⟩ := Equiv.swap_apply_left _ _
  rw [← Equiv.sum_comp e (fun π => sign π i * sign π j)]
  apply sum_congr rfl
  intro π _
  rw [sign_eval _ _ hi, sign_eval _ _ hj, sign_eval _ _ hi, sign_eval _ _ hk]
  change (if (π (σ ⟨i, hi⟩)).val ≤ _ then (1 : ℤ) else -1) *
    (if (π (σ ⟨j, hj⟩)).val ≤ _ then (1 : ℤ) else -1) = _
  rw [fix, swap]

/-- Sampling without replacement gives a nonpositive cross moment. -/
theorem covariance {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    ∑ π : Equiv.Perm (Fin n), sign π i * sign π j ≤ 0 := by
  let f := fun k => ∑ π : Equiv.Perm (Fin n), sign π i * sign π k
  have total : ∑ k ∈ range n, f k ≤ count n := by
    unfold f
    rw [sum_comm]
    have h (π : Equiv.Perm (Fin n)) : ∑ k ∈ range n, sign π i * sign π k ≤ 1 := by
      rw [← mul_sum]
      have id : ∑ k ∈ range n, sign π k = walk π n := by
        unfold sign
        rw [sum_range_sub]
        simp [walk, height]
      rw [id, sign_eval _ _ hi]
      have w := walk_total π
      split <;> simp <;> omega
    simpa [count] using sum_le_sum (s := univ) (fun π _ => h π)
  rw [← sum_erase_add _ _ (mem_range.mpr hi), show f i = count n from diag hi] at total
  by_contra bad
  have pos : 0 < ∑ k ∈ (range n).erase i, f k := by
    apply sum_pos
    · intro k hk
      obtain ⟨ne, hk'⟩ := mem_erase.mp hk
      unfold f
      rw [← exchange hi hj (mem_range.mp hk') hij ne.symm]
      omega
    · exact ⟨j, mem_erase.mpr ⟨hij.symm, mem_range.mpr hj⟩⟩
  omega

private theorem cross {a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    ∑ π : Equiv.Perm (Fin n), (walk π b - walk π a) * sign π b ≤ 0 := by
  have aux (k : ℕ) (ha : a ≤ k) (hk : k ≤ b) :
      ∑ π : Equiv.Perm (Fin n), (walk π k - walk π a) * sign π b ≤ 0 := by
    induction k, ha using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      have hstep (π : Equiv.Perm (Fin n)) :
          (walk π (k+1) - walk π a) * sign π b =
          (walk π k - walk π a) * sign π b + sign π k * sign π b := by
        unfold sign
        ring
      simp only [hstep, sum_add_distrib]
      exact add_nonpos (ih (by omega)) (covariance (by omega) hb (by omega))
  exact aux b hab le_rfl

theorem second {a b : ℕ} (h : a ≤ b) (hb : b ≤ n) :
    ∑ π : Equiv.Perm (Fin n), (walk π b - walk π a)^2 ≤ ((b:ℤ) - a) * count n := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hstep (π : Equiv.Perm (Fin n)) :
        (walk π (b+1) - walk π a)^2 = (walk π b - walk π a)^2 +
        2 * ((walk π b - walk π a) * sign π b) + sign π b * sign π b := by
      unfold sign
      ring
    simp only [hstep, sum_add_distrib, ← mul_sum, diag (show b < n from hb), Nat.cast_succ]
    linarith only [cross h (show b < n from hb), ih (by omega)]

/-- The first pass may transfer more than one low entry across the cut.
An ascent in the next 2b positions suffices to bound this excess. -/
private theorem to_walk (π : Equiv.Perm (Fin n)) (i t b : ℕ) (ht : 1 ≤ t)
    (hi : t ≤ i + 1) (h : ¬NoAscent i (2*b) π) :
    ∃ j, i+1 ≤ j+t ∧ j ≤ i+1+t ∧
      (timeHoles (input π) t i : ℤ) ≤ walk π (i+1) - walk π j + 4*b := by
  let q := (n-1)/2
  obtain ⟨j, hj, hj', hgt⟩ := path (input π) q t (i+1) hi
  refine ⟨j, hj, hj', ?_⟩
  have h₁ := first π q i _ h
  have h₂ := timeHoles_bound (input π) q (t-1) i
  rw [Nat.sub_add_cancel ht] at h₂
  unfold walk
  dsimp [q] at *
  omega

private def grid (π : Equiv.Perm (Fin n)) (i t b m : ℕ) : ℤ :=
  ∑ l ∈ range (2*b+1), (walk π (i+1) - walk π (i+1-t + l*m))^2

private theorem grid_control (π : Equiv.Perm (Fin n)) (i t b m j : ℕ)
    (hm : 1 ≤ m) (ht : t = b*m) (hi : t ≤ i+1)
    (h₁ : i+1 ≤ j+t) (h₂ : j ≤ i+1+t) :
    (m : ℤ) * (walk π (i+1) - walk π j) ≤ 2 * (m:ℤ)^2 + grid π i t b m := by
  let l := (j - (i+1-t)) / m
  have hl : l < 2*b+1 := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← ht]
    omega
  have low : i+1-t+l*m ≤ j := by
    have h := Nat.div_mul_le_self (j - (i+1-t)) m
    dsimp [l]
    omega
  have high : j < i+1-t+l*m+m := by
    have h := Nat.mod_add_div (j - (i+1-t)) m
    rw [Nat.mul_comm] at h
    have e := Nat.mod_lt (j - (i+1-t)) hm
    dsimp [l]
    omega
  let a := i+1-t+l*m
  have cost := (walk_lip π _ _ low).1
  have hcost : walk π a ≤ walk π j + m := by unfold a; omega
  have hh₁ : (walk π (i+1) - walk π a)^2 ≤ grid π i t b m :=
    single_le_sum (f := fun k => (walk π (i+1) - walk π (i+1-t + k*m))^2)
      (fun k _ => sq_nonneg _) (mem_range.mpr hl)
  have hcost' := mul_le_mul_of_nonneg_left hcost (Int.natCast_nonneg m)
  nlinarith only [hh₁, hcost', sq_nonneg (walk π (i+1)-walk π a-m),
    sq_nonneg (walk π (i+1)-walk π a), sq_nonneg (m:ℤ)]

private theorem grid_average (n i t b m : ℕ) (ht : t = b*m) (hi : t ≤ i+1)
    (hi' : i+1+t ≤ n) :
    ∑ π : Equiv.Perm (Fin n), grid π i t b m ≤ ((2*b+1 : ℕ) : ℤ) * (t * count n) := by
  unfold grid
  rw [sum_comm]
  have f (l : ℕ) (hl : l ∈ range (2*b+1)) :
      ∑ π : Equiv.Perm (Fin n), (walk π (i+1) - walk π (i+1-t+l*m))^2 ≤ (t:ℤ)*count n := by
    let a := i+1-t+l*m
    have hu : a ≤ i+1+t := by
      have h := Nat.mul_le_mul_right m (show l ≤ 2*b from Nat.le_of_lt_succ (mem_range.mp hl))
      rw [Nat.mul_assoc, ← ht] at h
      dsimp [a]
      omega
    have hp : 0 ≤ count n := Int.natCast_nonneg _
    by_cases e : a ≤ i+1
    · apply (second (n := n) e (by omega)).trans
      apply mul_le_mul_of_nonneg_right _ hp
      dsimp [a]
      omega
    · simp_rw [sub_sq_comm (walk _ (i+1))]
      apply (second (n := n) (show i+1 ≤ a by omega) (by omega)).trans
      exact mul_le_mul_of_nonneg_right (by omega) hp
  simpa [sum_const, card_range, nsmul_eq_mul] using sum_le_sum f

private noncomputable def bad (i b : ℕ) (π : Equiv.Perm (Fin n)) : ℤ :=
  if NoAscent i (2*b) π then 1 else 0

private theorem point (π : Equiv.Perm (Fin n)) (i t b m : ℕ)
    (hm : 1 ≤ m) (ht : t = b*m) (ht' : 1 ≤ t) (hi : t ≤ i+1) :
    (m : ℤ) * timeHoles (input π) t i ≤
       (2*(m:ℤ)^2 + 4*m*b) + grid π i t b m + ((m:ℤ)*t) * bad i b π := by
  by_cases h : NoAscent i (2*b) π
  · have hp : 0 ≤ grid π i t b m := sum_nonneg fun _ _ => sq_nonneg _
    have h₁ : (timeHoles (input π) t i : ℤ) ≤ t := Int.ofNat_le.mpr (timeHoles_le _ _ _)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)
    rw [bad, ite_eq_left h, mul_one]
    linarith only [hp, h₂, sq_nonneg (m:ℤ), mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg b)]
  · obtain ⟨j, hj, hj', h₁⟩ := to_walk π i t b ht' hi h
    have h₂ := grid_control π i t b m j hm ht hi hj hj'
    rw [bad, ite_eq_right h, mul_zero]
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg m)]

private theorem bad_count (n i b : ℕ) (hi : i+2*b ≤ n) :
    (b:ℤ) * (∑ π : Equiv.Perm (Fin n), bad i b π) ≤ count n := by
  have h₁ := no_ascent_bound (n := n) i (2*b) hi
  rw [show 2*b/2 = b by omega] at h₁
  have h₂ : b ≤ 2^b := (Nat.lt_two_pow_self (n := b)).le
  have h₃ := (Nat.mul_le_mul_right _ h₂).trans h₁
  rw [card_filter] at h₃
  have h₄ := Int.ofNat_le.mpr h₃
  simpa only [bad, count, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using h₄

private theorem max_bound (b m t : ℕ) (hb : 2 ≤ b) (hm : m = b*b) (ht : t = b*m) :
    2*(m:ℤ)^2 + 4*m*b + ((2*b+1 : ℕ):ℤ) * t + m^2 ≤ 8 * (m:ℤ)^2 := by
  have h₁ : 2 * b ≤ m := by rw [hm]; exact Nat.mul_le_mul_right _ hb
  have h₂ := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h₁) (Int.natCast_nonneg m)
  have h₃ : t ≤ m*m := by
    rw [ht]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₄ : (b : ℤ) * t = (m:ℤ)^2 := by
    rw [ht, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, ← hm, sq]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h₂ ⊢
  have h₅ := Int.ofNat_le.mpr h₃
  rw [Nat.cast_mul] at h₅
  linarith only [h₂, h₄, h₅]

/-- At an interior cut, b³ time steps cost at most 8b² holes on average. -/
theorem interior (n i b m t : ℕ) (hb : 2 ≤ b) (hm : m = b*b) (ht : t = b*m)
    (hi : t ≤ i+1) (hi' : i+1+t ≤ n) :
    ∑ π : Equiv.Perm (Fin n), (timeHoles (input π) t i : ℤ) ≤ (8*m) * count n := by
  have h₀ : 2 ≤ m := by rw [hm]; nlinarith
  have ht' : 2*b ≤ t := by rw [ht, mul_comm]; exact Nat.mul_le_mul_left _ h₀
  have h₁ := sum_le_sum (s := univ)
    (fun π _ => point (n := n) π i t b m (by omega) ht (by omega) hi)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h₁
  have h₂ := grid_average n i t b m ht hi hi'
  have h₃ : ((m:ℤ)*t) * (∑ π : Equiv.Perm (Fin n), bad i b π) ≤ (m:ℤ)^2 * count n := by
    rw [ht, Nat.cast_mul, mul_left_comm (m:ℤ), mul_comm (b:ℤ), mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (bad_count n i b (by omega)) (sq_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_right (max_bound b m t hb hm ht)
    (show 0 ≤ count n from Int.natCast_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < m by omega)
  unfold count at *
  linarith only [h₁, h₂, h₃, h₄]

private def edge (n t : ℕ) := (range (n-1)).filter (fun i => i+1 < t ∨ n < i+1+t)

private theorem edge_card (n t : ℕ) : (edge n t).card ≤ 2*t := by
  have sub : edge n t ⊆ range t ∪ (range t).image (fun k => n-1-k) := by
    intro i hi
    obtain ⟨h, hl|hr⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hi' := mem_range.mp h
      exact mem_union_right _ (mem_image.mpr ⟨n-1-i, mem_range.mpr (by omega), by omega⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  have h := card_image_le (f := fun k => n-1-k) (s := range t)
  rw [card_range] at *
  omega

private theorem sum_interior (n b m t : ℕ) (hb : 2 ≤ b) (hm : m = b*b)
    (ht : t = b*m) :
    ∑ i ∈ range (n-1), ∑ π : Equiv.Perm (Fin n), timeHoles (input π) t i ≤
      (8*m*n + 2*t*t) * Fintype.card (Equiv.Perm (Fin n)) := by
  let C := Fintype.card (Equiv.Perm (Fin n))
  have h (i : ℕ) :
      ∑ π : Equiv.Perm (Fin n), timeHoles (input π) t i ≤
      8*m*C + (if i+1 < t ∨ n < i+1+t then 1 else 0)* (t*C) := by
    split
    next =>
      have aux := sum_le_sum (s := univ)
        (fun π _ => timeHoles_le (input (n := n) π) t i)
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, one_mul] at aux ⊢
      rw [mul_comm t C]
      exact aux.trans (Nat.le_add_left _ _)
    next he =>
      have aux := interior n i b m t hb hm ht (by omega) (by omega)
      apply Int.ofNat_le.mp
      simpa only [C, count, Nat.cast_sum, zero_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat] using aux
  have aux := sum_le_sum (s := range (n-1)) (fun i _ => h i)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_range, ← sum_mul, ← card_filter] at aux
  refine aux.trans ?_
  calc
    _ ≤ n * (8*m*C) + (2*t)*(t*C) := Nat.add_le_add
      (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (edge_card n t))
    _ = _ := by unfold C; ring

private theorem holes_eq (π : Equiv.Perm (Fin n)) (s : ℕ) :
    (holeCuts (desc (row (input π) s)) (desc (row (input π) (s+1))) (cuts n)).card =
      ∑ i ∈ range (n-1), hole (input π) s i := by
  unfold holeCuts cuts
  rw [card_filter, sum_image]
  · rfl
  · intro a _ b _ e
    exact Int.ofNat_injective e

/-- Number of holes in two consecutive rows of a permutation. -/
noncomputable def holes (π : Equiv.Perm (Fin n)) (s : ℕ) : ℕ :=
  (holeCuts (desc (row (input π) s)) (desc (row (input π) (s+1))) (cuts n)).card

/-- Over the first b³ rows, the expected total number of holes is at
most 10 b² n for n ≥ b⁴. This estimate includes the first pass. -/
theorem average_holes (n b : ℕ) (hb : 2 ≤ b) (hn : b^4 ≤ n) :
    ∑ π : Equiv.Perm (Fin n), ∑ s ∈ range (b^3), holes π s ≤
      10 * b^2 * n * Fintype.card (Equiv.Perm (Fin n)) := by
  unfold holes
  simp_rw [holes_eq]
  have h := sum_interior n b (b^2) (b^3) hb (by ring) (by ring)
  have id (π : Equiv.Perm (Fin n)) :
      ∑ s ∈ range (b^3), ∑ i ∈ range (n-1), hole (input π) s i =
        ∑ i ∈ range (n-1), timeHoles (input π) (b^3) i := by
    unfold timeHoles
    exact sum_comm
  simp_rw [id]
  rw [sum_comm]
  apply h.trans
  apply Nat.mul_le_mul_right
  linarith only [Nat.mul_le_mul_left (2*b^2) hn]

end Holes
end PopStack
end
