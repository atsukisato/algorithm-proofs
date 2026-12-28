module

public import Reversals.UpperMoves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sorting by destination blocks

Partition the target list into buckets. Group the source by these buckets
by first sorting short pieces, then doubling piece sizes. A stable merge
uses at most three reversals per bucket. No power-of-two padding is needed.
-/

@[expose] public section
namespace Reversals.UB

variable {a b c : ℝ} {xs ys t : List ℕ} {ts : List (List ℕ)} {m q w k : ℕ}

def inBucket (t : List ℕ) (x : ℕ) : Bool := decide (x ∈ t)

def outside (t : List ℕ) (x : ℕ) : Bool := !inBucket t x

def gather : List (List ℕ) → List ℕ → List ℕ
  | [], _ => []
  | t :: ts, xs => xs.filter (inBucket t) ++ gather ts (xs.filter (outside t))

def Covers (ts : List (List ℕ)) (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, x ∈ ts.flatten

theorem Covers.skip (h : Covers (t :: ts) xs) :
    Covers ts (xs.filter (outside t)) := by
  intro x hx
  obtain ⟨hm,hn⟩ := List.mem_filter.mp hx
  have hx' := h x hm
  simp only [List.flatten_cons, List.mem_append] at hx'
  exact hx'.resolve_left (by simpa [outside, inBucket] using hn)

theorem Covers.left (h : Covers ts (xs ++ ys)) : Covers ts xs :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem Covers.right (h : Covers ts (xs ++ ys)) : Covers ts ys :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem Covers.perm (h : Covers ts xs) : (gather ts xs).Perm xs := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .refl _
    | cons x xs =>
      have := h x List.mem_cons_self
      simp at this
  | cons t ts ih =>
    rw [gather]
    exact ((ih h.skip).append_left _).trans (List.filter_append_perm (inBucket t) xs)

/-- Merge two lists already grouped by destination bucket. -/
theorem merge (ha : 0 ≤ a) (hc : Covers ts (xs ++ ys))
    (hl : xs.length + ys.length ≤ m) :
    Build a (gather ts xs ++ gather ts ys) (gather ts (xs ++ ys))
      (3 * ts.length * (m : ℝ)^a) := by
  induction ts generalizing xs ys with
  | nil => exact Build.refl [] (by simp)
  | cons t ts ih =>
    let x := xs.filter (inBucket t)
    let y := ys.filter (inBucket t)
    let u := xs.filter (outside t)
    let v := ys.filter (outside t)
    have hu : u.length ≤ xs.length := List.length_filter_le ..
    have hv : v.length ≤ ys.length := List.length_filter_le ..
    have hy : y.length ≤ ys.length := List.length_filter_le ..
    have hu' : (gather ts u).length = u.length := hc.left.skip.perm.length_eq
    have hc' : Covers ts (u ++ v) := by
      simpa only [List.filter_append] using hc.skip
    have h₁ := (exchange (m := m) (gather ts u) y ha (by omega)).context x (gather ts v)
    have h₂ := (ih hc' (by omega)).left (x ++ y)
    simp only [List.append_assoc] at h₁ h₂
    have result := h₁.chain h₂
    simp only [gather, List.filter_append, List.append_assoc, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    exact result.mono (by exact le_of_eq (by ring))

theorem splitHalf (hl : xs.length ≤ w * 2^(k+1)) :
    ∃ u v : List ℕ, xs = u ++ v ∧ u.length ≤ w * 2^k ∧ v.length ≤ w * 2^k := by
  refine ⟨_, _, (List.take_append_drop (w*2^k) xs).symm, List.length_take_le _ _, ?_⟩
  rw [List.length_drop]
  rw [pow_succ, ← mul_assoc] at hl
  omega

/-- The induction on merge depth works for either the binary or wide radix. -/
theorem gatherBuild (ha : 0 ≤ a) (B : ℕ → ℝ)
    (base : ∀ {u v : List ℕ}, u.Perm v → u.length ≤ w → Build a u v (B 0))
    (step : ∀ i : ℕ, 2 * B i + 3 * q * ((w : ℝ) * 2^(i+1))^a ≤ B (i+1))
    (ht : ts.length = q) (hc : Covers ts xs) (hl : xs.length ≤ w * 2^k) :
    Build a xs (gather ts xs) (B k) := by
  induction k generalizing xs with
  | zero => exact base hc.perm.symm (by simpa using hl)
  | succ k ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := splitHalf hl
    have h₁ := (ih hc.left hu).pair (ih hc.right hv)
    rw [List.length_append] at hl
    have h₂ := merge ha hc hl
    rw [ht] at h₂
    push_cast at h₂
    apply (h₁.chain h₂).mono
    rw [← two_mul]
    exact step k

/-- When all target labels are distinct, filtering recovers precisely the first bucket. -/
theorem filterPieces (hp : xs.Perm (t ++ ys)) (hn : (t ++ ys).Nodup) :
    (xs.filter (inBucket t)).Perm t ∧ (xs.filter (outside t)).Perm ys := by
  have hd := (List.nodup_append.mp hn).2.2
  have disj : ∀ x ∈ ys, x ∉ t := fun x hx h => hd x h x hx rfl
  have tin : t.filter (inBucket t) = t :=
    List.filter_eq_self.mpr (by simp [inBucket])
  have tout : t.filter (outside t) = [] :=
    List.filter_eq_nil_iff.mpr (by simp [outside, inBucket])
  have yin : ys.filter (inBucket t) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa [inBucket] using disj)
  have yout : ys.filter (outside t) = ys :=
    List.filter_eq_self.mpr (by simpa [outside, inBucket] using disj)
  exact ⟨by simpa only [List.filter_append, tin, yin, List.append_nil] using hp.filter (inBucket t),
         by simpa only [List.filter_append, tout, yout, List.nil_append] using hp.filter (outside t)⟩

theorem bucketSort
    (sort : ∀ {u v : List ℕ}, u.Perm v → v.Nodup → v.length ≤ m → Build a u v b)
    (hp : xs.Perm ts.flatten) (hn : ts.flatten.Nodup) (hl : ∀ t ∈ ts, t.length ≤ m) :
    Build a (gather ts xs) ts.flatten ((ts.length : ℝ) * b) := by
  induction ts generalizing xs with
  | nil => exact Build.refl [] (by simp)
  | cons t ts ih =>
    rw [List.flatten_cons] at hp hn
    obtain ⟨h₁, h₂⟩ := filterPieces hp hn
    obtain ⟨hd₁, hd₂, _⟩ := List.nodup_append.mp hn
    have g := sort h₁ hd₁ (hl t List.mem_cons_self)
    have k := ih h₂ hd₂ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [gather, List.flatten_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (g.pair k).mono (le_of_eq (by ring))

theorem partitionTarget (hl : ys.length ≤ q * m) :
    ∃ ts : List (List ℕ), ts.length = q ∧ ts.flatten = ys ∧ ∀ t ∈ ts, t.length ≤ m := by
  induction q generalizing ys with
  | zero =>
    have hy : ys = [] := by simpa using hl
    exact ⟨[], rfl, hy.symm, by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at hl
    have hd : (ys.drop m).length ≤ q * m := by rw [List.length_drop]; omega
    obtain ⟨ts, ht, he, hb⟩ := ih hd
    refine ⟨ys.take m :: ts, by simp [ht], by simp [he], ?_⟩
    intro t h
    rcases List.mem_cons.mp h with h|h
    · subst t
      apply List.length_take_le
    · exact hb t h

/-- One round of sorting by buckets, followed by independent recursive calls. -/
theorem sortStep (hp : xs.Perm ys) (hn : ys.Nodup) (hl : ys.length ≤ q * m)
    (group : ∀ ts, List.length ts = q → Covers ts xs → Build a xs (gather ts xs) b)
    (sort : ∀ {u v : List ℕ}, u.Perm v → v.Nodup → v.length ≤ m → Build a u v c) :
    Build a xs ys (b + q * c) := by
  obtain ⟨ts, ht, rfl, hb⟩ := partitionTarget hl
  have h := bucketSort sort hp hn hb
  rw [ht] at h
  exact (group ts ht (fun x hx => hp.mem_iff.mp hx)).chain h

end Reversals.UB
end
