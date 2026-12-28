module

public import Reversals.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Building weighted reversal schedules

A schedule can be run inside an unchanged context. We first move an
arbitrary entry to the front, then apply this operation repeatedly.
Prefix reversals will sort short chunks, and adjacent swaps will handle
exponents above two.
-/

@[expose] public section
namespace Reversals.UB

variable {a b c : ℝ} {xs ys zs : List ℕ} {m : ℕ}

def Build (a : ℝ) (xs ys : List ℕ) (b : ℝ) : Prop :=
  ∃ ls, Path xs ys ls ∧ cost a ls ≤ b

theorem Build.refl (xs : List ℕ) (hb : 0 ≤ b) : Build a xs xs b :=
  ⟨[], .nil _, by simpa [cost] using hb⟩

theorem Build.mono (h : Build a xs ys b) (hbc : b ≤ c) : Build a xs ys c := by
  obtain ⟨ls, hp, he⟩ := h
  exact ⟨ls, hp, he.trans hbc⟩

theorem Build.chain (h : Build a xs ys b) (g : Build a ys zs c) :
    Build a xs zs (b+c) := by
  obtain ⟨ls, hp, he⟩ := h
  obtain ⟨ms, hq, hf⟩ := g
  refine ⟨ls ++ ms, hp.trans hq, ?_⟩
  simpa [cost] using add_le_add he hf

theorem Build.context (h : Build a xs ys b) (s t : List ℕ) :
    Build a (s ++ xs ++ t) (s ++ ys ++ t) b := by
  obtain ⟨ls, hp, he⟩ := h
  refine ⟨ls, ?_, he⟩
  clear he
  induction hp with
  | nil => exact .nil _
  | @cons u v w y ks hv _ ih =>
    have h' : Path ((s ++ u) ++ v.reverse ++ (w ++ t)) (s ++ y ++ t) ks := by
      simpa only [List.append_assoc] using ih
    simpa only [List.append_assoc] using Path.cons (s ++ u) v (w ++ t) hv h'

theorem Build.left (h : Build a xs ys b) (s : List ℕ) :
    Build a (s ++ xs) (s ++ ys) b := by
  simpa using h.context s []

theorem Build.right (h : Build a xs ys b) (s : List ℕ) :
    Build a (xs ++ s) (ys ++ s) b := by
  simpa using h.context [] s

theorem Build.pair {us vs : List ℕ} (h : Build a xs ys b) (g : Build a us vs c) :
    Build a (xs ++ us) (ys ++ vs) (b+c) :=
  (h.right us).chain (g.left ys)

theorem reverseBlock (xs : List ℕ) (a : ℝ) :
    Build a xs xs.reverse ((xs.length : ℝ)^a) := by
  by_cases hx : 2 ≤ xs.length
  · refine ⟨[xs.length], ?_, by simp [cost]⟩
    simpa using Path.cons [] xs [] hx (.nil _)
  · have : xs.reverse = xs := by
      match xs with
      | [] | [_] => rfl
      | _ :: _ :: _ => simp at hx
    rw [this]
    exact Build.refl _ (by positivity)

theorem reverseBound (xs : List ℕ) (ha : 0 ≤ a) (hx : xs.length ≤ m) :
    Build a xs xs.reverse ((m : ℝ)^a) :=
  (reverseBlock xs a).mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) ha)

/-- Interchange consecutive blocks, preserving the order inside each block. -/
theorem exchange (xs ys : List ℕ) (ha : 0 ≤ a) (h : xs.length + ys.length ≤ m) :
    Build a (xs ++ ys) (ys ++ xs) (3 * (m : ℝ)^a) := by
  have hl := reverseBound (m := m) xs ha (by omega)
  have hr := reverseBound (m := m) ys ha (by omega)
  have ht := reverseBound (m := m) (xs.reverse ++ ys.reverse) ha (by simpa using h)
  have g := (hl.pair hr).chain ht
  rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse] at g
  exact g.mono (by linarith)

theorem frontSort (step : ∀ (u v : List ℕ) (x : ℕ), u.length + 1 + v.length ≤ m →
      ∃ w, w.Perm (u ++ v) ∧ Build a (u ++ x :: v) (x :: w) b)
    (hb : 0 ≤ b) (hp : xs.Perm ys) (hx : xs.length ≤ m) :
    Build a xs ys ((m : ℝ) * b) := by
  suffices Build a xs ys ((ys.length : ℝ) * b) by
    apply this.mono
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_eq ▸ hx) hb
  induction ys generalizing xs with
  | nil =>
    have : xs = [] := by simpa using hp
    subst xs
    exact Build.refl _ (by simp)
  | cons x ys ih =>
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr List.mem_cons_self)
    simp only [List.length_append, List.length_cons] at hx
    obtain ⟨w, hw, hg⟩ := step u v x (by omega)
    have hw' : w.Perm ys := hw.trans ((List.perm_middle.symm.trans hp).cons_inv)
    have hwlen := hw.length_eq
    simp only [List.length_append] at hwlen
    have g := (ih hw' (by omega)).left [x]
    simp only [List.singleton_append] at g
    apply (hg.chain g).mono
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem shortSort (ha : 0 ≤ a) (hp : xs.Perm ys) (hx : xs.length ≤ m) :
    Build a xs ys ((m : ℝ) * (m : ℝ)^a) := by
  refine frontSort ?_ (by positivity) hp hx
  intro u v x hu
  refine ⟨u.reverse ++ v, (List.reverse_perm u).append_right v, ?_⟩
  have h := reverseBound (m := m) (u ++ [x]) ha (by simp; omega)
  simpa using h.right v

theorem drag (u v : List ℕ) (x : ℕ) :
    Build a (u ++ x :: v) (x :: (u ++ v)) ((u.length : ℝ) * (2:ℝ)^a) := by
  induction u with
  | nil => exact Build.refl _ (by simp)
  | cons y u ih =>
    have h₁ := ih.left [y]
    have h₂ := (reverseBlock [y,x] a).right (u ++ v)
    simp only [List.singleton_append] at h₁
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.length_cons, List.length_nil] at h₂
    simp only [List.cons_append]
    apply (h₁.chain h₂).mono
    push_cast
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem adjacent {a : ℝ} {n : ℕ} {xs : List ℕ} (hp : xs.Perm (List.range n)) :
    ∃ ls, Path xs (List.range n) ls ∧ cost a ls ≤ (n:ℝ)^2 * (2:ℝ)^a := by
  rw [sq, mul_assoc]
  refine frontSort ?_ (by positivity) hp (by rw [hp.length_eq, List.length_range])
  intro u v x hu
  refine ⟨u ++ v, .refl _, (drag u v x).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show u.length ≤ n by omega))
    (by positivity)

end Reversals.UB
end
