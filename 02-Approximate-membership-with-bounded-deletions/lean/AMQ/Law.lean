module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite laws and conditional entropy

Only the sample space is required to be finite. A random variable may
take values in any type, since all sums are over samples.
-/

namespace AMQ

noncomputable section

open scoped Classical
open Finset Real

/-- A finite probability space with the null atoms omitted. -/
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 < w x
  total : ∑ x, w x = 1

namespace Law

variable {Ω A B C : Type} [Fintype Ω] (p : Law Ω)

def avg (f : Ω → ℝ) : ℝ := ∑ x, p.w x * f x

def mass (X : Ω → A) (a : A) : ℝ := ∑ x, if X x = a then p.w x else 0

def H (X : Ω → A) (Z : Ω → C) : ℝ :=
  p.avg fun x => log (p.mass Z (Z x)) - log (p.mass (fun i => (Z i,X i)) (Z x,X x))

theorem avg_add (f g : Ω → ℝ) :
    p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Ω → ℝ) :
    p.avg (fun x => f x - g x) = p.avg f - p.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

@[simp] theorem avg_const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos x).le

theorem avg_mul (a : ℝ) (f : Ω → ℝ) :
    p.avg (fun x => a * f x) = a * p.avg f := by
  simp only [avg, mul_sum, mul_left_comm a]

theorem mass_pos (X : Ω → A) (x : Ω) : 0 < p.mass X (X x) := by
  have h (y : Ω) (_ : y ∈ univ) : 0 ≤ if X y = X x then p.w y else 0 := by
    split
    · exact (p.pos y).le
    · exact le_rfl
  exact (p.pos x).trans_le (by simpa [mass] using single_le_sum h (mem_univ x))

variable {D : Type}

theorem avg_congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) : p.avg f = p.avg g :=
  congrArg p.avg (funext h)

theorem mass_nonneg (X : Ω → A) (a : A) : 0 ≤ p.mass X a := by
  apply sum_nonneg
  intro x _
  split
  · exact (p.pos x).le
  · exact le_rfl

theorem mass_congr {X : Ω → A} {Y : Ω → B}
    (h : ∀ x y, X x = X y ↔ Y x = Y y) (x : Ω) :
    p.mass X (X x) = p.mass Y (Y x) := by
  unfold mass
  exact sum_congr rfl (fun y _ => if_congr (h y x) rfl rfl)

theorem mass_pair_le (Z : Ω → C) (X : Ω → A) (z : C) (a : A) :
    p.mass (fun i => (Z i,X i)) (z,a) ≤ p.mass Z z := by
  apply sum_le_sum
  intro x _
  by_cases h : Z x = z
  · by_cases h₁ : X x = a <;> simp [h,h₁, (p.pos x).le]
  · simp [h]

/-- Entropy depends only on the conditioning fibres and the partition
of each such fibre induced by the variable being encoded. -/
theorem H_congr {Z : Ω → C} {Z' : Ω → D} {X : Ω → A} {X' : Ω → B}
    (hZ : ∀ x y, Z x = Z y ↔ Z' x = Z' y)
    (hX : ∀ x y, Z x = Z y → (X x = X y ↔ X' x = X' y)) :
    p.H X Z = p.H X' Z' := by
  have hj (x y : Ω) : (Z x, X x) = (Z y, X y) ↔ (Z' x, X' x) = (Z' y, X' y) := by
    simp only [Prod.mk.injEq, ← hZ]
    exact and_congr_right (hX x y)
  apply p.avg_congr
  intro x
  rw [p.mass_congr hZ x]
  exact congrArg (fun z => log (p.mass Z' (Z' x)) - log z)
    (p.mass_congr (X := fun i => (Z i,X i)) (Y := fun i => (Z' i,X' i)) hj x)

/-- Conditional entropy chain rule. -/
theorem chain (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.H (fun x => (X x,Y x)) Z = p.H X Z + p.H Y (fun x => (Z x,X x)) := by
  have hj := p.mass_congr (X := fun i => (Z i,X i,Y i)) (Y := fun i => ((Z i,X i),Y i))
    (fun _ _ => by simp [and_assoc])
  unfold H
  rw [← avg_add]
  apply p.avg_congr
  intro x
  dsimp only
  have hh := hj x
  rw [hh]
  linarith

theorem H_swap (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.H (fun x => (X x,Y x)) Z = p.H (fun x => (Y x,X x)) Z :=
  p.H_congr (fun _ _ => Iff.rfl) (fun _ _ _ => by simp [and_comm])

theorem H_nonneg (X : Ω → A) (Z : Ω → C) : 0 ≤ p.H X Z := by
  rw [← p.avg_const 0]
  refine p.avg_mono fun x => sub_nonneg.mpr ?_
  exact log_le_log (p.mass_pos (fun i => (Z i,X i)) x)
    (p.mass_pair_le Z X (Z x) (X x))

theorem H_zero {X : Ω → A} {Z : Ω → C}
    (h : ∀ x y, Z x = Z y → X x = X y) : p.H X Z = 0 := by
  rw [← p.avg_const 0]
  apply p.avg_congr
  intro x
  have he := p.mass_congr (X := Z) (Y := fun i => (Z i,X i))
    (fun i j => by simp only [Prod.mk.injEq]; exact ⟨fun e => ⟨e,h i j e⟩, And.left⟩) x
  rw [sub_eq_zero]
  exact congrArg _ he

/-- Regroup an expectation over the finite range of any random variable. -/
theorem avg_group (X : Ω → A) (f : A → ℝ) :
    p.avg (fun x => f (X x)) = ∑ a ∈ univ.image X, p.mass X a * f a := by
  unfold mass
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [mem_image_of_mem X (mem_univ x)]

theorem sum_mass_pair (Z : Ω → C) (X : Ω → A) (z : C) :
    ∑ a ∈ univ.image X, p.mass (fun x => (Z x,X x)) (z,a) = p.mass Z z := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Z x = z <;> simp [h, mem_image_of_mem X (mem_univ x)]

end Law
end
end AMQ
