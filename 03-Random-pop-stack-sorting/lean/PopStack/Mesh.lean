module
public import PopStack.RandomLine
public import PopStack.Deviation
public import PopStack.WindowLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The grids for stationary counts in the two windows -/
@[expose] public section
noncomputable section
namespace PopStack.Mesh
open Finset Filter MeasureTheory IID Deviation
open scoped Classical Topology

def width (m v : ℕ) : ℝ := ((m:ℝ)^3 * (m:ℝ)^v)⁻¹
def length (m u v : ℕ) : ℕ := m^((3+u)+v)
def sites (m u v : ℕ) := Ioc (0:ℤ) (length m u v)
def grid (m u v : ℕ) := Icc (-(length m u v : ℤ)) (2*(length m u v : ℤ))
def marks (a : ℝ) (m v : ℕ) :=
  insert (a - width m v) ((range (m^3+1)).image fun j : ℕ => a + (j:ℝ)*width m v)

theorem card_sites (m u v : ℕ) : (sites m u v).card = length m u v := by
  simp [sites,Int.card_Ioc]

theorem marks_mem (a : ℝ) (m v j : ℕ) (hj : j < m^3) :
    a + (j:ℝ)*width m v - width m v ∈ marks a m v ∧
    a + (j:ℝ)*width m v ∈ marks a m v ∧
    a + (j:ℝ)*width m v + width m v ∈ marks a m v := by
  have h (k : ℕ) (hk : k ≤ m^3) : a + (k:ℝ)*width m v ∈ marks a m v :=
    mem_insert_of_mem (mem_image.mpr ⟨k,mem_range.mpr (by omega),rfl⟩)
  refine ⟨?_,h j hj.le,?_⟩
  · cases j with
    | zero => simp [marks]
    | succ n =>
      rw [Nat.cast_succ,show a+((n:ℝ)+1)*width m v-width m v=a+n*width m v by ring]
      exact h n (by omega)
  · convert h (j+1) hj using 1
    push_cast
    ring

theorem width_mul {m : ℕ} (hm : 0 < m) (v : ℕ) :
    (m:ℝ)^3 * width m v = ((m:ℝ)^v)⁻¹ := by
  unfold width
  field_simp

theorem scale {m : ℕ} (hm : 0 < m) (u v : ℕ) :
    width m v * (sites m u v).card = (m:ℝ)^u := by
  rw [card_sites,length,Nat.cast_pow,pow_add,pow_add]
  unfold width
  field_simp

theorem cover (u v m : ℕ) (hu : 5 ≤ u) (hm : 144 ≤ m) :
    Covers (grid m u v) (sites m u v) m (width m v) := by
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : 33 ≤ (m:ℝ) := by exact_mod_cast (by omega : 33 ≤ m)
  have hpos : 0 < width m v := by unfold width; positivity
  have hle : width m v ≤ 1 := inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hm1))
  have ha := (extension_bounds hm1 hpos hle).2
  have hb : 33*(m:ℝ) ≤ (m:ℝ)^u := by
    calc
      _ ≤ (m:ℝ)^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ hm1 (by omega)
  have hs := scale (by omega : 0 < m) u v
  rw [card_sites] at hs
  have hn : extension m (width m v) ≤ length m u v := by
    exact_mod_cast (le_of_mul_le_mul_left ((ha.trans hb).trans_eq hs.symm) hpos)
  have hsq : m+2 ≤ length m u v := by
    have hh : m^2 ≤ length m u v := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro i hi j hj
  have := mem_Ioc.mp hi
  have := mem_Icc.mp hj
  exact mem_Icc.mpr (by omega)


def failure (a q ρ : ℝ) (m u v : ℕ) : Set Ω :=
  gridFailure q ρ m (sites m u v).card (grid m u v) (marks a m v)

theorem failure_meas (a q ρ : ℝ) (m u v : ℕ) : MeasurableSet (failure a q ρ m u v) :=
  gridFailure_meas _ _ _ _ _ _

theorem failure_limit (a : ℝ) {q ρ : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hp : 0 < ρ)
    (hp' : ρ ≤ 1) (u v : ℕ) :
    Tendsto (fun m : ℕ => (m:ℝ)^97 * μ.real (failure a q ρ m u v)) atTop (𝓝 0) := by
  apply grid_limit (G := fun m => grid m u v) (B := fun m => marks a m v)
    (fun m => (sites m u v).card) (3+u+v+1) 97 hq hq' hp hp'
  · filter_upwards [eventually_ge_atTop 4] with m hm
    rw [grid,Int.card_Icc,pow_succ]
    change _ ≤ length m u v * m
    have hp : 0 < length m u v := by unfold length; positivity
    have hh := Nat.mul_le_mul_left (length m u v) hm
    omega
  · filter_upwards [eventually_ge_atTop 4] with m hm
    apply le_trans (b := m^3 + 1 + 1)
    · unfold marks
      apply (card_insert_le _ _).trans
      exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) _
    apply le_trans _ (show m^4 ≤ m^(3+u+v+1) from Nat.pow_le_pow_right (by omega) (by omega))
    have hp : 0 < m^3 := by positivity
    rw [pow_succ m 3]
    have hh := Nat.mul_le_mul_left (m^3) hm
    omega

end PopStack.Mesh
end
end
