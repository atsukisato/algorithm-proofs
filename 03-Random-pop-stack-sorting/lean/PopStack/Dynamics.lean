module
public import PopStack.AnchorsTracks
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-! # Constructing the two-sided trajectory from its initial row -/
@[expose] public section
noncomputable section
namespace PopStack.Dynamics
open Finset
open scoped Classical
abbrev Row := ℤ → ℝ

def Regular (x : Row) : Prop :=
  Function.Injective x ∧ ∀ i : ℤ, (∃ a < i, x a < x (a+1)) ∧ (∃ b ≥ i, x b < x (b+1))

theorem covering {x : Row} (hx : Regular x) (i : ℤ) :
    ∃ l r, LineRun x l r ∧ l ≤ i ∧ i ≤ r := by
  obtain ⟨⟨l,hl,ha⟩, ⟨r,hr,hb⟩⟩ := hx.2 i
  obtain ⟨a,⟨ai,hu⟩,amax⟩ := Int.exists_greatest_of_bdd
    (P:=fun a : ℤ => a < i ∧ x a < x (a+1))
    ⟨i,fun _ h => h.1.le⟩ ⟨l,hl,ha⟩
  obtain ⟨b,⟨bi,hv⟩,bmin⟩ := Int.exists_least_of_bdd
    (P:=fun b : ℤ => i ≤ b ∧ x b < x (b+1))
    ⟨i,fun _ h => h.1⟩ ⟨r,hr,hb⟩
  refine ⟨a+1,b,⟨by simpa using hu,hv,?_⟩,by omega,bi⟩
  intro j haj hjb
  have ne : x j ≠ x (j+1) := hx.1.ne (by omega)
  rcases lt_or_gt_of_ne ne with e|e
  · by_cases ji : j < i
    · have := amax j ⟨ji,e⟩; omega
    · have := bmin j ⟨by omega,e⟩; omega
  · exact e

def step (x : Row) (i : ℤ) : ℝ :=
  if h : Regular x then
    let run := covering h i
    x (run.choose + run.choose_spec.choose - i)
  else i

theorem reflected {x : Row} (hx : Regular x) {l r i : ℤ}
    (run : LineRun x l r) (hl : l ≤ i) (hr : i ≤ r) : step x i = x (l+r-i) := by
  rw [step, dite_eq_left hx]
  have q := (covering hx i).choose_spec.choose_spec
  obtain ⟨e,d⟩ := ThresholdLine.overlap run q.1 hl hr q.2.1 q.2.2
  rw [e,d]

theorem inactive {x : Row} (hx : Regular x) {i : ℤ} (hi : x (i+1) < x i) :
    step x i < step x (i+1) := by
  obtain ⟨l,r,h,a,b⟩ := covering hx i
  have c : i < r := lt_of_le_of_ne b (by rintro rfl; exact (not_lt.mpr h.right.le) hi)
  rw [reflected hx h a b,reflected hx h (by omega) c]
  have := h.dec (l+r-(i+1)) (by omega) (by omega)
  rwa [show l+r-(i+1)+1=l+r-i by omega] at this

theorem regular_step {x : Row} (hx : Regular x) : Regular (step x) := by
  have inj : Function.Injective (step x) := by
    intro i j h
    obtain ⟨l,r,u,hl,hr⟩ := covering hx i
    obtain ⟨a,b,v,ha,hb⟩ := covering hx j
    rw [reflected hx u hl hr, reflected hx v ha hb] at h
    have e := hx.1 h
    obtain ⟨_,_⟩ := ThresholdLine.overlap (i:=l+r-i) u v (by omega) (by omega) (by omega) (by omega)
    omega
  have triple (i : ℤ) : ∃ a, i ≤ a ∧ a ≤ i+2 ∧ step x a < step x (a+1) := by
    by_contra bad
    have asc (j : ℤ) (l : i ≤ j) (r : j ≤ i+2) : x j < x (j+1) := by
      rcases lt_or_gt_of_ne (hx.1.ne (show j ≠ j+1 by omega)) with h|h
      · exact h
      · exact (bad ⟨j,l,r,inactive hx h⟩).elim
    have fix (a : ℤ) (hl : i < a) (hr : a ≤ i+2) : step x a = x a := by
      have run : LineRun x a a :=
        ⟨by simpa using asc (a-1) (by omega) (by omega),asc a hl.le hr,by intros;omega⟩
      rw [reflected hx run le_rfl le_rfl,show a+a-a=a by omega]
    apply bad
    refine ⟨i+1,by omega,by omega,?_⟩
    rw [fix _ (by omega) (by omega),fix (i+1+1) (by omega) (by omega)]
    exact asc _ (by omega) (by omega)
  refine ⟨inj,fun i => ?_⟩
  obtain ⟨a,_,ha,h⟩ := triple (i-3)
  obtain ⟨b,hb,_,h'⟩ := triple i
  exact ⟨⟨a,by omega,h⟩,⟨b,hb,h'⟩⟩


def start (x : Row) : Row := if Regular x then x else fun i => (i:ℝ)

theorem start_ok (x : Row) : Regular (start x) := by
  rw [start]
  split
  · assumption
  · refine ⟨Int.cast_injective, fun i => ⟨⟨i-1, by omega, ?_⟩, ⟨i,le_rfl,?_⟩⟩⟩
    · exact Int.cast_lt.mpr (show i-1 < i-1+1 by omega)
    · exact Int.cast_lt.mpr (show i < i+1 by omega)

def history (x : Row) : ℕ → Row
  | 0 => start x
  | t+1 => step (history x t)

theorem regular (x : Row) (t : ℕ) : Regular (history x t) := by
  induction t with
  | zero => exact start_ok x
  | succ t ih => exact regular_step ih

def low (q : ℝ) (x : Row) (i : ℤ) : ℤ := if x i ≤ q then 1 else 0

def initHeight (f : ℤ → ℤ) (i : ℤ) : ℤ :=
  (∑ j ∈ Ioc 0 i, f j) - (∑ j ∈ Ioc i 0, f j)

theorem init_diff (f : ℤ → ℤ) (i : ℤ) :
    initHeight f i = initHeight f (i-1) + f i := by
  unfold initHeight
  by_cases hi : 0 < i
  · have a : Ioc 0 i = insert i (Ioc 0 (i-1)) := by ext;simp;omega
    have b : Ioc i 0 = ∅ := by ext;simp;omega
    have c : Ioc (i-1) 0 = ∅ := by ext;simp;omega
    rw [a,b,c,sum_insert (by simp)]
    omega
  · have a : Ioc (i-1) 0 = insert i (Ioc i 0) := by ext;simp;omega
    have b : Ioc 0 i = ∅ := by ext;simp;omega
    have c : Ioc 0 (i-1) = ∅ := by ext;simp;omega
    rw [a,b,c,sum_insert (by simp)]
    omega

theorem extend_sum (f : ℤ → ℤ) {l i : ℤ} (h : l ≤ i) :
    (∑ j ∈ Icc l i, f j) = (∑ j ∈ Icc l (i-1), f j) + f i := by
  have a : Icc l i = insert i (Icc l (i-1)) := by ext;simp;omega
  rw [a,sum_insert (by simp),add_comm]

theorem height_sum (H f : ℤ → ℤ) (hd : ∀ i, H i = H (i-1)+f i)
    (l r : ℤ) (h : l ≤ r) : H (l-1) + ∑ j ∈ Icc l r, f j = H r := by
  have aux (n : ℕ) (i : ℤ) (lo : l-1 ≤ i) (hi : i < l+n) :
      H (l-1) + ∑ j ∈ Icc l i, f j = H i := by
    induction n generalizing i with
    | zero =>
      rw [show i=l-1 by omega,Icc_eq_empty_of_lt (by omega),sum_empty,add_zero]
    | succ n ih =>
      by_cases e : i=l-1
      · rw [e,Icc_eq_empty_of_lt (by omega),sum_empty,add_zero]
      rw [extend_sum f (by omega : l ≤ i),← add_assoc, ih (i-1) (by omega) (by omega)]
      exact (hd i).symm
  exact aux (r-l+1).toNat r (by omega) (by omega)

def update (q : ℝ) (x : Row) (H : ℤ → ℤ) (i : ℤ) : ℤ :=
  if h : Regular x then
    let l := (covering h i).choose
    H (l-1) + ∑ j ∈ Icc l i, low q (step x) j
  else 0

theorem update_run {q : ℝ} {x : Row} {H : ℤ → ℤ} (hx : Regular x)
    {l r i : ℤ} (run : LineRun x l r) (hl : l ≤ i) (hr : i ≤ r) :
    update q x H i = H (l-1) + ∑ j ∈ Icc l i, low q (step x) j := by
  rw [update, dite_eq_left hx]
  have hc := (covering hx i).choose_spec.choose_spec
  obtain ⟨e,_⟩ := ThresholdLine.overlap run hc.1 hl hr hc.2.1 hc.2.2
  rw [e]

theorem stable {q : ℝ} {x : Row} {H : ℤ → ℤ} (hx : Regular x)
    (hd : ∀ i, H i = H (i-1)+low q x i)
    (i : ℤ) (hu : x i < x (i+1)) : update q x H i = H i := by
  obtain ⟨l,r,run,hl,hr⟩ := covering hx i
  have hi : i=r := by
    by_contra ne
    exact (not_lt.mpr hu.le) (run.dec _ hl (lt_of_le_of_ne hr ne))
  subst r
  rw [update_run hx run hl le_rfl, ← height_sum H _ hd l i hl]
  congr 1
  apply sum_bij' (fun j _ => l+i-j) (fun j _ => l+i-j)
  · simp;intros;omega
  · simp;intros;omega
  · intros;omega
  · intros;omega
  · intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    simp only [low,reflected hx run a b]

def heights (q : ℝ) (x : Row) : ℕ → ℤ → ℤ
  | 0 => initHeight (low q (history x 0))
  | t+1 => update q (history x t) (heights q x t)

theorem spatial (q : ℝ) (x : Row) (t : ℕ) (i : ℤ) :
    heights q x t i = heights q x t (i-1) + low q (history x t) i := by
  induction t generalizing i with
  | zero => exact init_diff _ _
  | succ t ih =>
    obtain ⟨l,r,h,a,b⟩ := covering (regular x t) i
    rw [heights, history, update_run (regular x t) h a b, extend_sum _ a, ← add_assoc]
    by_cases hli : l=i
    · subst l
      rw [stable (regular x t) ih (i-1) (by simpa using h.left),
        Icc_eq_empty_of_lt (by omega), sum_empty,add_zero]
    · rw [update_run (regular x t) h (show l ≤ i-1 by omega) (by omega)]

def line (x : Row) (q : ℝ) : ThresholdLine where
  x := history x
  q := q
  H := heights q x
  cover := fun t => covering (regular x t)
  flip := fun t _ _ _ h hl hr => reflected (regular x t) h hl hr
  diff := spatial q x
  stable := fun t => stable (regular x t) (spatial q x t)

end PopStack.Dynamics
end
end
