module

public import PopStack.Phases
public import PopStack.ScoreSwap
public import PopStack.RecordsFinite
public import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.Finite

/-! # Finite restrictions exhaust the line -/
@[expose] public section
namespace PopStack
open Filter Finset

def AtLabel (xs : List ℕ) (d : ℕ → ℝ) (j : ℤ) (x : ℝ) : Prop :=
  0 ≤ j ∧ ∃ v, xs[j.toNat]? = some v ∧ d v = x

theorem AtLabel.desc_iff {xs : List ℕ} {d : ℕ → ℝ} {j : ℤ} {x y : ℝ}
    (h : AtLabel xs d j x) (g : AtLabel xs d (j+1) y) (hm : StrictMono d) :
    desc xs j ↔ y < x := by
  obtain ⟨hj,a,ha,rfl⟩ := h
  obtain ⟨_,b,hb,rfl⟩ := g
  rw [show (j+1).toNat = j.toNat+1 by omega] at hb
  simp [desc, hj, ha, hb, hm.lt_iff_lt]

theorem extend_run
    (w : ThresholdLine) {t : ℕ} {i l r : ℤ} (run : LineRun (w.x t) l r)
    (hli : l ≤ i) (hir : i ≤ r) (xs : List ℕ) (o : ℤ) (d : ℕ → ℝ) (hd : StrictMono d)
    (matchesAt : ∀ j ∈ Icc (l-1) (r+1), AtLabel xs d (o+j) (w.x t j)) :
    AtLabel (pop xs) d (o+i) (w.x (t+1) i) := by
  have eq (j : ℤ) (hj : l-1 ≤ j) (h' : j ≤ r) :
      desc xs (o+j) ↔ w.x t (j+1) < w.x t j := by
    have ha := matchesAt j (mem_Icc.mpr ⟨hj, by omega⟩)
    have hb := matchesAt (j+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [← add_assoc] at hb
    exact ha.desc_iff hb hd
  have lo := (matchesAt l (mem_Icc.mpr ⟨by omega,by omega⟩)).1
  have left : ¬desc xs (↑(o+l).toNat-1) := by
    rw [show (↑(o+l).toNat : ℤ)-1 = o+(l-1) by omega, eq _ le_rfl (by omega), sub_add_cancel]
    exact not_lt.mpr run.left.le
  have right : ¬desc xs (↑(o+r).toNat) := by
    rw [show (↑(o+r).toNat : ℤ) = o+r by omega, eq _ (by omega) le_rfl]
    exact not_lt.mpr run.right.le
  have mid (j : ℕ) (ha : (o+l).toNat ≤ j) (hb : j < (o+r).toNat) : desc xs j := by
    have he := (eq ((j:ℤ)-o) (by omega) (by omega)).mpr (run.dec _ (by omega) (by omega))
    rwa [show o + (j-o) = j by omega] at he
  obtain ⟨_,v,hv,_⟩ := matchesAt r (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hr := (List.getElem?_eq_some_iff.mp hv).choose
  obtain ⟨_,a,ha,he⟩ := matchesAt (l+r-i) (mem_Icc.mpr ⟨by omega,by omega⟩)
  refine ⟨by omega,a,?_,he.trans (w.flip _ _ _ _ run hli hir).symm⟩
  rw [pop_run xs _ _ _ (by omega) (by omega) hr left right mid,
    show (o+l).toNat + (o+r).toNat - (o+i).toNat = (o+(l+r-i)).toNat by omega]
  exact ha

def Exhausts (w : ThresholdLine) (π : ∀ n, Equiv.Perm (Fin n)) (o : ℕ → ℤ) : Prop :=
  ∃ d : ℕ → ℕ → ℝ, (∀ n, StrictMono (d n)) ∧
    ∀ i, ∀ᶠ n : ℕ in atTop, AtLabel (input (π n)) (d n) (o n+i) (w.x 0 i)

theorem pivot_eventually
    (w : ThresholdLine) (π : ∀ n, Equiv.Perm (Fin n)) (o : ℕ → ℤ)
    (he : Exhausts w π o) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, o n ∈ pivotCuts (desc (row (input (π n)) r)) (cuts n) ↔ w.Center r 0 := by
  obtain ⟨d,hd,h⟩ := he
  have agree (t : ℕ) (i : ℤ) :
      ∀ᶠ n : ℕ in atTop, AtLabel (row (input (π n)) t) (d n) (o n+i) (w.x t i) := by
    induction t generalizing i with
    | zero => exact h i
    | succ t ih =>
      obtain ⟨a,b,hr,ha,hb⟩ := w.cover t i
      have hg : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc (a-1) (b+1),
          AtLabel (row (input (π n)) t) (d n) (o n+j) (w.x t j) :=
        ((Icc (a-1) (b+1)).eventually_all).mpr (fun j _ => ih j)
      filter_upwards [hg] with n hn
      exact extend_run w hr ha hb _ _ _ (hd n) hn
  have eq (i : ℤ) : ∀ᶠ n : ℕ in atTop,
      desc (row (input (π n)) r) (o n+i) ↔ w.down r i := by
    filter_upwards [agree r i, agree r (i+1)] with n a b
    rw [← add_assoc] at b
    exact a.desc_iff b (hd n)
  filter_upwards [eq (0-1),eq 0] with n a b
  rw [← add_sub_assoc, add_zero] at a
  rw [add_zero] at b
  classical
  rw [pivotCuts, mem_filter]
  constructor
  · exact fun q => ⟨a.mp q.2.1,b.mp q.2.2⟩
  · intro c
    have hd' := b.mpr c.2
    exact ⟨by simpa only [row_length] using desc_mem_cuts hd', a.mpr c.1, hd'⟩

end PopStack
end
