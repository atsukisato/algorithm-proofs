module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Certificates from the smallest terminal acceptance set

At each depth all branches share the same reservoir for future stages.
A path is specified by its deletion sets alone. The update function uses
the fixed order on each such set, so a certificate need not encode any
within-block order or the alternatives that were not chosen.
-/

namespace AMQ.Terminal

noncomputable section
open scoped Classical
open Finset Real

variable {u b d h k m : ℕ} {τ : Type}

/-- A reservoir of h levels of b alternative deletion blocks. -/
def R (u b d : ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => (Fin b → Fin d → Fin u) × R u b d h

def head (r : R u b d (h+1)) : Fin b → Fin d → Fin u := r.1

def rest (r : R u b d (h+1)) : R u b d h := r.2

def block (r : R u b d (h+1)) (a : Fin b) : Finset (Fin u) :=
  univ.image (head r a)

def position (b d h : ℕ) :
    (Fin (h*(b*d)) ⊕ Fin b × Fin d) ≃ Fin ((h+1)*(b*d)) :=
  ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (Nat.succ_mul _ _).symm)

/-- Future labels first, followed by the current alternative blocks. -/
def flat : {h : ℕ} → R u b d h → Fin (h*(b*d)) → Fin u
  | 0, _, i => Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
  | h+1, r, i => Sum.elim (flat (rest r)) (fun a => head r a.1 a.2)
      ((position b d h).symm i)

theorem flat_rest (r : R u b d (h+1)) (i : Fin (h*(b*d))) :
    flat r (position b d h (.inl i)) = flat (rest r) i := by
  rw [flat, Equiv.symm_apply_apply]; rfl

theorem flat_head (r : R u b d (h+1)) (a : Fin b × Fin d) :
    flat r (position b d h (.inr a)) = head r a.1 a.2 := by
  rw [flat, Equiv.symm_apply_apply]; rfl

/-- Assemble the reservoir directly from an ordered sample. -/
def unflat : {h : ℕ} → (Fin (h*(b*d)) → Fin u) → R u b d h
  | 0, _ => ()
  | h+1, v => (fun a j => v (position b d h (.inr (a,j))),
      unflat (fun i => v (position b d h (.inl i))))

@[simp] theorem flat_unflat (v : Fin (h*(b*d)) → Fin u) :
    flat (unflat v) = v := by
  induction h with
  | zero =>
    funext i
    exact Fin.elim0 (Fin.cast (Nat.zero_mul _) i)
  | succ h ih =>
    funext i
    obtain ⟨j,rfl⟩ := (position b d h).surjective i
    rcases j with j | j
    · rw [flat_rest, unflat]
      exact congrFun (ih (fun i => v (position b d h (.inl i)))) j
    · rw [flat_head, unflat]; rfl

@[simp] theorem unflat_flat (r : R u b d h) : unflat (flat r) = r := by
  induction h with
  | zero =>
    rw [unflat]
    exact Subsingleton.elim (α := Unit) _ _
  | succ h ih =>
    rw [unflat]
    simp only [flat_head, flat_rest, ih]
    rfl

def flatEquiv (u b d h : ℕ) : R u b d h ≃ (Fin (h*(b*d)) → Fin u) :=
  ⟨flat, unflat, unflat_flat, flat_unflat⟩

structure Valid (S : Finset (Fin u)) (r : R u b d h) : Prop where
  inj : Function.Injective (flat r)
  mem : ∀ i, flat r i ∈ S

namespace Valid

variable {S : Finset (Fin u)} {r : R u b d (h+1)}

theorem tail (hr : Valid S r) : Valid S (rest r) := by
  constructor
  · intro i j he
    rw [← flat_rest, ← flat_rest] at he
    exact Sum.inl.inj ((position b d h).injective (hr.inj he))
  · intro i
    rw [← flat_rest]
    exact hr.mem _

theorem head_inj (hr : Valid S r) :
    Function.Injective (fun a : Fin b × Fin d => head r a.1 a.2) := by
  intro i j he
  have he' : flat r (position b d h (.inr i)) = flat r (position b d h (.inr j)) := by
    rw [flat_head, flat_head]
    exact he
  exact Sum.inr.inj ((position b d h).injective (hr.inj he'))

theorem head_mem (hr : Valid S r) (a : Fin b) (i : Fin d) :
    head r a i ∈ S \ univ.image (flat (rest r)) := by
  have he := flat_head r (a,i)
  rw [← show flat r (position b d h (.inr (a,i))) = head r a i from he]
  refine mem_sdiff.mpr ⟨hr.mem _, ?_⟩
  intro hx
  obtain ⟨j,_,hj⟩ := mem_image.mp hx
  rw [← flat_rest] at hj
  cases (position b d h).injective (hr.inj hj)

theorem block_ok (hr : Valid S r) (a : Fin b) :
    block r a ⊆ S ∧ (block r a).card = d := by
  have hi : Function.Injective (head r a) :=
    fun i j he => (Prod.mk.inj (hr.head_inj (a₁ := (a,i)) (a₂ := (a,j)) he)).2
  unfold block
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  exact ⟨image_subset_iff.mpr (fun j _ => (mem_sdiff.mp (hr.head_mem a j)).1), rfl⟩

end Valid

def fresh (z : Fin k → Fin d → Fin u) (h : ℕ) (hk : h+1 ≤ k) :=
  z ⟨k-(h+1),by omega⟩

theorem choices (hb : 0 < b) : (univ : Finset (Fin b)).Nonempty :=
  ⟨⟨0,hb⟩, mem_univ _⟩

def least (v : Fin b → ℝ) : ℝ :=
  if hb : 0 < b then univ.inf' (choices hb) v else 0

theorem least_le (v : Fin b → ℝ) (i : Fin b) : least v ≤ v i := by
  rw [least, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
  exact inf'_le _ (mem_univ _)

theorem least_attained (v : Fin b → ℝ) (hb : 0 < b) : ∃ i, least v = v i := by
  rw [least, dite_eq_left hb]
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (choices hb) v
  exact ⟨i,hi⟩

variable (A : τ → Fin (2^m) → Finset (Fin u))
    (advance : τ → Fin (2^m) → Finset (Fin u) → (Fin d → Fin u) → Fin (2^m))
    (K H P : ℝ) (t : τ)

/-- The minimum path cost, with an immediate penalty when the acceptance
cap is crossed. -/
def minCost (f : Fin (2^m)) (z : Fin k → Fin d → Fin u) :
    {h : ℕ} → R u b d h → h ≤ k → ℝ
  | 0, _, _ => if K < (A t f).card then P else (A t f).card / H - 1
  | h+1, r, hk =>
    if K < (A t f).card then P else
      least fun a => minCost (advance t f (block r a) (fresh z h hk)) z
        (rest r) (Nat.le_of_succ_le hk)

/-- The cost when choosing a uniform branch at each stage. -/
def avgCost (f : Fin (2^m)) (z : Fin k → Fin d → Fin u) :
    {h : ℕ} → R u b d h → h ≤ k → ℝ
  | 0, _, _ => if K < (A t f).card then P else (A t f).card / H - 1
  | h+1, r, hk =>
    if K < (A t f).card then P else
      (∑ a, avgCost (advance t f (block r a) (fresh z h hk)) z
        (rest r) (Nat.le_of_succ_le hk)) / b

/-- The labels that pass the acceptance test now and at every descendant
on every path along which they have not been deleted. -/
def Safe (f : Fin (2^m)) (z : Fin k → Fin d → Fin u) :
    {h : ℕ} → R u b d h → h ≤ k → Finset (Fin u)
  | 0, _, _ => A t f
  | h+1, r, hk =>
    (A t f).filter fun x => ∀ a, x ∈ block r a ∨
      x ∈ Safe (advance t f (block r a) (fresh z h hk)) z (rest r) (Nat.le_of_succ_le hk)

/-- Every insertion is safe throughout its entire remaining subtree. -/
def FreshOK (f : Fin (2^m)) (z : Fin k → Fin d → Fin u) :
    {h : ℕ} → R u b d h → h ≤ k → Prop
  | 0, _, _ => True
  | h+1, r, hk => ∀ a,
    let g := advance t f (block r a) (fresh z h hk)
    (∀ j, fresh z h hk j ∈ Safe A advance t g z (rest r) (Nat.le_of_succ_le hk)) ∧
      FreshOK g z (rest r) (Nat.le_of_succ_le hk)

/-- Replay a certificate without consulting the reservoir. -/
def finish (f : Fin (2^m)) (z : Fin k → Fin d → Fin u) :
    {h : ℕ} → (Fin h → Finset (Fin u)) → h ≤ k → Fin (2^m)
  | 0, _, _ => f
  | h+1, E, hk =>
    finish (advance t f (E 0) (fresh z h hk)) z (fun i => E i.succ) (Nat.le_of_succ_le hk)

variable (f : Fin (2^m)) (z : Fin k → Fin d → Fin u)

/-- A certificate is evaluated by intersecting with the current acceptance
set, even on inputs not produced by a reservoir path. -/
def V (E : Fin h → Finset (Fin u)) (hk : h ≤ k) : Finset (Fin u) :=
  A t f ∩ (A t (finish advance t f z E hk) ∪ univ.biUnion E)

theorem V_subset (E : Fin h → Finset (Fin u)) (hk : h ≤ k) :
    V A advance t f z E hk ⊆ A t f := inter_subset_left

theorem safe_subset (r : R u b d h) (hk : h ≤ k) :
    Safe A advance t f z r hk ⊆ A t f := by
  cases h with
  | zero => rw [Safe]
  | succ h => rw [Safe]; exact filter_subset _ _

theorem minCost_le_child (r : R u b d (h+1)) (hk : h+1 ≤ k)
    (hc : (A t f).card ≤ K) (a : Fin b) :
    minCost A advance K H P t f z r hk ≤
      minCost A advance K H P t (advance t f (block r a) (fresh z h hk))
        z (rest r) (Nat.le_of_succ_le hk) := by
  rw [minCost, ite_eq_right (not_lt.mpr hc)]
  exact least_le _ a

theorem minCost_le_avg (r : R u b d h) (hk : h ≤ k) (hb : 0 < b) :
    minCost A advance K H P t f z r hk ≤ avgCost A advance K H P t f z r hk := by
  induction h generalizing f with
  | zero => rw [minCost,avgCost]
  | succ h ih =>
    rw [avgCost]
    split
    · next hi => rw [minCost, ite_eq_left hi]
    · next hi =>
      rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
      let c := minCost A advance K H P t f z r hk
      have hsum : c * b = ∑ _i : Fin b, c := by simp [mul_comm]
      rw [hsum]
      refine sum_le_sum fun i _ => ?_
      exact (minCost_le_child A advance K H P t f z r hk (le_of_not_gt hi) i).trans
        (ih _ _ _)

theorem minCost_lower (r : R u b d h) (hk : h ≤ k) (hb : 0 < b)
    (hH : 0 < H) (hP : -1 ≤ P) :
    -1 ≤ minCost A advance K H P t f z r hk := by
  induction h generalizing f with
  | zero =>
    rw [minCost]
    split
    · exact hP
    · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (A t f).card) hH.le]
  | succ h ih =>
    rw [minCost]
    split
    · exact hP
    · obtain ⟨a,ha⟩ := least_attained (fun a =>
        minCost A advance K H P t (advance t f (block r a) (fresh z h hk))
          z (rest r) (Nat.le_of_succ_le hk)) hb
      rw [ha]
      exact ih _ _ _

theorem avgCost_lower (r : R u b d h) (hk : h ≤ k) (hb : 0 < b)
    (hH : 0 < H) (hP : -1 ≤ P) :
    -1 ≤ avgCost A advance K H P t f z r hk :=
  (minCost_lower A advance K H P t f z r hk hb hH hP).trans
    (minCost_le_avg A advance K H P t f z r hk hb)

theorem avgCost_step (r : R u b d (h+1)) (hk : h+1 ≤ k)
    (hc : (A t f).card ≤ K) :
    avgCost A advance K H P t f z r hk =
    (∑ a, avgCost A advance K H P t (advance t f (block r a) (fresh z h hk))
      z (rest r) (Nat.le_of_succ_le hk)) / b := by
  rw [avgCost, ite_eq_right (not_lt.mpr hc)]

/-- A minimizing replay needs just the sets on one path, even though
the simultaneous acceptance test quantifies over all paths. -/
theorem minimizing_path (r : R u b d h) (hk : h ≤ k) (hb : 0 < b)
    {S : Finset (Fin u)} (hr : Valid S r) :
    ∃ E : Fin h → Finset (Fin u),
      (∀ i, E i ⊆ S ∧ (E i).card = d) ∧
      Safe A advance t f z r hk ⊆ V A advance t f z E hk ∧
      (minCost A advance K H P t f z r hk = P ∨
       minCost A advance K H P t f z r hk =
         (A t (finish advance t f z E hk)).card / H - 1) := by
  induction h generalizing f with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
    · rw [Safe, V, finish]
      exact subset_inter (Subset.refl _) subset_union_left
    · rw [minCost, finish]
      split <;> simp
  | succ h ih =>
    let next := fun a => advance t f (block r a) (fresh z h hk)
    obtain ⟨a,ha⟩ := least_attained (fun a =>
      minCost A advance K H P t (next a) z (rest r) (Nat.le_of_succ_le hk)) hb
    obtain ⟨E,hE,hs,hc⟩ := ih (next a) (rest r) (Nat.le_of_succ_le hk) hr.tail
    let D : Fin (h+1) → Finset (Fin u) := Fin.cons (block r a) E
    have hd : D 0 = block r a := Fin.cons_zero _ _
    have hd' (i : Fin h) : D i.succ = E i := Fin.cons_succ _ _ _
    have hf : finish advance t f z D hk =
        finish advance t (next a) z E (Nat.le_of_succ_le hk) := by
      rw [finish, hd, show (fun i : Fin h => D i.succ) = E from funext hd']
    refine ⟨D, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hd]; exact hr.block_ok _
      | succ i => rw [hd']; exact hE i
    · intro x hx
      rw [Safe] at hx
      obtain ⟨hx,hall⟩ := mem_filter.mp hx
      rw [V,hf]
      refine mem_inter.mpr ⟨hx,?_⟩
      rcases hall a with hx' | hx'
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨0,mem_univ _,by rw [hd]; exact hx'⟩)
      · obtain ⟨_,hm⟩ := mem_inter.mp (hs hx')
        rcases mem_union.mp hm with hx'' | hx''
        · exact mem_union_left _ hx''
        · obtain ⟨i,_,hm⟩ := mem_biUnion.mp hx''
          exact mem_union_right _
            (mem_biUnion.mpr ⟨i.succ,mem_univ _,by rw [hd']; exact hm⟩)
    · rw [minCost, hf]
      split
      · exact .inl rfl
      · unfold next at ha
        rw [ha]
        exact hc

theorem V_card (E : Fin h → Finset (Fin u)) (hk : h ≤ k)
    (he : ∀ i, (E i).card = d) :
    (V A advance t f z E hk).card ≤ (A t (finish advance t f z E hk)).card + h*d := by
  apply (card_le_card inter_subset_right).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  simp [he]

/-- The certificate includes the replay endpoint and the deleted keys,
then intersects with current acceptance. On overflow the current cap
alone pays for the entire certificate alphabet. -/
theorem certificate (r : R u b d h) (hk : h ≤ k) (hb : 0 < b)
    {S : Finset (Fin u)} (hr : Valid S r) (hs : S ⊆ Safe A advance t f z r hk)
    (hne : S.Nonempty) (hc : (A t f).card ≤ K) (hH : 0 < H)
    (hP : log K - log H ≤ P) :
    ∃ E : Fin h → Finset (Fin u),
      (∀ i, E i ⊆ A t f ∧ (E i).card = d) ∧
      S ⊆ V A advance t f z E hk ∧
      log (V A advance t f z E hk).card ≤
        log H + minCost A advance K H P t f z r hk + h*d/H := by
  obtain ⟨E,hE,hs',hcost⟩ := minimizing_path A advance K H P t f z r hk hb hr
  have hsub := hs.trans hs'
  have hp : (0 : ℝ) < (V A advance t f z E hk).card :=
    by exact_mod_cast card_pos.mpr (hne.mono hsub)
  have hroot := hs.trans (safe_subset A advance t f z r hk)
  refine ⟨E,fun i => ⟨(hE i).1.trans hroot,(hE i).2⟩,hsub,?_⟩
  rcases hcost with he | he
  · rw [he]
    have hv : ((V A advance t f z E hk).card : ℝ) ≤ K :=
      (Nat.cast_le.mpr (card_le_card (V_subset A advance t f z E hk))).trans hc
    have hpos : 0 ≤ (h : ℝ) * d / H := by positivity
    linarith only [log_le_log hp hv,hP,hpos]
  · rw [he]
    have hlog := log_le_sub_one_of_pos (div_pos hp hH)
    rw [log_div hp.ne' hH.ne'] at hlog
    have hsize := Nat.cast_le (α := ℝ) |>.mpr
      (V_card A advance t f z E hk (fun i => (hE i).2))
    rw [Nat.cast_add, Nat.cast_mul] at hsize
    have hd := div_le_div_of_nonneg_right hsize hH.le
    rw [add_div] at hd
    linarith only [hlog,hd]

end
end AMQ.Terminal
