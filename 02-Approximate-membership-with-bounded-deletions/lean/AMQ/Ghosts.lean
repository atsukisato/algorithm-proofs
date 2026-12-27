module

public import AMQ.Fingerprint
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# One-time compression of a fingerprint multiset

The support is replaced by a covering block. The extra accepted values
(ghosts) stay fixed, even if a key present at compression is later deleted.
The first time the threshold is reached depends only on the update history.
-/

namespace AMQ.Ghosts

open Fingerprint

variable {u M n t r d D : ℕ} {ε : ℝ}

/-- A deterministic choice of one covering block for each small support. -/
structure Blocks (M t r : ℕ) where
  family : ℕ → Finset (Finset (Fin M))
  pick : Finset (Fin M) → Finset (Fin M)
  covers : ∀ A, A.card ≤ t → A ⊆ pick A
  chosen : ∀ A, A.card ≤ t → pick A ∈ family A.card
  size : ∀ a ≤ t, ∀ P ∈ family a, P.card = r

variable (C : Blocks M t r)

/-- The last three fields store repeated hashes, deleted ranks and new hashes. -/
structure Packed (M : ℕ) where
  a : ℕ
  block : Finset (Fin M)
  extra : Multiset (Fin M)
  removed : Multiset (Fin M)
  fresh : Multiset (Fin M)

def Packed.values (p : Packed M) :=
  (p.block.val - p.removed) + p.extra + p.fresh

def Packed.ins (p : Packed M) (v : Fin M) : Packed M :=
  { p with fresh := v ::ₘ p.fresh }

def Packed.del (p : Packed M) (v : Fin M) : Packed M :=
  if v ∈ p.fresh then { p with fresh := p.fresh.erase v }
  else if v ∈ p.extra then { p with extra := p.extra.erase v }
  else { p with removed := v ::ₘ p.removed }

theorem Packed.values_ins (p : Packed M) (v : Fin M) :
    (p.ins v).values = v ::ₘ p.values := Multiset.add_cons _ _ _

theorem Packed.values_del (p : Packed M) (v : Fin M) :
    (p.del v).values = p.values.erase v := by
  unfold del
  split
  · exact (Multiset.erase_add_right_pos _ ‹_›).symm
  · rename_i hf
    split
    · rename_i he
      unfold values
      rw [Multiset.erase_add_left_neg _ hf, Multiset.erase_add_right_pos _ he]
    · rename_i he
      unfold values
      rw [Multiset.erase_add_left_neg _ hf, Multiset.erase_add_left_neg _ he,
        ← Multiset.sub_singleton, ← Multiset.sub_add_eq_sub_sub]
      simp [add_comm p.removed]

/-- Size and alphabet constraints on the three auxiliary multisets. -/
structure Fits (k d : ℕ) (p : Packed M) : Prop where
  support : p.a ≤ t
  choice : p.block ∈ C.family p.a
  duplicates : p.extra.card + p.a ≤ t
  deletions : p.removed.card ≤ d
  later : p.fresh.card + t ≤ k + d
  extra_mem : ∀ v ∈ p.extra, v ∈ p.block
  removed_mem : ∀ v ∈ p.removed, v ∈ p.block

variable {C} {k : ℕ} {p : Packed M}

theorem Fits.ins (hf : Fits C k d p) (v : Fin M) :
    Fits C (k+1) d (p.ins v) := by
  refine ⟨hf.support, hf.choice, hf.duplicates, hf.deletions, ?_, hf.extra_mem, hf.removed_mem⟩
  simpa [Packed.ins, add_assoc, add_comm, add_left_comm] using Nat.succ_le_succ hf.later

theorem Fits.del (hf : Fits C k d p) (v : Fin M) (hv : v ∈ p.values) :
    Fits C (k-1) (d+1) (p.del v) := by
  have hl := hf.later
  unfold Packed.del
  split
  · refine ⟨hf.support, hf.choice, hf.duplicates, Nat.le_succ_of_le hf.deletions, ?_,
      hf.extra_mem, hf.removed_mem⟩
    have hc := Multiset.card_le_card (Multiset.erase_le v p.fresh)
    dsimp
    omega
  · rename_i hy
    split
    · refine ⟨hf.support, hf.choice, ?_, Nat.le_succ_of_le hf.deletions, ?_,
        fun w hw => hf.extra_mem w (Multiset.mem_of_le (Multiset.erase_le v _) hw), hf.removed_mem⟩
      · exact (Nat.add_le_add_right (Multiset.card_le_card (Multiset.erase_le v _)) _).trans
          hf.duplicates
      · dsimp; omega
    · rename_i he
      refine ⟨hf.support, hf.choice, hf.duplicates, ?_, ?_, hf.extra_mem, ?_⟩
      · simpa using Nat.succ_le_succ hf.deletions
      · dsimp; omega
      · intro w hw
        rcases Multiset.mem_cons.mp hw with rfl | h
        · exact Multiset.mem_of_le (Multiset.sub_le_self _ _)
            (((Multiset.mem_add.mp ((Multiset.mem_add.mp hv).resolve_right hy))).resolve_right he)
        · exact hf.removed_mem w h

variable (C)

def compress (s : Multiset (Fin M)) : Packed M :=
  ⟨s.toFinset.card, C.pick s.toFinset, s - s.toFinset.val, 0, 0⟩

def ghosts (A : Finset (Fin M)) : Finset (Fin M) := C.pick A \ A

theorem compress_eq {s : Multiset (Fin M)} (hs : s.card = t) :
    (compress C s).values = s + (ghosts C s.toFinset).val := by
  have hle : s.toFinset.val ≤ s := by rw [Multiset.toFinset_val]; exact s.dedup_le
  have hcov := Finset.val_le_iff.mpr (C.covers s.toFinset ((Multiset.card_le_card hle).trans hs.le))
  simp only [Packed.values, compress, ghosts, Multiset.sub_zero, add_zero, Finset.sdiff_val]
  calc
    _ = (C.pick s.toFinset).val - s.toFinset.val + (s.toFinset.val + (s - s.toFinset.val)) := by
      rw [← add_assoc, Multiset.sub_add_cancel hcov]
    _ = _ := by rw [add_comm s.toFinset.val, Multiset.sub_add_cancel hle, add_comm]

theorem compress_fits {s : Multiset (Fin M)} (hs : s.card = t) (d : ℕ) :
    Fits C t d (compress C s) := by
  have hle : s.toFinset.val ≤ s := by rw [Multiset.toFinset_val]; exact s.dedup_le
  have hc : s.toFinset.card ≤ t := (Multiset.card_le_card hle).trans hs.le
  refine ⟨hc, C.chosen _ hc, ?_, by simp [compress], by simp [compress], ?_, by simp [compress]⟩
  · have h := congrArg Multiset.card (Multiset.sub_add_cancel hle)
    rw [Multiset.card_add, hs] at h
    exact h.le
  · intro v hv
    exact C.covers _ hc (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
      (Multiset.sub_le_self _ _) hv))

/-- The logical representation, before restricting to reachable states. -/
abbrev State (M : ℕ) := Multiset (Fin M) ⊕ Packed M

def values : State M → Multiset (Fin M)
  | .inl s => s
  | .inr p => p.values

def machine (u : ℕ) : Machine u (Fin u → Fin M) (State M) where
  init _ := .inl 0
  step h q op := match q, op with
    | .inl s, .ins x =>
      let s' := h x ::ₘ s
      if s'.card = t then .inr (compress C s') else .inl s'
    | .inl s, .del x => .inl (s.erase (h x))
    | .inr p, .ins x => .inr (p.ins (h x))
    | .inr p, .del x => .inr (p.del (h x))
  query h q x := decide (h x ∈ values q)

variable {w : List (Update u)} {S : Finset (Fin u)}

/-- Pick a covering block once and for all for each possible input support. -/
noncomputable def blocksOfCovers (family : ℕ → Finset (Finset (Fin M)))
    (h : ∀ a ≤ t, Covers Finset.univ a r (family a)) : Blocks M t r := by
  classical
  have hex (A : Finset (Fin M)) (ha : A.card ≤ t) : ∃ P ∈ family A.card, A ⊆ P :=
    (h A.card ha).2 _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
  refine ⟨family, fun A => if ha : A.card ≤ t then (hex A ha).choose else ∅, ?_, ?_, ?_⟩
  · intro A ha
    rw [dite_eq_left ha]
    exact (hex A ha).choose_spec.2
  · intro A ha
    rw [dite_eq_left ha]
    exact (hex A ha).choose_spec.1
  · intro a ha P hP
    exact (Finset.mem_powersetCard.mp ((h a ha).1 hP)).2

/-- The set T at compression is fixed *before* quantifying over the tape h.
This order is essential to the probability estimate. -/
theorem invariant (ht : 0 < t) (hw : Legal n D w S d) :
    (S.card < t ∧ ∀ h, (machine C u).run h w = .inl (S.val.map h)) ∨
    (∃ T : Finset (Fin u), T.card = t ∧ ∀ h, ∃ p : Packed M,
      (machine C u).run h w = .inr p ∧ Fits C S.card d p ∧
      p.values = S.val.map h + (ghosts C (T.image h)).val) := by
  induction hw with
  | empty =>
    left
    refine ⟨ht, fun h => ?_⟩
    simp [Machine.run, machine]
  | @ins w S d x _ hx _ ih =>
    have hc := Finset.card_insert_of_notMem hx
    have hi (h : Fin u → Fin M) :
        (insert x S).val.map h = h x ::ₘ S.val.map h := by
      rw [Finset.insert_val_of_notMem hx, Multiset.map_cons]
    rcases ih with ⟨hlt,he⟩ | ⟨T,hT,he⟩
    · by_cases hsize : (insert x S).card = t
      · right
        refine ⟨insert x S, hsize, fun h => ?_⟩
        have hs : ((insert x S).val.map h).card = t := by simpa only [Multiset.card_map, Finset.card_val] using hsize
        refine ⟨compress C ((insert x S).val.map h), ?_, ?_, ?_⟩
        · rw [Machine.run, he]
          change (if (h x ::ₘ S.val.map h).card = t then
            Sum.inr (compress C (h x ::ₘ S.val.map h)) else Sum.inl (h x ::ₘ S.val.map h)) = _
          rw [← hi, ite_eq_left hs]
        · rw [hsize]
          exact compress_fits C hs d
        · rw [compress_eq C hs, Multiset.toFinset_map, Finset.val_toFinset]
      · left
        refine ⟨by omega, fun h => ?_⟩
        rw [Machine.run, he]
        change (if (h x ::ₘ S.val.map h).card = t then
          Sum.inr (compress C (h x ::ₘ S.val.map h)) else Sum.inl (h x ::ₘ S.val.map h)) = _
        rw [← hi, ite_eq_right (by simpa only [Multiset.card_map, Finset.card_val] using hsize)]
    · right
      refine ⟨T, hT, fun h => ?_⟩
      obtain ⟨p,hr,hf,hv⟩ := he h
      refine ⟨p.ins (h x), ?_, ?_, ?_⟩
      · rw [Machine.run, hr]; rfl
      · rw [hc]; exact hf.ins _
      · rw [Packed.values_ins, hv, hi, Multiset.cons_add]
  | @del w S d x _ hx _ ih =>
    have hd (h : Fin u → Fin M) :
        (S.erase x).val.map h = (S.val.map h).erase (h x) := by
      rw [Finset.erase_val, Multiset.map_erase_of_mem h S.val hx]
    rcases ih with ⟨hlt,he⟩ | ⟨T,hT,he⟩
    · left
      refine ⟨lt_of_le_of_lt Finset.card_erase_le hlt, fun h => ?_⟩
      rw [Machine.run, he, hd]; rfl
    · right
      refine ⟨T, hT, fun h => ?_⟩
      obtain ⟨p,hr,hf,hv⟩ := he h
      have hm : h x ∈ S.val.map h := Multiset.mem_map_of_mem h hx
      refine ⟨p.del (h x), ?_, ?_, ?_⟩
      · rw [Machine.run, hr]; rfl
      · rw [Finset.card_erase_of_mem hx]
        exact hf.del _ (by rw [hv]; exact Multiset.mem_add.mpr (.inl hm))
      · rw [Packed.values_del, hv, hd, Multiset.erase_add_left_pos _ hm]

theorem reachable (ht : 0 < t) (hw : Legal n D w S d) (h : Fin u → Fin M) :
    (∃ s : Multiset (Fin M), (machine C u).run h w = .inl s ∧ s.card ≤ t) ∨
    (∃ p : Packed M, (machine C u).run h w = .inr p ∧ Fits C S.card d p) := by
  rcases invariant C ht hw with ⟨hS,he⟩ | ⟨T,hT,he⟩
  · exact .inl ⟨_, he h, by simpa using hS.le⟩
  · obtain ⟨p,hr,hf,_⟩ := he h
    exact .inr ⟨p,hr,hf⟩

/-- If the queried key was present at compression then its fingerprint
cannot be a ghost. Otherwise changing its hash preserves the block.
The current set S is fixed and excludes x in both cases. -/
theorem hits (T : Finset (Fin u)) {x : Fin u} (hx : x ∉ S)
    (h : Fin u → Fin M) (z : Fin M) :
    let g := Function.update h x z
    g x ∈ S.val.map g + (ghosts C (T.image g)).val →
      z ∈ S.image h ∪ C.pick (T.image h) := by
  intro g hmem
  have he : g x = z := Function.update_self _ _ _
  rw [Finset.mem_union]
  rcases Multiset.mem_add.mp hmem with hm | hm
  · left
    rw [← he, ← image_update hx h z]
    exact (show g x ∈ S.image g from by
      simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_image] using hm)
  · have hghost : g x ∈ C.pick (T.image g) ∧ g x ∉ T.image g := Finset.mem_sdiff.mp hm
    by_cases hxT : x ∈ T
    · exact False.elim (hghost.2 (Finset.mem_image_of_mem g hxT))
    · right
      rw [← he, ← image_update hxT h z]
      exact hghost.1

theorem correct (u n D : ℕ) (ht : 0 < t) (hM : 0 < M) (hε : ((n : ℝ) + r) / M ≤ ε) :
    Correct n D ε (machine C u) weight := by
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hT : (0 : ℝ) < Fintype.card (Fin u → Fin M) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr hT.le, ?_, ?_, ?_⟩
  · simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hT.ne']
  · intro w S d hw x hx h
    change decide (h x ∈ values _) = true
    rw [decide_eq_true_eq]
    have hm : h x ∈ S.val.map h := Multiset.mem_map_of_mem h hx
    rcases invariant C ht hw with ⟨_,he⟩ | ⟨T,_,he⟩
    · rw [he h]
      exact hm
    · obtain ⟨p,hr,_,hv⟩ := he h
      rw [hr, values, hv]
      exact Multiset.mem_add.mpr (.inl hm)
  · intro w S d hw x hx
    have hε' : ((n + r : ℕ) : ℝ) / M ≤ ε := by simpa using hε
    apply le_trans _ hε'
    rcases invariant C ht hw with ⟨_,he⟩ | ⟨T,hsize,he⟩
    · refine exchange_bound x (fun h => (machine C u).query h ((machine C u).run h w) x)
        (fun h => S.image h) hM ?_ ?_
      · intro h z
        rw [he]
        change decide (_ ∈ values _) = true → _
        rw [decide_eq_true_eq, values]
        simp only [Multiset.mem_map, Finset.mem_val, ← Finset.mem_image]
        rw [image_update hx, Function.update_self]
        exact id
      · intro h
        exact Finset.card_image_le.trans (hw.card_le.trans (Nat.le_add_right _ _))
    · refine exchange_bound x (fun h => (machine C u).query h ((machine C u).run h w) x)
        (fun h => S.image h ∪ C.pick (T.image h)) hM ?_ ?_
      · intro h z
        obtain ⟨p,hr,_,hv⟩ := he (Function.update h x z)
        rw [hr]
        change decide (_ ∈ values _) = true → _
        rw [decide_eq_true_eq, values, hv]
        exact hits C T hx h z
      · intro h
        have hc : (T.image h).card ≤ t := Finset.card_image_le.trans hsize.le
        exact (Finset.card_union_le _ _).trans
          (Nat.add_le_add (Finset.card_image_le.trans hw.card_le)
            (C.size _ hc _ (C.chosen _ hc)).le)

end AMQ.Ghosts
