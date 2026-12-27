module

public import AMQ.CountingBound

@[expose] public section

/-!
# Replaying a legal path

Each edge deletes one block and inserts a fresh block of the same size.
We use the error guarantee on histories determined independently of the tape.
-/

namespace AMQ

open Finset

variable {u n D d : ℕ} {Tape State : Type} {ε : ℝ}
    {M : Machine u Tape State} {μ : Tape → ℝ}
    {w : List (Update u)} {S : Finset (Fin u)}

/-- Acceptance in an arbitrary fixed subuniverse for a real input history.
The history is chosen before the tape. -/
theorem Correct.expected_in [Fintype Tape] (h : Correct n D ε M μ) (he : 0 ≤ ε)
    (hw : Legal n D w S d) (V : Finset (Fin u)) :
    ∑ t, μ t * ((M.accepted t (M.run t w)) ∩ V).card ≤ n + ε * V.card := by
  have hkey (x : Fin u) :
      (∑ t, if M.query t (M.run t w) x then μ t else 0) ≤
      (if x ∈ S then (1 : ℝ) else 0) + ε := by
    by_cases hx : x ∈ S
    · simp only [hx, h.accepts hw hx, ↓reduceIte, h.total]
      linarith
    · simpa [hx] using h.error hw hx
  have hs := sum_le_sum (s := V) (fun x _ => hkey x)
  rw [sum_comm, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul] at hs
  have ht : ((V.filter (· ∈ S)).card : ℝ) ≤ n :=
    Nat.cast_le.mpr ((card_le_card (show V.filter (· ∈ S) ⊆ S from
      fun _ hx => (mem_filter.mp hx).2)).trans hw.card_le)
  have hfilter (t : Tape) :
      M.accepted t (M.run t w) ∩ V = V.filter (fun x => M.query t (M.run t w) x) := by
    ext x; simp [Machine.accepted, and_comm]
  simp_rw [hfilter, ← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  linarith

namespace Replay

/-- Every list in a path, including the path itself, is newest first. -/
structure Edge (u : ℕ) where
  old : List (Fin u)
  fresh : List (Fin u)

def Edge.ops (e : Edge u) : List (Update u) :=
  e.fresh.map Update.ins ++ e.old.map Update.del

def dropped (p : List (Edge u)) := (p.flatMap Edge.old).toFinset

def added (p : List (Edge u)) := (p.flatMap Edge.fresh).toFinset

/-- The distinctness hypotheses are needed only along individual paths. -/
structure Valid (S : Finset (Fin u)) (p : List (Edge u)) : Prop where
  balanced : ∀ e ∈ p, e.old.length = e.fresh.length
  old_once : (p.flatMap Edge.old).Nodup
  fresh_once : (p.flatMap Edge.fresh).Nodup
  old_mem : dropped p ⊆ S
  new_keys : Disjoint (added p) S

private theorem deletes (hw : Legal n D w S d) (W : List (Fin u))
    (hW : W.Nodup) (hs : W.toFinset ⊆ S) (hb : d + W.length ≤ D) :
    Legal n D (W.map Update.del ++ w) (S \ W.toFinset) (d + W.length) := by
  induction W with
  | nil => simpa using hw
  | cons x W ih =>
    obtain ⟨hx,hw'⟩ := List.nodup_cons.mp hW
    rw [List.toFinset_cons, insert_subset_iff] at hs
    rw [List.length_cons] at hb
    rw [List.toFinset_cons, Finset.sdiff_insert, List.length_cons, ← Nat.add_assoc]
    exact Legal.del (ih hw' hs.2 (by omega))
      (mem_sdiff.mpr ⟨hs.1, by simpa using hx⟩) hb

private theorem inserts (hw : Legal n D w S d) (Z : List (Fin u))
    (hZ : Z.Nodup) (hs : Disjoint Z.toFinset S) (hc : S.card + Z.length ≤ n) :
    Legal n D (Z.map Update.ins ++ w) (S ∪ Z.toFinset) d := by
  induction Z with
  | nil => simpa using hw
  | cons x Z ih =>
    obtain ⟨hx,hz⟩ := List.nodup_cons.mp hZ
    rw [List.toFinset_cons, disjoint_insert_left] at hs
    rw [List.length_cons] at hc
    rw [List.toFinset_cons, union_insert]
    refine Legal.ins (ih hz hs.2 (by omega)) ?_ ?_
    · simp [hx, hs.1]
    · rw [card_union_of_disjoint hs.2.symm, List.toFinset_card_of_nodup hz]
      omega

private theorem nodup_split {L R : List (Fin u)} (h : (L ++ R).Nodup) :
    L.Nodup ∧ R.Nodup ∧ Disjoint L.toFinset R.toFinset := by
  simpa only [List.nodup_append, disjoint_iff_ne, List.mem_toFinset] using h

private theorem diff_union (A B C : Finset (Fin u)) :
    A \ (B ∪ C) = (A \ C) \ B := by
  ext
  simp only [mem_sdiff, mem_union, not_or]
  tauto

/-- A path with balanced blocks, distinct old keys and disjoint fresh
insertions is legal. The final set keeps every surviving old key and
every insertion, irrespective of the order within a block. -/
theorem legal (hw : Legal n D w S d) {p : List (Edge u)} (hp : Valid S p)
    (hb : d + (p.flatMap Edge.old).length ≤ D) :
    Legal n D (p.flatMap Edge.ops ++ w) ((S \ dropped p) ∪ added p)
      (d + (p.flatMap Edge.old).length) := by
  induction p with
  | nil => simpa [dropped, added] using hw
  | cons e p ih =>
    obtain ⟨ho,ho',hod⟩ := nodup_split hp.old_once
    obtain ⟨hf,hf',hfd⟩ := nodup_split hp.fresh_once
    have hm := hp.old_mem
    have hn := hp.new_keys
    simp only [dropped, added, List.flatMap_cons, List.toFinset_append,
      union_subset_iff, disjoint_union_left] at hm hn
    have hbal := hp.balanced e (by simp)
    have hv : Valid S p :=
      ⟨fun a ha => hp.balanced a (by simp [ha]), ho', hf', hm.2, hn.2⟩
    rw [List.flatMap_cons, List.length_append] at hb
    have hprev := ih hv (by omega)
    let R := (S \ dropped p) ∪ added p
    have hsub : e.old.toFinset ⊆ R := by
      intro x hx
      exact mem_union_left _ (mem_sdiff.mpr ⟨hm.1 hx, disjoint_left.mp hod hx⟩)
    have hd := deletes hprev e.old ho hsub (by omega)
    have hdisj : Disjoint e.fresh.toFinset (R \ e.old.toFinset) :=
      (disjoint_union_right.mpr ⟨hn.1.mono_right sdiff_subset, hfd⟩).mono_right sdiff_subset
    have hspace : (R \ e.old.toFinset).card + e.fresh.length ≤ n := by
      rw [card_sdiff_of_subset hsub, List.toFinset_card_of_nodup ho, ← hbal]
      have hx : R.card ≤ n := hprev.card_le
      have hl : e.old.length ≤ R.card := by simpa [List.toFinset_card_of_nodup ho] using card_le_card hsub
      omega
    have hi := inserts hd e.fresh hf hdisj hspace
    have hset : ((R \ e.old.toFinset) ∪ e.fresh.toFinset) =
        (S \ dropped (e :: p)) ∪ added (e :: p) := by
      have hh : Disjoint (added p) e.old.toFinset := hn.2.mono_right hm.1
      unfold R
      rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hh]
      simp only [dropped, added, List.flatMap_cons, List.toFinset_append, diff_union,
        union_assoc, union_comm (p.flatMap Edge.fresh).toFinset]
    change Legal n D _ ((R \ e.old.toFinset) ∪ e.fresh.toFinset) _ at hi
    rw [hset] at hi
    simpa only [List.flatMap_cons, Edge.ops, List.append_assoc, List.length_append,
      add_assoc, add_comm, add_left_comm] using hi

def visit (M : Machine u Tape State) (t : Tape) (F : State) (p : List (Edge u)) : State :=
  (p.flatMap Edge.ops).foldr (fun a s => M.step t s a) F

theorem replay (M : Machine u Tape State) (t : Tape) (p : List (Edge u))
    (w : List (Update u)) :
    visit M t (M.run t w) p = M.run t (p.flatMap Edge.ops ++ w) := by
  unfold visit
  induction p.flatMap Edge.ops with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, List.foldr_cons, Machine.run, ih]

end Replay
end AMQ
