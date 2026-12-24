module
public import Hanoi.Parking

/-!
# Recording the moves at the ends of a transfer

A timestamp is the position of a large move, counted from one.
Zero pads a shorter record. The record need only be exact before
the first small transfer is complete.
-/

@[expose] public section
namespace Hanoi
variable {n p : Nat}

theorem large_append (b : Fin n) (Y : Fin (p+2)) (xs ys : List (Move n (p+2))) :
    largeMoves b Y (xs ++ ys) = largeMoves b Y xs ++ largeMoves b Y ys := by
  induction xs with
  | nil => rfl
  | cons m xs ih => simp only [List.cons_append, largeMoves, ih]; split <;> rfl

namespace Timing
open Parking

def read (u : List Nat) (k : Nat) := u.countP (fun t => decide (0 < t ∧ t ≤ k))

def Recorded (L a : Nat) (b : Fin n) (Y : Fin (p+2)) (ms : List (Move n (p+2)))
    (u : List Nat) : Prop :=
  u.length = L ∧ (∀ i ∈ u, i ≤ ms.length) ∧
    ∀ l r, ms = l++r →
      read u l.length ≤ (largeMoves b Y l).length ∧
      ((belowMoves b l).length < a → read u l.length = (largeMoves b Y l).length)

private def times (b : Fin n) (k : Nat) : List (Move n p) → List Nat
  | [] => []
  | (i,_)::xs => if i.val < b.val then times b (k+1) xs else (k+1)::times b (k+1) xs

private theorem times_len (b : Fin n) (Y : Fin (p+2)) (k : Nat)
    (xs : List (Move n (p+2))) : (times b k xs).length = (largeMoves b Y xs).length := by
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,t⟩ := a
    rw [times,largeMoves]
    split <;> simp [ih]

private theorem times_mem (b : Fin n) (k : Nat) (xs : List (Move n p)) :
    ∀ i ∈ times b k xs, k < i ∧ i ≤ k + xs.length := by
  induction xs generalizing k with
  | nil => simp [times]
  | cons a xs ih =>
    obtain ⟨j,t⟩ := a
    rw [times,List.length_cons]
    intro i hi
    have step (h : i ∈ times b (k+1) xs) := ih _ _ h
    split at hi
    · have := step hi; omega
    · rcases List.mem_cons.mp hi with h | h
      · omega
      · have := step h; omega

private theorem times_append (b : Fin n) (k : Nat) (l r : List (Move n p)) :
    times b k (l++r) = times b k l ++ times b (k+l.length) r := by
  induction l generalizing k with
  | nil => simp [times]
  | cons a xs ih =>
    obtain ⟨j,t⟩ := a
    rw [List.cons_append,times,times,List.length_cons,
      show k+(xs.length+1) = k+1+xs.length by omega]
    split <;> simp only [ih,List.cons_append]

private theorem read_full {u : List Nat} {k : Nat}
    (h : ∀ i ∈ u, 0 < i ∧ i ≤ k) : read u k = u.length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have hi := h i List.mem_cons_self
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp [read,hi.1,hi.2] at tail ⊢
    omega

private theorem read_empty {u : List Nat} {k : Nat}
    (h : ∀ i ∈ u, i = 0 ∨ k < i) : read u k = 0 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have hi := h i List.mem_cons_self
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have neg : ¬(0 < i ∧ i ≤ k) := by omega
    simp only [read,List.countP_cons,neg,decide_false,Bool.false_eq_true,↓reduceIte] at tail ⊢
    simpa using tail

private theorem record {L : Nat} (b : Fin n) (Y : Fin (p+2))
    (xs ys : List (Move n (p+2))) (le : (largeMoves b Y xs).length ≤ L) :
    ∃ u, Recorded L (belowMoves b xs).length b Y (xs++ys) u := by
  let pad := List.replicate (L-(largeMoves b Y xs).length) 0
  have zero (i : Nat) (hi : i ∈ pad) : i = 0 := (List.mem_replicate.mp hi).2
  have add (k : Nat) : read (times b 0 xs ++ pad) k = read (times b 0 xs) k := by
    have empty : read pad k = 0 := read_empty (fun i hi => Or.inl (zero i hi))
    unfold read at *
    rw [List.countP_append,empty,Nat.add_zero]
  refine ⟨times b 0 xs ++ pad,by rw [List.length_append,times_len b Y]; simp [pad]; omega,?_,?_⟩
  · intro i hi
    rw [List.length_append]
    rcases List.mem_append.mp hi with h | h
    · have := times_mem _ _ _ _ h; omega
    · rw [zero i h]; omega
  · intro l r eq
    rw [add]
    rcases List.append_eq_append_iff.mp eq.symm with ⟨w,hw,_⟩ | ⟨w,hw,_⟩
    · subst xs
      rw [times_append,Nat.zero_add]
      have before := read_full (k:=l.length) (u:=times b 0 l) (fun i hi => by
        have := times_mem _ _ _ _ hi; omega)
      have after := read_empty (k:=l.length) (u:=times b l.length w)
        (fun i hi => Or.inr (times_mem _ _ _ _ hi).1)
      unfold read at *
      rw [List.countP_append,before,after,Nat.add_zero,times_len b Y]
      exact ⟨Nat.le_refl _,fun _ => rfl⟩
    · subst l
      have before := read_full (k:=(xs++w).length) (u:=times b 0 xs) (fun i hi => by
        have := times_mem _ _ _ _ hi; rw [List.length_append]; omega)
      rw [before,times_len b Y,large_append,below_append,List.length_append,List.length_append]
      omega

private theorem trim (b : Fin n) (ms : List (Move n p)) :
    ∃ xs ys, ms = xs++ys ∧ Trimmed b xs ∧ belowMoves b ms = belowMoves b xs := by
  induction ms with
  | nil => exact ⟨[],[],rfl,trivial,rfl⟩
  | cons a ms ih =>
    obtain ⟨d,t⟩ := a
    obtain ⟨xs,ys,eq,tr,pr⟩ := ih
    by_cases h : xs = [] ∧ ¬d < b
    · rw [h.1] at pr
      refine ⟨[],_,rfl,trivial,?_⟩
      simp only [belowMoves,dite_eq_right (show ¬d.val < b.val from h.2),pr]
    · refine ⟨(d,t)::xs,ys,by rw [List.cons_append,eq],
        ⟨fun hx => Classical.byContradiction (fun no => h ⟨hx,no⟩),tr⟩,?_⟩
      rw [belowMoves,belowMoves,pr]

theorem app_length (b : Fin n) (c : Board n p) (xs : List (Move n p)) :
    (belowMoves b (retrace c xs)).length = (belowMoves b xs).length := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨d,t⟩ := a
    rw [retrace,below_append,List.length_append,ih,belowMoves,belowMoves]
    by_cases h : d.val < b.val <;> simp [belowMoves,h]

theorem back_append (c : Board n p) (xs ys : List (Move n p)) :
    retrace c (xs++ys) = retrace (run c xs) ys ++ retrace c xs := by
  induction xs generalizing c with
  | nil => simp [retrace,run]
  | cons a xs ih =>
    simp only [List.cons_append,retrace,ih,run,List.append_assoc]

theorem back_off (P : Board n p → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (h : Throughout P c xs) :
    Throughout P (run c xs) (retrace c xs) := by
  induction xs generalizing c with
  | nil => exact h
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    rw [retrace,run,throughout_join]
    have undo : place (place c i t) i (c i) = c := by
      funext j; by_cases e : j = i <;> simp [place,e]
    refine ⟨ih _ leg.2 h.2,?_⟩
    rw [(retrace_spec _ _ leg.2).2.1,Throughout,undo]
    exact ⟨by cases xs with | nil => exact h.2 | cons _ _ => exact h.2.1, h.1⟩

/-- A common polynomial allowance works in either direction and at
every disk split of a given stage. -/
theorem first_record {p : Nat} (hp : 4 ≤ p+1) :
    ∃ M e : Nat, ∀ k n, n ≤ start (p+2) (k+2) →
      ∀ (b : Fin n) (s d Y : Fin (p+2)), s ≠ d → s ≠ Y → d ≠ Y →
      ∀ (xs ys : List (Move n (p+2))),
      LegalPath (fun _ => s) (xs++ys) →
      Throughout (fun u => ∀ j, b ≤ j → u j ≠ Y) (fun _ => s) (xs++ys) →
      OptimalTransfer s Y (belowMoves b xs) →
      OptimalTransfer (omitPeg Y s) (omitPeg Y d) (largeMoves b Y (xs++ys)) →
      ∃ u, Recorded (M*(k+1)^e) (belowMoves b xs).length b Y (xs++ys) u := by
  obtain ⟨M,e,H⟩ := blocked_prefix_bound hp
  refine ⟨M,e,?_⟩
  intro k n hn b s d Y sd sy dy xs ys leg off opt big
  obtain ⟨l,r,rfl,trimmed,same⟩ := trim b xs
  rw [same,List.append_assoc]
  apply record
  rw [same] at opt
  rw [List.append_assoc] at leg off big
  rw [large_append] at big
  by_cases empty : belowMoves b l = []
  · have nil : l = [] := Classical.byContradiction fun ne => trimmed_nonempty trimmed ne empty
    rw [nil,largeMoves,List.length_nil]
    exact Nat.zero_le _
  have short : Shortest (· = Y) (belowBoard b (fun _ => s)) (belowMoves b l) := by
    have he := opt.2.1
    refine ⟨opt.1,fun j => congrFun he j,fun zs lz ez => ?_⟩
    rw [opt.2.2]
    exact (frame_stewart_exact _ _ (by omega) s Y sy).2 _ lz (funext ez)
  obtain ⟨i,hi,ri⟩ := blocker short empty
  have blocked' := blocked ((legalPath_append ..).mp leg).1
    ((throughout_join ..).mp off).1 short trimmed i hi ri
  exact H k n _ i.val hn (by omega) (by omega)
    (fun eq => sd (omit_inj sy dy eq)) big blocked'

end Timing

end Hanoi
end
