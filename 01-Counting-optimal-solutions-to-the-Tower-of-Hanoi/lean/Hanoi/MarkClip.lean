module
public import Hanoi.MarkRec

/-! Weak endpoint marks may share a time. If only the last few letters of
a prefix can be marked later, every earlier letter is forced to time zero.
Reversal gives the corresponding rule at the destination. -/

@[expose] public section
namespace Hanoi

private theorem marks_no_extension {L : Timeline} {U : MarkWord}
    (h : marks L U = 0) (V : MarkWord) : marks L (U ++ V) = 0 := by
  have no : schedules L.reverse U.reverse = [] :=
    List.length_eq_zero_iff.mp ((marks_reverse L U).trans h)
  rw [← marks_reverse, List.reverse_append, marks, schedules_append, no]
  rfl

private theorem marks_first (x : MarkRow) (L : Timeline) (a : MarkLetter)
    (ha : x a = true) (w : MarkWord) :
    marks (x :: L) (a :: w) = marks L (a :: w) + marks (x :: L) w := by
  have same (u : MarkWord) : marks [x] (a :: u) = marks [x] u := by
    rw [← marks_reverse, List.reverse_singleton, List.reverse_cons, marks_last]
    simpa [atMark, ha] using marks_reverse [x] u
  rw [show x :: L = [x] ++ L from rfl, marks_append, marks_append [x] L w,
    splitsOf, total_cons, total_map]
  simp only [marks_empty, Nat.one_mul, same]

/-- Keep only the final cap letters of an initial block that matches the
source row, provided longer suffixes cannot fit after the first time. -/
theorem marks_clip_source (x : MarkRow) (L : Timeline) (U V : MarkWord) (cap : Nat)
    (ok : U.all x = true)
    (bound : ∀ p q : MarkWord, p ++ q = U → cap < q.length → marks L q = 0) :
    marks (x :: L) (U ++ V) = marks (x :: L) (U.drop (U.length - cap) ++ V) := by
  induction U with
  | nil => simp
  | cons a u ih =>
    by_cases h : cap < (a :: u).length
    · rw [List.all_cons, Bool.and_eq_true] at ok
      have zero := marks_no_extension (bound [] _ rfl h) V
      have tail : ∀ p q : MarkWord, p ++ q = u → cap < q.length → marks L q = 0 :=
        fun p q e => bound (a :: p) q (congrArg (List.cons a) e)
      have drop : (a :: u).length - cap = u.length - cap + 1 := by
        rw [List.length_cons] at h ⊢
        omega
      rw [List.cons_append] at zero ⊢
      rw [marks_first x L a ok.1, zero, Nat.zero_add, ih ok.2 tail,
        drop, List.drop_succ_cons]
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h), List.drop_zero]

/-- Keep only the first cap letters of a final block that matches the
destination row, provided longer prefixes cannot fit before the last time. -/
theorem marks_clip_target (x : MarkRow) (L : Timeline) (U V : MarkWord) (cap : Nat)
    (ok : V.all x = true)
    (bound : ∀ p q : MarkWord, p ++ q = V → cap < p.length → marks L p = 0) :
    marks (L ++ [x]) (U ++ V) = marks (L ++ [x]) (U ++ V.take cap) := by
  rw [← marks_reverse, ← marks_reverse (L ++ [x]) (U ++ V.take cap)]
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_take]
  rw [← List.length_reverse (as := V)]
  apply marks_clip_source x L.reverse V.reverse U.reverse cap (by rwa [List.all_reverse])
  intro p q e h
  rw [← marks_reverse L.reverse q, List.reverse_reverse]
  apply bound q.reverse p.reverse
  · rw [← List.reverse_append, e, List.reverse_reverse]
  · rwa [List.length_reverse]

private theorem cycle_take (s i j k n c : Nat) (h : c ≤ n) :
    (cyc s i j k n).take c = cyc s i j k c := by
  induction c generalizing n i j k with
  | zero => simp [cyc]
  | succ c ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [cyc, cyc]
      exact congrArg (List.cons _) (ih j k i n (by omega))

private theorem cycle_all (s i j k n : Nat) : (cyc s i j k n).all (hasPeg s) = true := by
  induction n generalizing i j k with
  | zero => rfl
  | succ n ih =>
    rw [cyc, List.all_cons, ih, Bool.and_true]
    by_cases h : s ≤ i <;> simp [hasPeg, letter, Nat.min_def, Nat.max_def, h]

/-- Every overly long prefix would include the same forbidden c+1 letters. -/
private theorem clip_cycle (d a b e v c : Nat) (T : Timeline) (U : MarkWord) (hv : c ≤ v)
    (forbidden : marks T (cyc d a b e (c+1)) = 0) :
    marks (T ++ [hasPeg d]) (U ++ cyc d a b e v) =
      marks (T ++ [hasPeg d]) (U ++ cyc d a b e c) := by
  have bound (p q : MarkWord) (eq : p ++ q = cyc d a b e v) (h : c < p.length) :
      marks T p = 0 := by
    have first : p.take (c+1) = cyc d a b e (c+1) := by
      rw [← List.take_append_of_le_length (l₂ := q) (show c+1 ≤ p.length from h), eq]
      apply cycle_take
      have len (i j k m : Nat) : (cyc d i j k m).length = m := by
        induction m generalizing i j k <;> simp [cyc, *]
      have lengths := congrArg List.length eq
      rw [List.length_append, len] at lengths
      omega
    rw [← List.take_append_drop (c+1) p, first]
    exact marks_no_extension forbidden _
  rw [marks_clip_target _ _ _ _ c (cycle_all ..) bound, cycle_take _ _ _ _ _ _ hv]

/-- A single finite test suffices for all lengths of the destination word. -/
theorem marks_clip_right (s d a b e v c : Nat) (L : Timeline) (hv : c ≤ v)
    (right : marks (hasPeg s :: L) (cyc d a b e (c+1)) = 0) :
    marks (hasPeg s :: (L ++ [hasPeg d])) (cyc d a b e v) =
      marks (hasPeg s :: (L ++ [hasPeg d])) (cyc d a b e c) :=
  clip_cycle d a b e v c (hasPeg s :: L) [] hv right

/-- Two finite tests suffice for all lengths of the source and destination
words. Read the source word backwards to test the same initial segment. -/
theorem marks_clip_cycles (s d i j k a b e u v c : Nat) (L : Timeline)
    (hu : c ≤ u) (hv : c ≤ v)
    (left : marks (L ++ [hasPeg d]) (cyc s i j k (c+1)).reverse = 0)
    (right : marks (hasPeg s :: L) (cyc d a b e (c+1)) = 0) :
    marks (hasPeg s :: (L ++ [hasPeg d])) ((cyc s i j k u).reverse ++ cyc d a b e v) =
      marks (hasPeg s :: (L ++ [hasPeg d])) ((cyc s i j k c).reverse ++ cyc d a b e c) := by
  let T := L ++ [hasPeg d]
  have rev : marks T.reverse (cyc s i j k (c+1)) = 0 := by
    rw [← marks_reverse, List.reverse_reverse]
    exact left
  refine Eq.trans ?_ (clip_cycle d a b e v c (hasPeg s :: L) (cyc s i j k c).reverse hv right)
  change marks (hasPeg s :: T) _ =
    marks (hasPeg s :: T) ((cyc s i j k c).reverse ++ cyc d a b e v)
  rw [← marks_reverse, ← marks_reverse (hasPeg s :: T)]
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse]
  exact clip_cycle s i j k u c T.reverse _ hu rev

end Hanoi
end
