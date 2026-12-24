module
public import Hanoi.MarkMerge

/-! Only the boundary letter {s,d} can cross the cut between two cycles. -/
@[expose] public section
namespace Hanoi

private theorem pair_test (p s i : Nat) :
    hasPeg p (letter s i) = decide (p = s ∨ p = i) := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : s ≤ i <;> simp [hasPeg, letter, Nat.min_def, Nat.max_def, h] <;> omega

private theorem all_center (s i j k n : Nat) : (cyc s i j k n).all (hasPeg s) = true := by
  induction n generalizing i j k with
  | zero => rfl
  | succ n ih => simp only [cyc, List.all_cons, ih, pair_test, true_or, decide_true, Bool.and_true]

/-- Split before the first letter, or transfer it to the left half. -/
private theorem joint_cons (s d : Nat) (F G : MarkWord → Nat) (x : MarkLetter) (w : MarkWord) :
    joint s d F G (x :: w) =
      (if (x :: w).all (hasPeg d) then F [] * G (x :: w).reverse else 0) +
      (if hasPeg s x then joint s d (fun u => F (x :: u)) G w else 0) := by
  unfold joint
  rw [splitsOf, total_cons, total_map]
  cases hs : hasPeg s x <;> cases hd : (x :: w).all (hasPeg d) <;>
    simp only [List.all_nil, List.all_cons, hs, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.mul_zero, Nat.zero_mul, total_zero]

/-- The letter x lacks d. Every valid cut must put the entire block
through x into the prefix. -/
private theorem force_block {s d : Nat} (F G : MarkWord → Nat)
    (U : MarkWord) (x : MarkLetter) (V : MarkWord) (ok : U.all (hasPeg s) = true)
    (hx : hasPeg s x = true) (ban : hasPeg d x = false) :
    joint s d F G (U ++ x :: V) = joint s d (fun w => F (U ++ x :: w)) G V := by
  induction U generalizing F with
  | nil =>
    rw [List.nil_append, joint_cons]
    simp [ban, hx]
  | cons a U ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [List.cons_append, joint_cons]
    simp only [List.all_cons, List.all_append, ban, Bool.false_and, Bool.and_false, ok.1,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih _ ok.2

/-- No letter can precede the cut when the first letter lacks s. -/
theorem joint_dest {s d a e : Nat} (q : Quad s d a e) (F G : MarkWord → Nat)
    (r : Nat) (hr : 0 < r) :
    joint s d F G (cyc d a e s r) = F [] * G (cyc d a e s r).reverse := by
  obtain ⟨_,_,_,_,sd,sa,_⟩ := q
  cases r with
  | zero => omega
  | succ r =>
    rw [cyc, joint_cons]
    simp [pair_test, sd, sa, all_center]

/-- If the last letter of the reversed cycle omits d, no part of that
cycle can be assigned to the right half. -/
private theorem force_cycle {s d i : Nat} (sd : s ≠ d) (id : i ≠ d)
    (j l u : Nat) (F G : MarkWord → Nat) (V : MarkWord) :
    joint s d F G ((cyc s i j l (u+1)).reverse ++ V) =
      joint s d (fun w => F ((cyc s i j l (u+1)).reverse ++ w)) G V := by
  rw [cyc, List.reverse_cons]
  simp only [List.append_assoc, List.singleton_append]
  apply force_block
  · rw [List.all_reverse, all_center]
  · simp [pair_test]
  · simp [pair_test, Ne.symm sd, Ne.symm id]

/-- A second cut is possible precisely for the shared letter {s,d}. -/
theorem joint_cycles {s d a e i j l : Nat} (q : Quad s d a e) (q' : Quad s i j l)
    (F G : MarkWord → Nat) (r u : Nat) (hr : 0 < r) (hu : 2 ≤ u) :
    joint s d F G ((cyc s i j l u).reverse ++ cyc d a e s r) =
      F (cyc s i j l u).reverse * G (cyc d a e s r).reverse +
      if i = d then F (cyc s j l i (u-1)).reverse * G (cyc d s a e (r+1)).reverse else 0 := by
  obtain ⟨v,rfl⟩ : ∃ v, u = v+2 := ⟨u-2,by omega⟩
  have sd : s ≠ d := q.2.2.2.2.1
  by_cases h : i = d
  · subst i
    have jd : j ≠ d := Ne.symm q'.2.2.2.2.2.2.2.1
    rw [cyc, List.reverse_cons, List.append_assoc, List.singleton_append,
      force_cycle sd jd, joint_cons, joint_dest q _ _ _ hr]
    have eq : letter s d = letter d s := by rw [letter, letter, Nat.min_comm, Nat.max_comm]
    simp only [List.all_cons, all_center, pair_test, decide_true, true_or, or_true,
      Bool.and_true, ↓reduceIte, List.append_nil, show v+2-1 = v+1 by omega]
    rw [Nat.add_comm, eq, cyc.eq_2 d s a e r]
  · rw [force_cycle sd h, joint_dest q _ _ _ hr, ite_eq_right h, List.append_nil]
    simp

end Hanoi
end
