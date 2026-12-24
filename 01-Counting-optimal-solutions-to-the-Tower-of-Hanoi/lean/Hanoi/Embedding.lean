module
public import Hanoi.Counting

/-! Embedding paths in a larger puzzle while preserving move labels. -/

@[expose] public section
namespace Hanoi

private theorem sum_map_embed {α β : Type} (I : α → β)
    (hi : ∀ i j, I i = I j → i = j) {f : α → Nat} {g : β → Nat}
    (h : ∀ i, f i ≤ g (I i)) {xs : List α} {ys : List β}
    (hd : xs.Nodup) (hm : ∀ i ∈ xs, I i ∈ ys) :
    (xs.map f).sum ≤ (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnot, hxs⟩ := List.nodup_cons.mp hd
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp (hm x (by simp))
    have hrest : ∀ i ∈ xs, I i ∈ l ++ r := by
      intro i hix
      have hne : I i ≠ I x := fun he => hnot (hi i x he ▸ hix)
      simpa only [List.mem_append, List.mem_cons, hne, false_or] using
        hm i (List.mem_cons.mpr (Or.inr hix))
    have htail := ih hxs hrest
    rw [List.map_append, List.sum_append] at htail
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, Nat.add_left_comm]
    exact Nat.add_le_add (h x) htail

/-- Injectively reindexing nonnegative summands and increasing each one
can only increase the sum. Extra target indices are allowed. -/
theorem sum_ofFn_embed {n m : Nat} (I : Fin n → Fin m)
    (hi : ∀ i j, I i = I j → i = j) {f : Fin n → Nat} {g : Fin m → Nat}
    (h : ∀ i, f i ≤ g (I i)) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  have bound := sum_map_embed I hi h (List.nodup_finRange n)
    (ys := List.finRange m) (fun _ _ => List.mem_finRange _)
  rw [List.finRange, List.finRange, List.map_ofFn, List.map_ofFn] at bound
  exact bound

/-- Every source path gives a target path of the same length. It suffices
to embed disk and destination labels injectively and commute with legal
moves. No injectivity assumption on the map of states is needed. -/
theorem segment_embed {p n q m : Nat} (E : State n → State m) (I : Fin n → Fin m)
    (B : Fin p → Fin q) (hi : ∀ i j, I i = I j → i = j)
    (hb : ∀ b c, B b = B c → b = c)
    (hm : ∀ (s : State n) i b, legal s i b →
      legal (E s) (I i) (B b) ∧ move (E s) (I i) (B b) = E (move s i b))
    (k : Nat) (s t : State n) :
    segment p k s t ≤ segment q k (E s) (E t) := by
  induction k generalizing s with
  | zero =>
    rw [segment, segment]
    split
    · next h => simp [funext h]
    · exact Nat.zero_le _
  | succ k ih =>
    rw [segment, segment]
    apply sum_ofFn_embed I hi
    intro i
    apply sum_ofFn_embed B hb
    intro b
    by_cases hl : legal s i b
    · obtain ⟨hl', he⟩ := hm s i b hl
      rw [ite_eq_left hl, ite_eq_left hl', he]
      exact ih (move s i b)
    · rw [ite_eq_right hl]
      exact Nat.zero_le _

/-- Place the m smallest disks on y and the remaining b disks on z. -/
def parked (m b y z : Nat) : State (m+b) := fun i => if i.val < m then y else z

private def swapSpare (p a x : Nat) : Nat :=
  if x = a then p else if x = p then a else x

private theorem swapSpare_inj {p a x y : Nat} (h : swapSpare p a x = swapSpare p a y) : x = y := by
  grind [swapSpare]

private def sparePeg {p : Nat} (a : Nat) (ha : a < p+1) (d : Fin (p+1)) : Fin (p+1) :=
  ⟨swapSpare p a d.val, by grind [swapSpare]⟩

private def smallBoard (p : Nat) {m : Nat} (b a z : Nat) (s : State m) : State (m+b) :=
  fun j => if h : j.val < m then swapSpare p a (s ⟨j.val,h⟩) else z

private theorem smallBoard_at (p : Nat) {m : Nat} (b a z : Nat) (s : State m) (i : Fin m) :
    smallBoard p b a z s (i.castAdd b) = swapSpare p a (s i) := by
  simp [smallBoard, i.isLt]

private theorem smallBoard_const (p m b a z y : Nat) :
    smallBoard p b a z (fun _ : Fin m => y) = parked m b (swapSpare p a y) z := by
  funext j
  simp [smallBoard, parked]

private theorem smallBoard_step {p m : Nat} (b a z : Nat) (ha : a < p+1)
    (s : State m) (i : Fin m) (d : Fin (p+1)) (h : legal s i d) :
    legal (smallBoard p b a z s) (i.castAdd b) (sparePeg a ha d) ∧
    move (smallBoard p b a z s) (i.castAdd b) (sparePeg a ha d) =
      smallBoard p b a z (move s i d) := by
  constructor
  · unfold legal
    rw [smallBoard_at]
    refine ⟨fun e => h.1 (swapSpare_inj e), ?_⟩
    intro j hj
    let u : Fin m := ⟨j.val, Nat.lt_trans hj i.isLt⟩
    have he : j = u.castAdd b := rfl
    rw [he, smallBoard_at]
    have hu := h.2 u hj
    exact ⟨fun e => hu.1 (swapSpare_inj e), fun e => hu.2 (swapSpare_inj e)⟩
  · funext j
    by_cases hj : j.val < m
    · let u : Fin m := ⟨j.val,hj⟩
      have he : j = u.castAdd b := rfl
      rw [he, move, smallBoard_at, smallBoard_at]
      by_cases hu : u = i
      · rw [hu]
        simp [move, sparePeg]
      · have hne : u.castAdd b ≠ i.castAdd b :=
          fun e => hu (Fin.ext (congrArg (fun x : Fin (m+b) => x.val) e))
        simp [hne, move, hu]
    · have hne : j ≠ i.castAdd b := by
        intro e
        apply hj
        rw [e, Fin.val_castAdd]
        exact i.isLt
      simp [move, hne, smallBoard, hj]

/-- A shortest-path count on the small disks can be used at both ends
of a three-phase construction. The bound holds for any length k. -/
theorem lift_small_many {p : Nat} (hp : 3 ≤ p) (m b k : Nat) :
    countAt (p+1) m k ≤ segment (p+1) k (fun _ : Fin (m+b) => 0) (parked m b p 0) ∧
    countAt (p+1) m k ≤ ways (p+1) k (parked m b p 1) := by
  have aux (a z : Nat) (ha : a < p+1) :
      countAt (p+1) m k ≤ segment (p+1) k
        (parked m b (swapSpare p a 0) z) (parked m b (swapSpare p a 1) z) := by
    have h := segment_embed (smallBoard p (m := m) b a z) (Fin.castAdd b) (sparePeg a ha)
      (fun _ _ e => Fin.ext (congrArg (fun x : Fin (m+b) => x.val) e))
      (fun _ _ e => Fin.ext (swapSpare_inj (Fin.val_eq_of_eq e)))
      (smallBoard_step b a z ha) k (fun _ => 0) (fun _ => 1)
    rw [segment_to_target, smallBoard_const, smallBoard_const] at h
    exact h

  have left := aux 1 0 (by omega)
  have right := aux 0 1 (by omega)
  have same (z : Nat) : parked m b z z = fun _ => z := by
    funext j
    simp [parked]
  have h₀ : 0 ≠ p := by omega
  have h₁ : 1 ≠ p := by omega
  simp only [swapSpare, h₀, h₁, Nat.zero_ne_one, Nat.one_ne_zero, ↓reduceIte] at left right
  rw [same] at left
  rw [same, segment_to_target] at right
  exact ⟨left, right⟩

/-- Reserve peg p even on states with out-of-range peg labels. -/
private def largePeg (p x : Nat) : Nat := if x < p then x else x + 1

private theorem largePeg_ne (p x : Nat) : largePeg p x ≠ p := by
  unfold largePeg
  split <;> omega

private theorem largePeg_inj {p x y : Nat} (h : largePeg p x = largePeg p y) : x = y := by
  unfold largePeg at h
  split at h <;> split at h <;> omega

private def largeState (p m : Nat) {b : Nat} (s : State b) : State (m+b) :=
  fun i => if _h : i.val < m then p else largePeg p (s ⟨i.val-m, by omega⟩)

private theorem largeState_at (p m : Nat) {b : Nat} (s : State b) (i : Fin b) :
    largeState p m s (Fin.natAdd m i) = largePeg p (s i) := by
  simp [largeState, show ¬ m + i.val < m by omega]

private theorem largeState_index {m b : Nat} (j : Fin (m+b)) (h : ¬ j.val < m) :
    ∃ i : Fin b, j = Fin.natAdd m i := by
  refine ⟨⟨j.val-m, by omega⟩, Fin.ext ?_⟩
  simp only [Fin.val_natAdd]
  omega

private theorem largeState_step (m : Nat) {p b : Nat} (s : State b) (i : Fin b)
    (a : Fin p) (h : legal s i a) :
    legal (largeState p m s) (Fin.natAdd m i) a.castSucc ∧
    move (largeState p m s) (Fin.natAdd m i) a.castSucc = largeState p m (move s i a) := by
  have ha : largePeg p a.val = a.castSucc.val := ite_eq_left a.isLt
  constructor
  · unfold legal
    rw [largeState_at, ← ha]
    refine ⟨fun he => h.1 (largePeg_inj he), ?_⟩
    intro j hj
    by_cases hsmall : j.val < m
    · have he : largeState p m s j = p := dite_eq_left hsmall
      rw [he]
      exact ⟨Ne.symm (largePeg_ne p _), Ne.symm (largePeg_ne p _)⟩
    obtain ⟨w, rfl⟩ := largeState_index j hsmall
    rw [largeState_at]
    have hw : w < i := by
      simp only [Fin.lt_def, Fin.val_natAdd] at hj ⊢
      omega
    exact ⟨fun he => (h.2 w hw).1 (largePeg_inj he),
      fun he => (h.2 w hw).2 (largePeg_inj he)⟩
  · funext j
    by_cases hsmall : j.val < m
    · have hj : j ≠ Fin.natAdd m i := by
        intro eq
        rw [eq, Fin.val_natAdd] at hsmall
        omega
      simp [move, hj, largeState, hsmall]
    obtain ⟨w, rfl⟩ := largeState_index j hsmall
    by_cases he : w = i
    · subst w
      rw [largeState_at]
      simp [move, ha]
    · have hne : Fin.natAdd m w ≠ Fin.natAdd m i := by
        intro eq
        apply he
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
      rw [largeState_at]
      simp only [move, ite_eq_right hne, ite_eq_right he, largeState_at]

/-- Lift any p-peg transfer by leaving the m smallest disks on peg p. -/
theorem lift_large_many {p : Nat} (hp : 3 ≤ p) (m b k : Nat) :
    countAt p b k ≤ segment (p+1) k (parked m b p 0) (parked m b p 1) := by
  have bound := segment_embed (largeState p m (b := b)) (Fin.natAdd m)
    (fun a : Fin p => a.castSucc)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun _ _ h => Fin.ext (congrArg (fun a : Fin (p+1) => a.val) h))
    (largeState_step m) k (fun _ => 0) (fun _ => 1)
  rw [segment_to_target] at bound
  have tower (x : Nat) (hx : x < p) :
      largeState p m (b := b) (fun _ => x) = parked m b p x := by
    funext i
    simp [largeState, parked, largePeg, hx]
  rw [tower 0 (by omega), tower 1 (by omega)] at bound
  exact bound

/-- Concatenation through the parking peg counts a distinct path for
each triple of shortest subpaths whenever the three lengths are optimal. -/
theorem many_ge_split {p m b i j : Nat} (hp : 3 ≤ p)
    (hi : shortest (p+1) m i) (hj : shortest p b j)
    (h : shortest (p+1) (m+b) (i+j+i)) : P (p+1) m ^ 2 * P p b ≤ P (p+1) (m+b) := by
  rw [P_eq_countAt hi, P_eq_countAt hj, Nat.pow_two, Nat.mul_right_comm]
  obtain ⟨h₁,h₃⟩ := lift_small_many hp m b i
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₁ (lift_large_many hp m b j)) h₃)
    (P_ge_three_segments h (parked m b p 0) (parked m b p 1))

/-- Four-peg lifts of the first and last phases, parking on peg 3. -/
theorem lift_small (m b k : Nat) :
    countAt 4 m k ≤ segment 4 k (fun _ : Fin (m+b) => 0) (parked m b 3 0) ∧
    countAt 4 m k ≤ ways 4 k (parked m b 3 1) :=
  lift_small_many (p := 3) (by decide) m b k

/-- Four-peg lift of the middle phase using pegs 0, 1 and 2. -/
theorem lift_large (m b k : Nat) :
    countAt 3 b k ≤ segment 4 k (parked m b 3 0) (parked m b 3 1) :=
  lift_large_many (p := 3) (by decide) m b k

/-- Four-peg specialization of the split lower bound. -/
theorem four_ge_split {m b i j : Nat} (hi : shortest 4 m i) (hj : shortest 3 b j)
    (h : shortest 4 (m+b) (i+j+i)) : P 4 m ^ 2 * P 3 b ≤ P 4 (m+b) :=
  many_ge_split (p := 3) (by decide) hi hj h

end Hanoi
end
