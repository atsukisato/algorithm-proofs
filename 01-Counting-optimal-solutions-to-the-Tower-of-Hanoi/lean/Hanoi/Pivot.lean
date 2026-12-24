module
public import Hanoi.ThreeSchedule

/-!
# From the tower at the central move to the three optimal projections

A cut is the rank of the first large disk, with ranks starting at zero.
The auxiliary peg can be removed from the large-disk path because neither
shortest clearing can send a larger disk there if none ends there.
-/

@[expose] public section
namespace Hanoi

variable {n p : Nat}

/-- Project a board to the large disks and remove one unused peg. -/
def largeBoard (cut : Fin n) (Y : Fin (p+2)) (c : Board n (p+2)) :
    Board (n-cut.val) (p+1) :=
  fun i => omitPeg Y (c ⟨cut.val + i.val, by omega⟩)

/-- Retain precisely the large moves in order, renumbering disks and pegs. -/
def largeMoves (cut : Fin n) (Y : Fin (p+2)) :
    List (Move n (p+2)) → List (Move (n-cut.val) (p+1))
  | [] => []
  | (d, t) :: xs =>
    if h : d.val < cut.val then largeMoves cut Y xs
    else (⟨d.val-cut.val, by omega⟩, omitPeg Y t) :: largeMoves cut Y xs

theorem throughout_join (P : Board n p → Prop) (c : Board n p)
    (xs ys : List (Move n p)) :
    Throughout P c (xs ++ ys) ↔ Throughout P c xs ∧ Throughout P (run c xs) ys := by
  induction xs generalizing c with
  | nil =>
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    cases ys with | nil => exact h | cons _ _ => exact h.1
  | cons m xs ih =>
    simp only [List.cons_append, Throughout, run, ih, and_assoc]

private theorem throughout_retrace (P : Board n p → Prop) (c : Board n p)
    (xs : List (Move n p)) (legal : LegalPath c xs)
    (h : Throughout P (run c xs) (retrace c xs)) : Throughout P c xs := by
  induction xs generalizing c with
  | nil => exact h
  | cons m xs ih =>
    have start := h.finish
    rw [(retrace_spec c (m :: xs) legal).2.1] at start
    exact ⟨start, ih _ legal.2 ((throughout_join _ _ _ _).mp h).1⟩

theorem below_append (b : Fin n) (xs ys : List (Move n p)) :
    belowMoves b (xs ++ ys) = belowMoves b xs ++ belowMoves b ys := by
  induction xs with
  | nil => rfl
  | cons m xs ih => simp only [List.cons_append, belowMoves, ih]; split <;> rfl

private theorem lift_avoid (b : Fin n) {Y : Fin p} {xs : List (Move (n+1) p)}
    {c : Board (n+1) p} (legal : LegalPath c xs)
    (first : c (Fin.last n) ≠ Y) (fixed : ∀ m ∈ xs, m.1 ≠ Fin.last n)
    (avoid : Throughout (LargerAvoid b Y) (belowBoard (Fin.last n) c)
      (belowMoves (Fin.last n) xs)) : Throughout (LargerAvoid b.castSucc Y) c xs := by
  apply throughout_of_prefixes
  intro us vs eq d hd
  by_cases last : d = Fin.last n
  · rw [last, run_stationary c _ us (fun m hm => fixed m (eq ▸ List.mem_append_left vs hm))]
    exact first
  · let i : Fin n := ⟨d.val, by have := Fin.val_last n; omega⟩
    subst xs
    rw [below_append] at avoid
    have endAvoid := ((throughout_join _ _ _ _).mp avoid).1.finish
    rw [(project_below _ _ _ ((legalPath_append ..).mp legal).1).2] at endAvoid
    exact endAvoid i hd

theorem large_projection {c : Board n (p+2)} (cut : Fin n) (Y : Fin (p+2))
    {ms : List (Move n (p+2))} (legal : LegalPath c ms)
    (avoid : Throughout (fun u => ∀ d, cut ≤ d → u d ≠ Y) c ms) :
    LegalPath (largeBoard cut Y c) (largeMoves cut Y ms) ∧
    run (largeBoard cut Y c) (largeMoves cut Y ms) = largeBoard cut Y (run c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨trivial, rfl⟩
  | cons m ms ih =>
    obtain ⟨d,t⟩ := m
    obtain ⟨leg, last⟩ := ih legal.2 avoid.2
    by_cases small : d.val < cut.val
    · have eq : largeBoard cut Y (place c d t) = largeBoard cut Y c := by
        funext i
        have ne : (⟨cut.val+i.val, by omega⟩ : Fin n) ≠ d := by simp [Fin.ext_iff]; omega
        simp [largeBoard, place, ne]
      rw [eq] at leg last
      simpa only [largeMoves, dite_eq_left small, run] using And.intro leg last
    · let j : Fin (n-cut.val) := ⟨d.val-cut.val, by omega⟩
      let idx : Fin (n-cut.val) → Fin n := fun i => ⟨cut.val + i.val, by omega⟩
      have atJ : idx j = d := Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt small))
      have eq : largeBoard cut Y (place c d t) = place (largeBoard cut Y c) j (omitPeg Y t) := by
        funext i
        change omitPeg Y (place c d t (idx i)) = _
        by_cases hit : i = j
        · simp [hit, atJ, place]
        · have ne : idx i ≠ d := by
            intro e
            apply hit
            exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (e.trans atJ.symm)))
          simp only [place, ite_eq_right ne, ite_eq_right hit]
          rfl
      rw [eq] at leg last
      have dest : t ≠ Y := by
        have after : ∀ i, cut ≤ i → place c d t i ≠ Y := by
          cases ms with | nil => exact avoid.2 | cons _ _ => exact avoid.2.1
        simpa [place] using after d (Nat.le_of_not_lt small)
      have source : c d ≠ Y := avoid.1 d (Nat.le_of_not_lt small)
      have step : Legal (largeBoard cut Y c) (j, omitPeg Y t) := by
        change Legal (fun i => omitPeg Y (c (idx i))) (j, omitPeg Y t)
        refine ⟨?_, ?_⟩
        · change omitPeg Y (c (idx j)) ≠ omitPeg Y t
          rw [atJ]
          exact fun e => legal.1.1 (omit_inj source dest e)
        intro i hi
        have lt : idx i < d := by rw [← atJ]; exact Nat.add_lt_add_left hi _
        have off : c (idx i) ≠ Y := avoid.1 _ (Nat.le_add_right _ _)
        have clear := legal.1.2 (idx i) lt
        change omitPeg Y (c (idx i)) ≠ omitPeg Y (c (idx j)) ∧ _
        rw [atJ]
        exact ⟨fun e => clear.1 (omit_inj off source e), fun e => clear.2 (omit_inj off dest e)⟩
      rw [largeMoves, dite_eq_right small]
      exact ⟨⟨step, leg⟩, last⟩

theorem projection_partition (cut : Fin n) (Y : Fin (p+2)) (ms : List (Move n (p+2))) :
    (belowMoves cut ms).length + (largeMoves cut Y ms).length = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [belowMoves, largeMoves, List.length_cons]
    split <;> simp only [List.length_cons] <;> omega

/-- If a peg has no larger disk at the pivot, neither clearing can have
sent a larger disk there. The pivot is read immediately before the
central move, and the largest disk goes straight from s to d. -/
private theorem avoid_auxiliary {s d Y : Fin p} (sy : s ≠ Y) (dy : d ≠ Y)
    (b : Fin n) {left right : List (Move (n+1) p)}
    (legal : LegalPath (fun _ => s) (left ++ (Fin.last n, d) :: right))
    (last : run (fun _ => s) (left ++ (Fin.last n, d) :: right) = fun _ => d)
    (fixed : ∀ m ∈ left ++ right, m.1 ≠ Fin.last n)
    (short : Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) (belowMoves (Fin.last n) left))
    (short' : Shortest (fun a => a ≠ d ∧ a ≠ s) (fun _ => d)
      (retrace (run (fun _ => s) (belowMoves (Fin.last n) left)) (belowMoves (Fin.last n) right)))
    (meet : run (fun _ => d)
      (retrace (run (fun _ => s) (belowMoves (Fin.last n) left)) (belowMoves (Fin.last n) right)) =
        run (fun _ => s) (belowMoves (Fin.last n) left))
    (off : LargerAvoid b.castSucc Y (run (fun _ => s) left)) :
    Throughout (fun u => ∀ j, b.succ ≤ j → u j ≠ Y)
      (fun _ => s) (left ++ (Fin.last n, d) :: right) := by
  let big := Fin.last n
  let pivot := run (fun _ => s) left
  obtain ⟨hl, hr⟩ := (legalPath_append ..).mp legal
  have endL := (project_below big _ _ hl).2
  change run (fun _ => s) (belowMoves big left) = belowBoard big pivot at endL
  have smallOff : LargerAvoid b Y (run (fun _ => s) (belowMoves big left)) := by
    erw [endL]
    exact fun i hi => off i.castSucc hi
  have f := larger_avoid_of_final_bottom short ⟨sy.symm, dy.symm⟩ smallOff
  have r := larger_avoid_of_final_bottom (b := b) (peg := Y) short'
    ⟨dy.symm, sy.symm⟩ (by rw [meet]; exact smallOff)
  have pre := lift_avoid b hl sy (fun m hm => fixed m (List.mem_append_left _ hm)) f
  obtain ⟨leg, endR⟩ := project_below big _ _ hr.2
  rw [run_append, run] at last
  rw [last] at endR
  have rv : Throughout (LargerAvoid b Y)
      (run (belowBoard big (place pivot big d)) (belowMoves big right))
      (retrace (belowBoard big (place pivot big d)) (belowMoves big right)) := by
    rw [endR, below_place_dropped big big (Nat.lt_irrefl _) _ _, ← endL]
    exact r
  have post := lift_avoid b hr.2 (by simpa [place] using dy)
    (fun m hm => fixed m (List.mem_append_right _ hm))
    (throughout_retrace _ _ _ leg rv)
  exact (throughout_join (LargerAvoid b.castSucc Y) _ _ _).mpr ⟨pre, off, post⟩

/-- The projection conclusion of Lemma 1, conditional on the tower at
the central move. There are b.val + 1 small disks and n + 1 disks in
total. Each of the three projections retains the actual order of moves.
No consecutive three-phase execution is required. -/
theorem optimal_transfer_at_pivot {i : Nat} {s d Y : Fin (i+4)} (sd : s ≠ d)
    (sy : s ≠ Y) (dy : d ≠ Y) {ms : List (Move (n+1) (i+4))}
    (optimal : OptimalTransfer s d ms) (b : Fin n)
    (tower : ∀ j, run (fun _ => s) (ms.take (ms.length / 2)) j = Y ↔ j.val < b.succ.val) :
    frameStewart (i+4) (n+1) =
      2 * frameStewart (i+4) b.succ.val + frameStewart (i+3) (n+1-b.succ.val) ∧
    OptimalTransfer s Y (belowMoves b.succ (ms.take (ms.length / 2))) ∧
    OptimalTransfer Y d (belowMoves b.succ (ms.drop (ms.length / 2 + 1))) ∧
    OptimalTransfer (omitPeg Y s) (omitPeg Y d) (largeMoves b.succ Y ms) ∧
    Throughout (fun u => ∀ j, b.succ ≤ j → u j ≠ Y) (fun _ => s) ms := by
  obtain ⟨legal, last, len⟩ := optimal
  have hp : 3 ≤ i+4 := by omega
  obtain ⟨left, right, rfl, fixed, same, _, _, _, short, short', meet⟩ :=
    shortest_clearing_halves hp sd legal last len
  have center : (left ++ (Fin.last n, d) :: right).length / 2 = left.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [center, List.take_left] at tower
  have drop : (left ++ (Fin.last n, d) :: right).drop (left.length + 1) = right := by
    simp [List.drop_append]
  rw [center, List.take_left, drop]
  have off : LargerAvoid b.castSucc Y (run (fun _ => s) left) :=
    fun j hj eq => Nat.not_lt_of_ge hj ((tower j).mp eq)
  have avoid := avoid_auxiliary sy dy b legal last fixed short short' meet off
  obtain ⟨lg, endG⟩ := large_projection b.succ Y legal avoid
  rw [last] at endG
  obtain ⟨hl, hr⟩ := (legalPath_append ..).mp legal
  have parked : belowBoard b.succ (run (fun _ => s) left) = fun _ => Y := by
    funext j
    exact (tower (belowIndex b.succ j)).mpr j.isLt
  obtain ⟨lf, endF⟩ := project_below b.succ _ _ hl
  rw [parked] at endF
  obtain ⟨lr, endR⟩ := project_below b.succ _ _ hr.2
  have other := last
  rw [run_append, run] at other
  have big : ¬ (Fin.last n).val < b.succ.val := Nat.not_lt_of_ge b.isLt
  rw [other] at endR
  rw [below_place_dropped _ _ big, parked] at lr endR
  have leftMin := (frame_stewart_exact _ _ hp _ _ sy).2 _ lf endF
  have rightMin := (frame_stewart_exact _ _ hp _ _ dy.symm).2 _ lr endR
  have nd : omitPeg Y s ≠ omitPeg Y d := fun eq => sd (omit_inj sy dy eq)
  have middleMin := (frame_stewart_exact (i+3) _ (by omega) _ _ nd).2 _ lg endG
  have total := projection_partition b.succ Y (left ++ (Fin.last n, d) :: right)
  rw [below_append, belowMoves, dite_eq_right big, List.length_append, len] at total
  have split := frameStewart_recurrence.2.2.1 i b.succ.val (n+1-b.succ.val)
    (Nat.sub_pos_of_lt b.succ.isLt)
  rw [Nat.add_sub_of_le (Nat.le_of_lt b.succ.isLt)] at split
  refine ⟨by omega, ⟨lf, endF, by omega⟩, ⟨lr, endR, by omega⟩, ⟨lg, endG, ?_⟩, avoid⟩
  change _ = frameStewart (i+3) (n+1-b.succ.val)
  omega

end Hanoi
end
