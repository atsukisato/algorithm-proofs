module
public import Hanoi.BlockedPrefix
public import Hanoi.Pivot

/-!
# The peg blocked by the small disks

In a shortest path to a tower, the largest disk off the target moves
directly to it. Its current peg blocks every projected large move until
then. After it moves we choose a strictly smaller blocker.
-/

@[expose] public section
namespace Hanoi

variable {n p : Nat}

theorem Blocked.weaken {x : Fin p} {c : Board n p} {xs : List (Move n p)} {j k : Nat}
    (h : Blocked j x c xs) (le : j ≤ k) : Blocked k x c xs := by
  induction le with
  | refl => exact h
  | step _ ih => exact .change ih

namespace Parking

def exchange (a b x : Fin p) : Fin p := if x = a then b else if x = b then a else x

theorem exchange_twice (a b x : Fin p) : exchange a b (exchange a b x) = x := by
  unfold exchange; split <;> split <;> grind

theorem exchange_inj (a b : Fin p) {x y : Fin p} (h : exchange a b x = exchange a b y) :
    x = y := by
  have := congrArg (exchange a b) h
  rwa [exchange_twice,exchange_twice] at this

/-- Project the remaining moves onto ranks below i. The larger ranks
can stay on the target, regardless of where the old suffix put them. -/
private theorem keep_lower (i : Fin n) (Y : Fin p) {c b : Board n p}
    {xs : List (Move n p)} (leg : LegalPath c xs)
    (endY : Evacuated (· = Y) (run c xs))
    (same : ∀ j, j < i → b j = c j) (base : ∀ j, i ≤ j → b j = Y) :
    ∃ ys, LegalPath b ys ∧ Evacuated (· = Y) (run b ys) ∧ ys.length ≤ xs.length := by
  induction xs generalizing c b with
  | nil =>
    refine ⟨[],trivial,fun j => ?_,Nat.le_refl _⟩
    by_cases h : j < i
    · exact (same j h).trans (endY j)
    · exact base j (by omega)
  | cons a xs ih =>
    obtain ⟨j,t⟩ := a
    by_cases lt : j < i
    · have step : Legal b (j,t) := by
        refine ⟨by change b j ≠ t; rw [same j lt]; exact leg.1.1,?_⟩
        intro l hl
        change l < j at hl
        change b l ≠ b j ∧ b l ≠ t
        rw [same j lt, same l (by omega)]
        exact leg.1.2 l hl
      obtain ⟨ys,ly,ey,cy⟩ := ih (b := place b j t) leg.2 endY
        (fun l hl => by simp only [place, same l hl])
        (fun l hl => by simp [place, show l ≠ j by omega, base l hl])
      exact ⟨(j,t)::ys,⟨step,ly⟩,ey,Nat.succ_le_succ cy⟩
    · obtain ⟨ys,ly,ey,cy⟩ := ih (b := b) leg.2 endY
        (fun l hl => by simp [place, show l ≠ j by omega, same l hl]) base
      exact ⟨ys,ly,ey,Nat.le_succ_of_le cy⟩

/-- If every rank strictly above i is parked, i cannot depart from Y
or make a detour. Either move would allow a shorter path to Y. -/
theorem final_move {c : Board n p} {Y a : Fin p} {i : Fin n} {xs : List (Move n p)}
    (opt : Shortest (· = Y) c ((i,a)::xs)) (hi : ∀ j, i < j → c j = Y) :
    c i ≠ Y ∧ a = Y := by
  have src : c i ≠ Y := by
    intro eq
    obtain ⟨ys,ly,ey,cy⟩ := keep_lower i Y (b:=c) opt.legal.2 opt.evacuated
      (fun j hj => by simp [place,show j ≠ i by omega])
      (fun j hj => by by_cases h : j = i; · rwa [h]
                      exact hi j (by omega))
    have := opt.minimal ys ly ey
    simp only [List.length_cons] at this
    omega
  refine ⟨src,?_⟩
  apply Classical.byContradiction
  intro dst
  let f := exchange (c i) a
  have fixes : f Y = Y := by simp [f,exchange,Ne.symm src,Ne.symm dst]
  have old : f ∘ place c i a = c := by
    funext j
    by_cases eq : j = i
    · simp [eq,place,f,exchange,Ne.symm opt.legal.1.1]
    have clear : c j ≠ c i ∧ c j ≠ a := by
      by_cases lt : j < i
      · exact opt.legal.1.2 j lt
      · rw [hi j (by omega)]; exact ⟨Ne.symm src,Ne.symm dst⟩
    simp [place,eq,f,exchange,clear.1,clear.2]
  obtain ⟨ys,ly,ey,wy,_⟩ := Replay.relabel f (fun _ => True)
    (fun _ _ _ _ => exchange_inj _ _) _ xs opt.legal.2 (fun _ => trivial) (fun _ _ => trivial)
  have len := congrArg List.length wy
  simp only [List.length_map,Replay.length_word] at len
  rw [old] at ly ey
  have lower := opt.minimal ys ly (fun j => by
    rw [ey]; exact (congrArg f (opt.evacuated j)).trans fixes)
  simp only [List.length_cons] at lower
  omega


/-- A nonempty shortest approach has a largest rank still away from Y. -/
theorem blocker {Y : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Shortest (· = Y) c xs) (hne : xs ≠ []) :
    ∃ i, c i ≠ Y ∧ ∀ j, i < j → c j = Y := by
  have search (t : Nat) (ht : t ≤ n) (parked : ∀ j : Fin n, t ≤ j.val → c j = Y) :
      ∃ i, c i ≠ Y ∧ ∀ j, i < j → c j = Y := by
    induction t with
    | zero =>
      have := h.minimal [] trivial (fun j => parked j (Nat.zero_le _))
      exact False.elim (hne (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero this)))
    | succ t ih =>
      let i : Fin n := ⟨t,ht⟩
      by_cases eq : c i = Y
      · apply ih (by omega)
        intro j hj
        by_cases hj' : t+1 ≤ j.val
        · exact parked _ hj'
        · rwa [show j = i by ext; simp [i]; omega]
      · exact ⟨i,eq,fun j hj => parked j hj⟩
  exact search n (Nat.le_refl _) (by intro j hj; omega)

/-- Omit the unblocked tail following the final small move. -/
def Trimmed (b : Fin n) : List (Move n p) → Prop
  | [] => True
  | (d,_)::xs => (xs = [] → d < b) ∧ Trimmed b xs

theorem trimmed_nonempty {b : Fin n} {xs : List (Move n p)}
    (h : Trimmed b xs) (hne : xs ≠ []) : belowMoves b xs ≠ [] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨d,t⟩ := a
    rw [belowMoves]
    split
    · simp
    · rename_i large
      exact ih h.2 (fun e => large (h.1 e))

private theorem project_small (b d : Fin n) (hd : d.val < b.val) (c : Board n p) (t : Fin p) :
    belowBoard b (place c d t) = place (belowBoard b c) ⟨d.val,hd⟩ t := by
  funext j
  simp [belowBoard,belowIndex,place,Fin.ext_iff]

private theorem big_place (cut d : Fin n) (hd : ¬ d.val < cut.val) (Y : Fin (p+2))
    (c : Board n (p+2)) (t : Fin (p+2)) :
    largeBoard cut Y (place c d t) =
      place (largeBoard cut Y c) ⟨d.val-cut.val,by omega⟩ (omitPeg Y t) := by
  funext i
  simp only [largeBoard,place,Fin.ext_iff]
  split <;> split <;> first | rfl | omega

private theorem small_place (cut d : Fin n) (hd : d.val < cut.val) (Y : Fin (p+2))
    (c : Board n (p+2)) (t : Fin (p+2)) :
    largeBoard cut Y (place c d t) = largeBoard cut Y c := by
  funext i
  simp only [largeBoard,place,Fin.ext_iff]
  split <;> first | rfl | omega

theorem blocked {b : Fin n} {Y : Fin (p+2)} {c : Board n (p+2)}
    {xs : List (Move n (p+2))} (leg : LegalPath c xs)
    (off : Throughout (fun u => ∀ d, b ≤ d → u d ≠ Y) c xs)
    (opt : Shortest (· = Y) (belowBoard b c) (belowMoves b xs))
    (trim : Trimmed b xs) (i : Fin b.val) (away : belowBoard b c i ≠ Y)
    (rest : ∀ j, i < j → belowBoard b c j = Y) :
    Blocked i.val (omitPeg Y (belowBoard b c i)) (largeBoard b Y c) (largeMoves b Y xs) := by
  induction xs generalizing c i with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨d,t⟩ := a
    by_cases small : d.val < b.val
    · let j : Fin b.val := ⟨d.val,small⟩
      rw [largeMoves,dite_eq_left small,← small_place b d small Y c t]
      rw [belowMoves,dite_eq_left small] at opt
      have tail : Shortest (· = Y) (belowBoard b (place c d t)) (belowMoves b xs) := by
        rw [project_small b d small]
        exact shortest_suffix (xs := [(j,t)]) opt
      by_cases nil : xs = []
      · rw [nil,largeMoves]; exact .nil
      by_cases lt : j < i
      · have eq : belowBoard b (place c d t) i = belowBoard b c i := by
          rw [project_small b d small]
          exact ite_eq_right (show i ≠ j by omega)
        rw [← eq]
        refine ih leg.2 off.2 tail trim.2 i (by rwa [eq]) ?_
        intro l hl
        rw [project_small b d small]
        exact (ite_eq_right (show l ≠ j by omega) : place (belowBoard b c) j t l =
          belowBoard b c l).trans (rest l hl)
      have done := final_move opt (fun l hl => rest l (by change j < l at hl; omega))
      have ji : j = i := by
        by_cases h : i < j
        · exact False.elim (done.1 (rest j h))
        · omega
      obtain ⟨l,al,rl⟩ := blocker tail (trimmed_nonempty trim.2 nil)
      have li : l < i := by
        rw [project_small b d small] at al
        change place (belowBoard b c) j t l ≠ Y at al
        rw [ji,done.2] at al
        apply Nat.lt_of_not_ge
        intro ge
        apply al
        by_cases eq : l = i
        · simp [place,eq]
        · simp [place,eq,rest l (by omega)]
      exact (Blocked.change (x:=omitPeg Y (belowBoard b c i))
        (ih leg.2 off.2 tail trim.2 l al rl)).weaken li
    · rw [belowMoves,dite_eq_right small] at opt
      have tail := ih (c:=place c d t) leg.2 off.2
      rw [below_place_dropped b d small] at tail
      have next := tail opt trim.2 i away rest
      rw [big_place b d small] at next
      have source : c d ≠ Y := off.1 d (by omega)
      have dest : t ≠ Y := by
        have after : ∀ j, b ≤ j → place c d t j ≠ Y := by
          cases xs with | nil => exact off.2 | cons _ _ => exact off.2.1
        simpa [place] using after d (by omega)
      have clear := leg.1.2 (belowIndex b i) (show i.val < d.val by omega)
      rw [largeMoves,dite_eq_right small]
      refine .step ?_ (fun e => clear.2 (omit_inj away dest e)) next
      intro e
      have eq : (⟨b.val + (d.val-b.val),by omega⟩ : Fin n) = d :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt small))
      simp only [largeBoard,eq] at e
      exact clear.1 (omit_inj away source e)

end Parking

end Hanoi
end
