module
public import Hanoi.MergeTrace
public import Hanoi.Timing

/-! After the first large move the projected three-peg transfer occupies
at least two pegs and the largest small disk is already at its target.
No pair of pegs can account for an entire intermediate board. -/

@[expose] public section
namespace Hanoi.Merge

variable {p n : Nat}

private theorem nonuniform {s d : Fin p} {xs ys : List (Move n p)}
    (hp : 3 ≤ p) (sd : s ≠ d) (opt : OptimalTransfer s d (xs ++ ys))
    (left : xs ≠ []) (right : ys ≠ []) (u : Fin p) :
    run (fun _ => s) xs ≠ (fun _ => u) := by
  intro h
  obtain ⟨leg,fin,len⟩ := opt
  rw [List.length_append] at len
  obtain ⟨a,b⟩ := (legalPath_append ..).mp leg
  by_cases eq : s = u
  · subst u
    rw [h] at b
    rw [run_append,h] at fin
    have lt := (frame_stewart_exact _ _ hp _ _ sd).2 ys b fin
    exact left (List.length_eq_zero_iff.mp (by omega))
  · have lt := (frame_stewart_exact _ _ hp _ _ eq).2 xs a h
    exact right (List.length_eq_zero_iff.mp (by omega))

private theorem small_bottom {s y : Fin 4} {xs ys : List (Move n 4)}
    (sy : s ≠ y) (lo : 0 < n) (opt : OptimalTransfer s y (xs ++ ys))
    (i : Fin n) (hi : i.val+1 = n) :
    run (fun _ => s) xs i = y ∨ ∀ m ∈ xs, m.1 ≠ i := by
  cases n with
  | zero => omega
  | succ n =>
    have eq : i = Fin.last n := Fin.ext (by simp; omega)
    subst i
    obtain ⟨l,r,split,fix,_⟩ :=
      shortest_clearing_halves (by decide) sy opt.1 opt.2.1 opt.2.2
    rcases List.append_eq_append_iff.mp split.symm with ⟨a,e,f⟩ | ⟨a,e,f⟩
    · subst xs
      cases a with
      | nil =>
        right
        simp only [List.append_nil]
        exact fun m hm => fix _ (List.mem_append_left _ hm)
      | cons z zs =>
        simp only [List.cons_append,List.cons.injEq] at f
        obtain ⟨rfl,eq⟩ := f
        subst r
        left
        rw [run_append,run,run_stationary _ _ zs (fun m hm =>
          fix m (List.mem_append_right _ (List.mem_append_left _ hm)))]
        simp [place]
    · right
      subst l
      exact fun m hm => fix m (List.mem_append_left _ (List.mem_append_left _ hm))

private theorem below_append (cut : Fin n) (xs ys : List (Move n 4)) :
    belowMoves cut (xs ++ ys) = belowMoves cut xs ++ belowMoves cut ys := by
  induction xs with
  | nil => rfl
  | cons m xs ih => simp only [List.cons_append,belowMoves,ih]; split <;> rfl

private theorem through_front {P : Board n p → Prop} {c : Board n p}
    {xs ys : List (Move n p)} (h : Throughout P c (xs++ys)) : Throughout P c xs := by
  induction xs generalizing c with
  | nil => cases ys with | nil => exact h | cons _ _ => exact h.1
  | cons _ _ ih => exact ⟨h.1,ih h.2⟩

variable {cut : Fin n} {s d y z : Fin 4}

private theorem outside_nonuniform {xs ys : List (Move n 4)}
    (half : Half cut s d y z (xs ++ ys)) (quad : Quad s d y z)
    (seen : largeMoves cut y xs ≠ []) (v : Fin 4) :
    ¬ ∀ i, cut ≤ i → run (fun _ => s) xs i = v := by
  intro same
  obtain ⟨_,_,_,_,h1,h2,h3,h4,h5,h6⟩ := quad
  have sd : s ≠ d := mt (congrArg Fin.val) h1
  have sy : s ≠ y := mt (congrArg Fin.val) h2
  have sz : s ≠ z := mt (congrArg Fin.val) h3
  have dy : d ≠ y := mt (congrArg Fin.val) h4
  have dz : d ≠ z := mt (congrArg Fin.val) h5
  have zy : z ≠ y := Ne.symm (mt (congrArg Fin.val) h6)
  have sd' := mt (omit_inj sy dy) sd
  have sz' := mt (omit_inj sy zy) sz
  have dz' := mt (omit_inj dy zy) dz
  let ms := threeMoves (n-cut.val) (omitPeg y s) (omitPeg y d) (omitPeg y z)
  have opt : OptimalTransfer (omitPeg y s) (omitPeg y d) ms := by
    obtain ⟨ps,leg,fin,len⟩ := (frame_stewart_exact 3 (n-cut.val) (by decide) _ _ sd').1
    have h : OptimalTransfer (omitPeg y s) (omitPeg y d) ps := ⟨leg,fin,len⟩
    unfold ms
    rw [← (moves_of_optimal sd' sz' dz' h).1]
    exact h
  have schedule := half.2.2.2
  rw [large_append] at schedule
  change _ = ms.take (ms.length/2) at schedule
  let tail := largeMoves cut y ys ++ ms.drop (ms.length/2)
  have split : largeMoves cut y xs ++ tail = ms := by
    unfold tail
    rw [← List.append_assoc,schedule,List.take_append_drop]
  have nonempty : tail ≠ [] := by
    intro h
    have l := congrArg List.length split
    have k := congrArg List.length schedule
    simp only [List.length_append,List.length_take,h,List.length_nil] at l k
    exact seen (List.length_eq_zero_iff.mp (by omega))
  rw [← split] at opt
  apply nonuniform (by decide) sd' opt seen nonempty (omitPeg y v)
  have leg := ((legalPath_append ..).mp half.1).1
  have proj := (large_projection cut y leg (through_front half.2.1)).2
  change run (largeBoard cut y (fun _ => s)) _ = _
  rw [proj]
  funext i
  unfold largeBoard
  rw [same _ (show cut.val ≤ cut.val+i.val by omega)]

private theorem blank {xs ys : List (Move n 4)}
    (half : Half cut s d y z (xs ++ ys)) (quad : Quad s d y z)
    (lo : 0 < cut.val) (seen : largeMoves cut y xs ≠ []) :
    row (run (fun _ => s) xs) = fun _ => false := by
  have leg := ((legalPath_append ..).mp half.1).1
  have different := outside_nonuniform half quad seen
  have small := half.2.2.1
  rw [below_append] at small
  have sy : s ≠ y := mt (congrArg Fin.val) quad.2.2.2.2.2.1
  let i : Fin cut.val := ⟨cut.val-1,by omega⟩
  let c := run (fun _ => s) xs
  have onY : c (belowIndex cut i) = y := by
    rcases small_bottom sy lo small i (by simp [i]; omega) with atGoal | idle
    · exact (congrFun (project_below cut _ _ leg).2 i).symm.trans atGoal
    · have unmoved : ∀ m ∈ xs, m.1 ≠ belowIndex cut i := by
        intro m hm eq
        obtain ⟨a,ha,e⟩ := below_retains_visit i ⟨m,hm,eq⟩
        exact idle a ha e
      have all := larger_wait_for_departure _ (belowIndex cut i) s xs
        (fun _ _ => rfl) leg unmoved
      exact False.elim (different s (fun j hj =>
        all j (Nat.le_trans (Nat.le_of_lt i.isLt) hj)))
  have outside : ∀ j, cut ≤ j → c j ≠ y := (through_front half.2.1).finish
  funext a
  change decide (∀ j, hasPeg (c j).val a = true) = false
  apply decide_eq_false
  intro pair
  apply different (c cut)
  intro j hj
  have v := pair (belowIndex cut i)
  have f := pair cut
  have g := pair j
  rw [onY] at v
  simp only [hasPeg,Bool.or_eq_true,beq_iff_eq] at v f g
  have := outside cut (Fin.le_refl _)
  have := outside j hj
  change c j = c cut
  omega

private theorem blank_tail {c : Board n 4} {xs : List (Move n 4)}
    (no : ∀ us vs, xs = us ++ vs → row (run c us) = fun _ => false) :
    time c xs = List.replicate (xs.length+1) (fun _ => false) := by
  have first : row c = fun _ => false := no [] xs rfl
  induction xs generalizing c with
  | nil => simp [time,first]
  | cons m xs ih =>
    have bad (us vs) (e : xs = us ++ vs) :
        row (run (place c m.1 m.2) us) = fun _ => false :=
      no (m::us) vs (by simp [e])
    simp only [time, first, ih bad (bad [] xs rfl),List.length_cons,List.replicate_succ]

private theorem reveal (cut : Fin n) (y : Fin 4) (c : Board n 4) (xs : List (Move n 4))
    (bad : ∀ us vs, xs = us ++ vs → largeMoves cut y us ≠ [] →
      row (run c us) = fun _ => false) :
    let left := time c (xs.takeWhile fun m => decide (m.1 < cut))
    time c xs = left ++ List.replicate (xs.length+1-left.length) (fun _ => false) := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    by_cases small : i < cut
    · have next (us vs) (eq : xs = us ++ vs) (seen : largeMoves cut y us ≠ []) :
          row (run (place c i t) us) = fun _ => false := by
        apply bad ((i,t)::us) vs (by simp [eq])
        simpa [largeMoves,show i.val < cut.val from small] using seen
      simp only [List.takeWhile_cons,decide_eq_true_eq,small,ite_true,time,List.length_cons,
        List.cons_append,Nat.add_sub_add_right]
      rw [ih _ next]
    · have no (us vs) (eq : xs = us ++ vs) :
          row (run (place c i t) us) = fun _ => false := by
        apply bad ((i,t)::us) vs (by simp [eq])
        simp [largeMoves,show ¬i.val < cut.val from small]
      simp [small,time,blank_tail no]

theorem visibility {xs : List (Move n 4)}
    (half : Half cut s d y z xs) (quad : Quad s d y z) (lo : 0 < cut.val)
    (_hi : 2 ≤ n-cut.val) :
    view s xs = halfView cut s xs ++
      List.replicate (xs.length+1 - (halfView cut s xs).length) (fun _ => false) := by
  apply reveal cut y
  intro us vs eq
  subst xs
  exact blank half quad lo

end Hanoi.Merge
end
