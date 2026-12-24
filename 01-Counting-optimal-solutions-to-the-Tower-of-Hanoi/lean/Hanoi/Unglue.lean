module
public import Hanoi.Glue

/-!
# Recovering a pair of halves from a four-peg solution
-/

@[expose] public section
namespace Hanoi.Merge

variable {n : Nat} {s d y z : Fin 4}

theorem succ_cut {b : Fin (n+1)} (hb : 0 < b.val) : ∃ j : Fin n, b = j.succ :=
  ⟨⟨b.val-1,by omega⟩, by ext; simp; omega⟩

private theorem first_half {b : Fin (n+1)} {xs ys : List (Move (n+1) 4)}
    (q : Quad s d y z) (hb : 0 < b.val) (len : xs.length = ys.length)
    (opt : OptimalTransfer s d (xs ++ (Fin.last n,d)::ys))
    (pivot : ∀ j, run (fun _ => s) xs j = y ↔ j.val < b.val) :
    Half b s d y z xs := by
  have middle : (xs ++ (Fin.last n,d)::ys).length / 2 = xs.length := by
    simp only [List.length_append,List.length_cons]; omega
  have mid : Mid b s y (xs ++ (Fin.last n,d)::ys) := by
    unfold Mid
    rw [middle,List.take_left]
    exact pivot
  obtain ⟨sd,sz,dz⟩ := reduced_quad q
  obtain ⟨j,rfl⟩ := succ_cut hb
  unfold Quad at q
  obtain ⟨split,small,_,big,off⟩ :=
    optimal_transfer_at_pivot (i:=0) (by omega) (by omega) (by omega) opt j mid
  rw [middle,List.take_left] at small
  refine ⟨((legalPath_append ..).mp opt.1).1,((throughout_join ..).mp off).1,small,?_⟩
  have whole := (moves_of_optimal sd sz dz big).1
  have part := projection_partition j.succ y xs
  have size := opt.2.2
  rw [List.length_append,List.length_cons,show frameStewart 4 (n+1) = _ from split] at size
  rw [small.2.2] at part
  have index : (largeMoves j.succ y (xs ++ (Fin.last n,d)::ys)).length / 2 =
      (largeMoves j.succ y xs).length := by
    rw [big.2.2]
    change frameStewart (0+3) (n+1-j.succ.val) / 2 = (largeMoves j.succ y xs).length
    omega
  unfold front
  rw [← whole]
  dsimp only
  rw [index,large_append,List.take_left]

theorem unglue {b : Fin (n+1)} (q : Quad s d y z) (hb : 0 < b.val)
    {ms : List (Move (n+1) 4)} (opt : OptimalTransfer s d ms) (mid : Mid b s y ms) :
    ∃ xs ys, Half b s d y z xs ∧ Half b d s y z ys ∧ glue d xs ys = ms := by
  have sd : s ≠ d := by unfold Quad at q; omega
  obtain ⟨xs,ys,rfl,fixed,len,_⟩ :=
    shortest_clearing_halves (by decide) sd opt.1 opt.2.1 opt.2.2
  have middle : (xs ++ (Fin.last n,d)::ys).length / 2 = xs.length := by
    simp only [List.length_append,List.length_cons]; omega
  unfold Mid at mid
  rw [middle,List.take_left] at mid
  have left := first_half q hb len opt mid
  let c := run (fun _ => s) xs
  let v := place c (Fin.last n) d
  have source : c (Fin.last n) = s :=
    run_stationary _ _ _ (fun a ha => fixed a (List.mem_append_left _ ha))
  have leg : LegalPath v ys := ((legalPath_append ..).mp opt.1).2.2
  have endV : run v ys = fun _ => d := by
    have := opt.2.1
    rw [run_append,run] at this
    exact this
  have inv := reverse_twice v ys leg
  rw [endV] at inv
  refine ⟨xs,retrace v ys,left,?_,by rw [glue,inv]⟩
  obtain ⟨leg',back,lrev⟩ := retrace_spec v ys leg
  rw [endV] at leg' back
  have lxs := (retrace_spec _ _ left.1).2.2
  apply first_half (reverse_quad q) hb (ys:=retrace (fun _ => s) xs) (by omega)
  · have h := retrace_spec _ _ opt.1
    unfold c at source
    simp only [opt.2.1,Timing.back_append,retrace,source,List.append_assoc,List.singleton_append] at h
    exact ⟨h.1,h.2.1,h.2.2.trans opt.2.2⟩
  · intro j
    rw [back]
    by_cases eq : j = Fin.last n
    · have dy : d ≠ y := by unfold Quad at q; omega
      subst j; simp [v,place,dy]; omega
    · simpa only [v,c,place,ite_eq_right eq] using mid j

private theorem split_time {m : Move n 4} (c : Board n 4) (xs ys : List (Move n 4)) :
    time c (xs++m::ys) = time c xs ++ time (place (run c xs) m.1 m.2) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [time,List.cons_append,ih,run]

private theorem time_back (c : Board n 4) (xs : List (Move n 4)) (leg : LegalPath c xs) :
    time (run c xs) (retrace c xs) = (time c xs).reverse := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,t⟩ := a
    have undo : place (place c i t) i (c i) = c := by
      funext j; by_cases eq : j = i <;> simp [place,eq]
    rw [run,retrace,split_time,(retrace_spec _ _ leg.2).2.1,ih _ leg.2]
    simp only [time,undo,List.reverse_cons]

theorem glue_view {b : Fin (n+1)} {xs ys : List (Move (n+1) 4)}
    (q : Quad s d y z) (x : Half b s d y z xs) (w : Half b d s y z ys) :
    view s (glue d xs ys) = view s xs ++ (view d ys).reverse := by
  unfold glue view
  rw [split_time,(join_middle q x w).2,time_back _ _ w.1]

theorem view_length (s : Fin 4) (xs : List (Move n 4)) : (view s xs).length = xs.length+1 := by
  suffices h : ∀ c, (time c xs).length = xs.length+1 from h _
  induction xs with
  | nil => exact fun _ => rfl
  | cons a xs ih => intro c; rw [time,List.length_cons,ih,List.length_cons]

end Hanoi.Merge
end
