module
public import Hanoi.GeneralCover

/-!
# Recovering a path from its three traces and two lists of timestamps
-/

@[expose] public section
namespace Hanoi.GeneralEncoding
open Timing
variable {n p : Nat}

theorem trace_append (c : Board n p) (xs ys : List (Move n p)) :
    boardTrace c (xs++ys) = boardTrace c xs ++ boardTrace (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,boardTrace,run,ih]

private theorem get_state (c : Board n p) (xs ys : List (Move n p)) (default : State n) :
    (boardState c :: boardTrace c (xs++ys)).getD xs.length default = boardState (run c xs) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,t⟩ := a
    exact ih (place c i t)

private theorem trace_at (c : Board n p) (ms : List (Move n p)) (i : Nat)
    (hi : i < (boardTrace c ms).length) :
    (boardTrace c ms)[i] = boardState (run c (ms.take (i+1))) := by
  induction ms generalizing c i with
  | nil => simp [boardTrace] at hi
  | cons a xs ih =>
    obtain ⟨d,t⟩ := a
    cases i with
    | zero => rfl
    | succ i =>
      exact ih (place c d t) i (Nat.lt_of_succ_lt_succ hi)

private theorem progress {m L : Nat} (b : Fin n) (Y : Fin (p+2)) (c : Board n (p+2))
    (l r : List (Move n (p+2))) (u v : List Nat)
    (total : (belowMoves b (l++r)).length = m+m)
    (early : Recorded L m b Y (l++r) u)
    (late : Recorded L m b Y (retrace c (l++r)) v)
    (leg : LegalPath c (l++r)) :
    largeSoFar m (largeMoves b Y (l++r)).length (l++r).length l.length u v =
      (largeMoves b Y l).length := by
  obtain ⟨ul,ue⟩ := early.2.2 l r rfl
  obtain ⟨vl,ve⟩ := late.2.2 _ _ (back_append c l r)
  have rev := (retrace_spec _ _ ((legalPath_append ..).mp leg).2).2.2
  have same := app_length b (run c l) r
  have part := projection_partition b Y (retrace (run c l) r)
  simp only [rev,same] at part vl ve
  rw [below_append,List.length_append] at total
  rw [largeSoFar,large_append,List.length_append,List.length_append,Nat.add_sub_cancel_left]
  have := projection_partition b Y l
  have := projection_partition b Y r
  omega

private theorem restore_omit (Y a : Fin (p+2)) (ha : a ≠ Y) :
    restore Y.val (omitPeg Y a).val = a.val := by
  have he := congrArg Fin.val (Replay.lift_omit Y a ha)
  unfold Replay.liftPeg at he
  unfold restore
  by_cases h : (omitPeg Y a).val < Y.val <;> simp only [h,↓reduceIte] at he ⊢ <;> exact he

theorem unpack_correct (b : Fin n) (Y s : Fin (p+2)) (hs : s.val = 0) (hy : 2 ≤ Y.val)
    {L m : Nat} (ms : List (Move n (p+2))) {u v : List Nat}
    (total : (belowMoves b ms).length = m+m)
    (early : Recorded L m b Y ms u)
    (late : Recorded L m b Y (retrace (fun _ => s) ms) v)
    (leg : LegalPath (fun _ => s) ms)
    (off : Throughout (fun c => ∀ i, b ≤ i → c i ≠ Y) (fun _ => s) ms) :
    boardTrace (fun _ => s) ms = unpack n Y.val m
      (boardTrace (fun _ => s) (belowMoves b ms))
      (boardTrace (fun _ => omitPeg Y s) (largeMoves b Y ms)) u v := by
  let c : Board n (p+2) := fun _ => s
  have eqs : (fun _ : Fin b.val => 0) = boardState (belowBoard b c) := funext fun _ => hs.symm
  have eqb : (fun _ : Fin (n-b.val) => 0) = boardState (largeBoard b Y c) := by
    funext i; simp [boardState,largeBoard,c,omitPeg,hs,show 0 < Y.val by omega]
  have len := projection_partition b Y ms
  apply List.ext_getElem
  · simp only [unpack,List.length_map,List.length_range,boardTrace_length]; omega
  intro i hi hi'
  rw [trace_at]
  simp only [unpack,List.getElem_map,List.getElem_range,boardTrace_length,len]
  let l := ms.take (i+1)
  let r := ms.drop (i+1)
  have eq : ms = l++r := (List.take_append_drop _ _).symm
  have hl : l.length = i+1 := by
    rw [boardTrace_length] at hi
    simp [l,Nat.min_eq_left (show i+1 ≤ ms.length by omega)]
  have clock : largeSoFar m (largeMoves b Y ms).length ms.length (i+1) u v =
      (largeMoves b Y l).length := by
    have h := progress b Y c l r u v (eq ▸ total) (eq ▸ early) (eq ▸ late) (eq ▸ leg)
    rwa [← eq,hl] at h
  have left := ((legalPath_append c l r).mp (eq ▸ leg)).1
  have safe := ((throughout_join _ c l r).mp (eq ▸ off)).1
  have small := (project_below b c l left).2
  have large := (large_projection b Y left safe).2
  have time : i+1-(largeMoves b Y l).length = (belowMoves b l).length := by
    have := projection_partition b Y l; omega
  funext j
  simp only [clock,time]
  by_cases hj : j.val < b.val
  · rw [dite_eq_left hj,eqs]
    have state := get_state (belowBoard b c) (belowMoves b l) (belowMoves b r) (boardState (belowBoard b c))
    rw [← below_append,← eq,small] at state
    rw [show boardTrace (fun _ => s) (belowMoves b ms) =
        boardTrace (belowBoard b c) (belowMoves b ms) from rfl,state]
    rfl
  · have hb : j.val-b.val < n-b.val := by omega
    rw [dite_eq_right hj,dite_eq_left hb,eqb]
    have state := get_state (largeBoard b Y c) (largeMoves b Y l) (largeMoves b Y r) (boardState (largeBoard b Y c))
    rw [← large_append,← eq,large] at state
    rw [show boardTrace (fun _ => omitPeg Y s) (largeMoves b Y ms) =
        boardTrace (largeBoard b Y c) (largeMoves b Y ms) from rfl,state]
    change (run c l j).val = restore Y.val (omitPeg Y (run c l ⟨b.val+(j.val-b.val),by omega⟩)).val
    rw [show (⟨b.val+(j.val-b.val),by omega⟩ : Fin n) = j by ext; simp; omega]
    exact (restore_omit Y _ (safe.finish j (by omega))).symm

private theorem undo_exchange (x y a : Fin p) :
    swapPeg x.val y.val (Parking.exchange x y a).val = a.val := by
  unfold swapPeg Parking.exchange
  split <;> split <;> grind [Fin.ext_iff]

private theorem rename_trace (x y : Fin p) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) :
    let f := Parking.exchange x y
    ∃ ys, LegalPath (f ∘ c) ys ∧ run (f ∘ c) ys = f ∘ run c xs ∧
      (boardTrace (f ∘ c) ys).map (fun s i => swapPeg x.val y.val (s i)) = boardTrace c xs := by
  let f := Parking.exchange x y
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl⟩
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    obtain ⟨ys,ly,ey,ty⟩ := ih _ leg.2
    have eq : place (f ∘ c) i (f t) = f ∘ place c i t := by
      funext j; by_cases h : j = i <;> simp [place,h]
    have step : Legal (f ∘ c) (i,f t) := by
      refine ⟨fun e => leg.1.1 (Parking.exchange_inj x y e),fun j h => ?_⟩
      exact ⟨fun e => (leg.1.2 j h).1 (Parking.exchange_inj x y e),
        fun e => (leg.1.2 j h).2 (Parking.exchange_inj x y e)⟩
    refine ⟨(i,f t)::ys,⟨step,by rw [eq]; exact ly⟩,by rw [run,eq]; exact ey,?_⟩
    rw [boardTrace,boardTrace,List.map_cons,eq]
    rw [ty]
    exact congrArg (fun a => a :: boardTrace (place c i t) xs)
      (funext fun j => undo_exchange x y (place c i t j))

theorem normalize (x y s t : Fin p) (hz : (Parking.exchange x y s).val = 0)
    (ho : (Parking.exchange x y t).val = 1) (ms : List (Move n p)) (opt : OptimalTransfer s t ms) :
    ∃ xs, finishes p (fun _ => 0) xs ∧
      xs.map (fun a i => swapPeg x.val y.val (a i)) = boardTrace (fun _ => s) ms ∧
      xs.length = ms.length := by
  obtain ⟨ys,ly,ey,ty⟩ := rename_trace x y _ _ opt.1
  refine ⟨_,?_,ty,?_⟩
  · rw [show (fun _ : Fin n => 0) = boardState (Parking.exchange x y ∘ (fun _ => s)) by
          exact funext fun _ => hz.symm]
    exact (finishes_iff_trace _ _ ho _).mpr ⟨ys,ly,by rw [ey,opt.2.1]; rfl,rfl⟩
  · have := congrArg List.length ty
    rwa [List.length_map,boardTrace_length (fun _ => s)] at this

end Hanoi.GeneralEncoding
end
