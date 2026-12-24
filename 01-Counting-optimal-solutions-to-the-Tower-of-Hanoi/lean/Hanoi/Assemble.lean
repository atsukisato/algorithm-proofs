module
public import Hanoi.Decode

/-!
# The general encoding follows from the central tower

Both halves use the same allowance, since the reversed transfer is
shortest too. Neither the shortest split nor the peg is supplied to
the decoder by a path-counting assumption.
-/

@[expose] public section
namespace Hanoi
open Timing GeneralEncoding

variable {p n : Nat}

private theorem two_records {p : Nat} (hp : 4 ≤ p+1) :
    ∃ M e : Nat, ∀ k n, n ≤ start (p+2) (k+2) →
      ∀ (b : Fin n) (s d Y : Fin (p+2)), s ≠ d → s ≠ Y → d ≠ Y →
      ∀ (xs ys : List (Move n (p+2))),
      OptimalTransfer s d (xs++ys) →
      Throughout (fun u => ∀ j, b ≤ j → u j ≠ Y) (fun _ => s) (xs++ys) →
      OptimalTransfer s Y (belowMoves b xs) →
      OptimalTransfer Y d (belowMoves b ys) →
      OptimalTransfer (omitPeg Y s) (omitPeg Y d) (largeMoves b Y (xs++ys)) →
      ∃ u v, Recorded (M*(k+1)^e) (belowMoves b xs).length b Y (xs++ys) u ∧
        Recorded (M*(k+1)^e) (belowMoves b xs).length b Y
          (retrace (fun _ => s) (xs++ys)) v := by
  obtain ⟨M,e,H⟩ := first_record hp
  refine ⟨M,e,?_⟩
  intro k n hn b s d Y sd sy dy xs ys opt off small other big
  obtain ⟨u,hu⟩ := H k n hn b s d Y sd sy dy xs ys opt.1 off small big
  let c : Board n (p+2) := fun _ => s
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp opt.1
  have goalY : belowBoard b (run c xs) = fun _ => Y :=
    (project_below b c xs lx).2.symm.trans small.2.1
  have last : run c (xs++ys) = fun _ => d := opt.2.1
  have last' := last
  rw [run_append] at last'
  obtain ⟨rl,rf,_⟩ := retrace_spec (run c xs) ys ly
  rw [last'] at rl rf
  obtain ⟨ly',ey'⟩ := project_below b _ _ rl
  rw [rf,goalY] at ey'
  have backSmall : OptimalTransfer d Y (belowMoves b (retrace (run c xs) ys)) :=
    ⟨ly',ey',(app_length ..).trans other.2.2⟩
  obtain ⟨lb,eb,nb⟩ := retrace_spec c (xs++ys) opt.1
  have ob := back_off _ c (xs++ys) opt.1 off
  rw [last] at lb eb ob
  obtain ⟨lg,eg⟩ := large_projection b Y lb ob
  rw [eb] at eg
  have len : (largeMoves b Y (retrace c (xs++ys))).length =
      (largeMoves b Y (xs++ys)).length := by
    have h := projection_partition b Y (retrace c (xs++ys))
    rw [nb,app_length] at h
    have := projection_partition b Y (xs++ys)
    omega
  have backBig : OptimalTransfer (omitPeg Y d) (omitPeg Y s)
      (largeMoves b Y (retrace c (xs++ys))) := ⟨lg,eg,len.trans big.2.2⟩
  rw [back_append] at lb ob backBig
  obtain ⟨v,hv⟩ := H k n hn b d s Y sd.symm dy sy _ _ lb ob backSmall backBig
  rw [← back_append,app_length,other.2.2,← small.2.2] at hv
  exact ⟨u,v,hu,hv⟩

private theorem pivot_split {i : Nat} {s d Y : Fin (i+4)} {ms : List (Move (n+1) (i+4))}
    (sd : s ≠ d) (sy : s ≠ Y) (dy : d ≠ Y) (opt : OptimalTransfer s d ms)
    (b : Fin n) (tower : ∀ j, run (fun _ => s) (ms.take (ms.length / 2)) j = Y ↔
      j.val < b.succ.val) :
    ∃ xs ys, ms = xs++ys ∧
      OptimalTransfer s Y (belowMoves b.succ xs) ∧
      OptimalTransfer Y d (belowMoves b.succ ys) ∧
      OptimalTransfer (omitPeg Y s) (omitPeg Y d) (largeMoves b.succ Y ms) ∧
      Throughout (fun u => ∀ j, b.succ ≤ j → u j ≠ Y) (fun _ => s) ms := by
  obtain ⟨_,left,right,big,off⟩ := optimal_transfer_at_pivot sd sy dy opt b tower
  obtain ⟨xs,ys,rfl,_,same,_⟩ :=
    shortest_clearing_halves (by omega) sd opt.1 opt.2.1 opt.2.2
  have center : (xs ++ (Fin.last n,d)::ys).length / 2 = xs.length := by
    simp only [List.length_append,List.length_cons]; omega
  rw [center,List.take_left] at left
  rw [center,show (xs++(Fin.last n,d)::ys).drop (xs.length+1) = ys by
        simp [List.drop_append]] at right
  refine ⟨xs,(Fin.last n,d)::ys,rfl,left,?_,big,off⟩
  rw [belowMoves,dite_eq_right (show ¬(Fin.last n).val < b.succ.val by simp; omega)]
  exact right

private theorem encode (b : Fin n) {s d Y : Fin (p+2)} (hs : s.val = 0) (hd : d.val = 1)
    (hy : 2 ≤ Y.val) (xs ys : List (Move n (p+2))) (leg : LegalPath (fun _ => s) (xs++ys))
    (off : Throughout (fun u => ∀ j, b ≤ j → u j ≠ Y) (fun _ => s) (xs++ys))
    (small : OptimalTransfer s Y (belowMoves b xs)) (other : OptimalTransfer Y d (belowMoves b ys))
    (big : OptimalTransfer (omitPeg Y s) (omitPeg Y d) (largeMoves b Y (xs++ys)))
    {u v : List Nat} {L : Nat}
    (hu : Recorded L (belowMoves b xs).length b Y (xs++ys) u)
    (hv : Recorded L (belowMoves b xs).length b Y (retrace (fun _ => s) (xs++ys)) v) :
    ∃ (x z : List (State b.val)) (w : List (State (n-b.val))),
      finishes (p+2) (fun _ => 0) x ∧ finishes (p+2) (fun _ => 0) z ∧
      finishes (p+1) (fun _ => 0) w ∧
      boardTrace (fun _ => s) (xs++ys) = merge (p+1) n Y.val x z w u v := by
  have sd : s ≠ d := by omega
  have sy : s ≠ Y := by omega
  have dy : d ≠ Y := by omega
  obtain ⟨x,hx,ex,lx⟩ := normalize d Y s Y (by simp [Parking.exchange,sd,sy,hs])
    (by simp [Parking.exchange,Ne.symm dy,hd]) _ small
  obtain ⟨z,hz,ez,_⟩ := normalize s Y Y d (by simp [Parking.exchange,Ne.symm sy,hs])
    (by simp [Parking.exchange,Ne.symm sd,dy,hd]) _ other
  rw [hd] at ex
  rw [hs] at ez
  have os : (omitPeg Y s).val = 0 := by
    simp [omitPeg,hs,show 0 < Y.val by omega]
  have od : (omitPeg Y d).val = 1 := by
    simp [omitPeg,hd,show 1 < Y.val by omega]
  refine ⟨x,z,boardTrace (fun _ => omitPeg Y s) (largeMoves b Y (xs++ys)),hx,hz,?_,?_⟩
  · rw [show (fun _ : Fin (n-b.val) => 0) = boardState (fun _ => omitPeg Y s) by
       exact funext fun _ => os.symm]
    exact (finishes_iff_trace _ _ od _).mpr ⟨_,big.1,big.2.1,rfl⟩
  · have total : (belowMoves b (xs++ys)).length = (belowMoves b xs).length +
        (belowMoves b xs).length := by
      rw [below_append,List.length_append,small.2.2,other.2.2]
    have eq := unpack_correct b Y s hs hy _ total hu hv leg off
    rw [below_append,trace_append _ (belowMoves b xs),small.2.1] at eq
    rwa [merge,ex,ez,lx]

/-- The whole upper counting argument above four pegs needs just the
tower at the central move. -/
theorem cover_of_central (tower : CentralTower) : GeneralPathCover := by
  intro p hp
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  obtain ⟨K,T⟩ := tower i hp
  obtain ⟨M,e,H⟩ := two_records (p := i+2) hp
  refine ⟨K,M,e,?_⟩
  intro k hk r hr
  let s : Fin (i+4) := ⟨0,by omega⟩
  let d : Fin (i+4) := ⟨1,by omega⟩
  have sd : s ≠ d := by simp [s,d]
  let N := start (i+4) (k+1)+r
  have hn : N ≤ start (i+4) (k+2) := by
    rw [start_succ (by omega) (k+1)]; unfold N; exact Nat.add_le_add_left hr _
  have pos : 0 < N := by
    have h : 0 < start (i+4) (k+1) := by
      clear hn hr hk N
      induction k with
      | zero => rw [start_one (by omega)]; decide
      | succ k ih => rw [start_succ (by omega) (k+1)]; omega
    unfold N; omega
  dsimp only
  generalize he : start (i+4) (k+1)+r = n
  change N = n at he
  cases n with
  | zero => omega
  | succ n =>
    intro states len legal
    have h0 : (fun _ : Fin (n+1) => 0) = boardState (fun _ => s) := rfl
    rw [h0] at legal
    obtain ⟨ms,leg,last,rfl⟩ := (finishes_iff_trace _ d rfl _).mp legal
    rw [boardTrace_length] at len
    have opt : OptimalTransfer s d ms := ⟨leg,last,len⟩
    obtain ⟨Y,b,sy,dy,park⟩ := T k hk r hr n he.symm sd opt
    obtain ⟨xs,ys,rfl,small,other,big,off⟩ := pivot_split sd sy dy opt b park
    have hy : 2 ≤ Y.val := by simp [s,d,Fin.ext_iff] at sy dy; omega
    obtain ⟨u,v,hu,hv⟩ := H k _ (he ▸ hn) b.succ s d Y sd sy dy xs ys opt off small other big
    obtain ⟨x,z,w,hx,hz,hw,eq⟩ := encode b.succ rfl rfl hy xs ys leg off small other big hu hv
    refine ⟨b.succ.val,n+1-b.succ.val,by omega,Y.val,hy,by omega,x,z,w,u,v,hx,hz,hw,
      hu.1,hv.1,?_,?_,eq⟩
    · rw [boardTrace_length]; exact hu.2.1
    · rw [boardTrace_length,← (retrace_spec _ _ leg).2.2]; exact hv.2.1

end Hanoi
end
