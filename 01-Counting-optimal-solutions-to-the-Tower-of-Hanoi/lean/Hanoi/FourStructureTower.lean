module
public import Hanoi.FourStructureBudget
public import Hanoi.Clearing

/-! The central tower on four pegs for every transfer of at least
ten disks. The argument uses the actual move list of an optimal path. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu

variable {n : Nat} {s d : Fin 4}

private theorem front_off {A : Board n 4 → Prop} {c : Board n 4} {xs ys : List (Move n 4)}
    (h : Throughout A c (xs ++ ys)) : Throughout A c xs := by
  induction xs generalizing c with
  | nil => cases ys with | nil => exact h | cons _ _ => exact h.1
  | cons m xs ih => exact ⟨h.1,ih h.2⟩

private theorem cost_before {Y : Fin 4} {xs : List (Move n 4)} (b : Fin n)
    (leg : LegalPath (fun _ => s) xs) (step : Legal (run (fun _ => s) xs) (b,Y)) :
    frameStewart 4 (b.val+1) ≤ 2*xs.length+1 := by
  have path : LegalPath (fun _ => s) (xs ++ [(b,Y)]) :=
    (legalPath_append ..).mpr ⟨leg,step,trivial⟩
  obtain ⟨a,l,ne,ev,len⟩ := first_departure_charged b s _ path
    ⟨(b,Y),List.mem_append_right _ List.mem_cons_self,rfl⟩
    (fun _ => true) (fun _ _ => rfl)
  simp at len
  have price := tower_bound_at_evacuation ne ev
    (show TowerLowerBound (b.val+1) 4 (frameStewart 4 (b.val+1)) from
      fun x y h => (frame_stewart_exact 4 _ (by decide) x y h).2)
  omega

/-- The smaller final pile contains exactly an initial interval of
ranks. The largest disk of this interval determines an optimal split. -/
theorem clearing_tower (large : 9 ≤ n) (sd : s ≠ d) {ms : List (Move n 4)}
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s) ms)
    (cost : 2 * ms.length + 1 = frameStewart 4 (n+1)) :
    ∃ (Y : Fin 4) (b : Fin n), s ≠ Y ∧ d ≠ Y ∧
      (∀ j, run (fun _ => s) ms j = Y ↔ j ≤ b) ∧
      frameStewart 4 (n+1) = 2 * frameStewart 4 (b.val+1) + frameStewart 3 (n-b.val) := by
  obtain ⟨b,N,Y,z,xs,ys,zs,e,bn,top,sy,dy,sz,dz,zy,off,base,fixed,split,count,_⟩ :=
    clearing_split large sd short cost
  subst ms
  let pre := xs ++ (b,Y)::ys
  let v := run (fun _ => s) pre
  let a := place (run (fun _ => s) xs) b Y
  let w := place v N z
  let r := N.val-b.val-1
  obtain ⟨_,lo,cap,gap⟩ := split_size large b N bn top split
  obtain ⟨lpre,step,tail⟩ := (legalPath_append _ pre _).mp short.legal
  obtain ⟨lx,arrival,ly⟩ := (legalPath_append ..).mp lpre
  have preOff := front_off (xs := pre) off
  have endOff : LargerAvoid b Y v := preOff.finish
  have midOff : Throughout (LargerAvoid b Y) a ys := (throughout_suffix _ _ _ _ preOff).2
  have tailOff : Throughout (LargerAvoid b Y) w zs := (throughout_suffix _ _ _ _ off).2
  have pair (i : Fin n) (hi : i < N) : v i=Y ∨ v i=d := by
    have p : v i ≠ s ∧ v i ≠ z := by simpa only [v,pre,base] using step.2 i hi
    omega
  have endPair (i : Fin n) : run w zs i ≠ s ∧ run w zs i ≠ d := by
    simpa only [w,v,pre,run_append,run] using short.evacuated i
  have beginAt : ∀ i, b < i → i < N → a i=s := by
    intro i hi _
    have still := larger_wait_for_departure _ b s xs (fun _ _ => rfl) lx
      (fun m hm => Fin.ne_of_lt (fixed m hm)) i (Fin.le_of_lt hi)
    simpa [a,place,Ne.symm (Fin.ne_of_lt hi)] using still
  have midAt : ∀ i, b < i → i < N → v i=d :=
    fun i low hi => (pair i hi).resolve_left (endOff i low)
  have postAt : ∀ i, b < i → i < N → w i=d := by
    intro i low hi
    simpa [w,place,Fin.ne_of_lt hi] using midAt i low hi
  have lastAt : ∀ i, b < i → i < N → run w zs i=z := by
    intro i low _
    have p := endPair i
    have h : run w zs i ≠ Y := tailOff.finish i low
    omega
  have cut : run a ys = v := by simp only [v,pre,a,run_append,run]
  have mid : Supported (belowBoard b v) Y d := fun i =>
    pair _ (Fin.lt_trans (show belowIndex b i < b from i.isLt) bn)
  have valid : LegalPath a ys := ly
  obtain ⟨ls,marks,len,sep,back⟩ := intermediate_spots b N sd sz sy dz dy zy
    valid midOff (by rw [cut]; exact mid) beginAt (by rw [cut]; exact midAt) count
  obtain ⟨alpha,hit⟩ := project_below b _ _ valid
  rw [cut] at hit
  have free : ∀ i, belowBoard b a i ≠ run (fun _ => s) xs b ∧ belowBoard b a i ≠ Y := by
    intro i
    have hi : belowIndex b i < b := i.isLt
    simpa [a,belowBoard,place,Fin.ne_of_lt hi] using arrival.2 _ hi
  have postPrice := suffix_price b N bn rfl lo cap sd tail endPair postAt
  change pile (active b.val) (belowBoard b w) d b.val + 2^r ≤ zs.length+1 at postPrice
  rw [show belowBoard b w = belowBoard b v from below_place_dropped b N (by omega) _ _] at postPrice
  have firstPrice := cost_before b lx arrival
  have bound := below_budget b ys
  have three : frameStewart 3 (n-b.val) = 4 * 2^r - 1 := by
    rw [frameStewart_recurrence.1,show n-b.val = r+2 by dsimp [r]; omega,Nat.pow_add,
      Nat.mul_comm]
  change _ + 1 = 2^r at count
  simp only [List.length_append,List.length_cons] at cost
  have pos := Nat.two_pow_pos r
  have money : 2*((belowMoves b ys).length + pile (active b.val) (belowBoard b v) d b.val)+1 ≤
      frameStewart 4 (b.val+1) := by omega
  obtain ⟨all,exactLen⟩ := marked_tower arrival.1 alpha free marks sep back
    (by rw [len]; exact gap) (by rw [hit]; exact mid) (by rw [hit]; exact money)
  rw [hit] at all
  have afterCost : 2^r ≤ zs.countP (fun m => decide (b < m.1)) + 1 :=
    four_intermediate_cost b N dz dy zy tail tailOff postAt lastAt
  have tailBudget := below_budget b zs
  have empty : belowMoves b zs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have unchanged := (project_below b w zs tail).2
  rw [empty,run,show belowBoard b w = belowBoard b v from below_place_dropped b N (by omega) _ _]
    at unchanged
  have stay := @largest_visitor_stays n 4 (fun p => p ≠ s ∧ p ≠ d) (fun _ => s)
    (xs ++ [(b,Y)]) (ys ++ (N,z)::zs) b Y
    (by simpa [List.append_assoc] using short) ⟨sy.symm,dy.symm⟩
    (by simp [run_append,run,place]) (by simpa [List.append_assoc] using off)
  refine ⟨Y,b,sy,dy,?_,split⟩
  intro j
  constructor
  · intro onPeg
    exact Nat.le_of_not_gt (fun hi => off.finish j hi onPeg)
  · intro low
    by_cases eq : j=b
    · subst j
      rw [List.append_assoc,List.cons_append,run_append,run,run_stationary _ _ _ stay]
      simp [place]
    · let i : Fin b.val := ⟨j.val,by omega⟩
      have h := congrFun unchanged i
      change belowBoard b v i = run w zs j at h
      rw [run_append,run]
      exact h.symm.trans (all i)

/-- At the unique central move of a four-peg optimal transfer, the
pile containing the smallest disk is an initial interval of ranks. -/
theorem central_four {n : Nat} (hn : 10 ≤ n+1) {s d : Fin 4} (sd : s ≠ d)
    {ms : List (Move (n+1) 4)} (opt : OptimalTransfer s d ms) :
    ∃ (Y : Fin 4) (b : Fin n), s ≠ Y ∧ d ≠ Y ∧
      ∀ j, run (fun _ => s) (ms.take (ms.length / 2)) j = Y ↔ j.val < b.succ.val := by
  obtain ⟨legal,last,cost⟩ := opt
  obtain ⟨xs,ys,rfl,fix,same,_,len,_,short,_⟩ :=
    shortest_clearing_halves (by decide) sd legal last cost
  simp only [List.length_append,List.length_cons] at cost
  have half : (xs ++ (Fin.last n,d)::ys).length / 2 = xs.length := by
    simp only [List.length_append,List.length_cons]
    omega
  rw [half,List.take_left]
  obtain ⟨Y,b,sy,dy,tower,_⟩ := clearing_tower (n:=n) (by omega) sd short
    (by rw [len]; change 2 * xs.length + 1 = frameStewart 4 (n+1); omega)
  refine ⟨Y,b,sy,dy,?_⟩
  intro j
  by_cases eq : j = Fin.last n
  · rw [eq,run_stationary _ _ xs (fun m hm => fix m (List.mem_append_left _ hm))]
    simp [sy]; omega
  · let i : Fin n := ⟨j.val,by have := Fin.val_last n; omega⟩
    have proj := (project_below (Fin.last n) (fun _ => s) xs
      ((legalPath_append ..).mp legal).1).2
    have ht := tower i
    change run (belowBoard (Fin.last n) (fun _ => s)) _ i = Y ↔ _ at ht
    rw [proj] at ht
    exact ht.trans (by simp [i,Fin.le_def]; omega)

end Hanoi.FourStructure
end
