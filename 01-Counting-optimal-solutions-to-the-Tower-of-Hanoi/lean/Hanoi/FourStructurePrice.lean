module
public import Hanoi.Pivot
public import Hanoi.SplitConverse

/-!
# Three extra moves for the four-peg decomposition

An essential path with three additional ranks replaces the two-set
potential inequality in Appendix A. Each of the additional ranks is
moved once. The first and last moves use the pairs of free pegs.
-/

@[expose] public section
namespace Hanoi

open Essential Replay

private theorem augmented_price {n : Nat} {c : Board n 4}
    {xs : List (Move n 4)} (leg : LegalPath c xs) (all : ∀ i, Visits xs i)
    {s d : Fin 4} (sd : s ≠ d) (clear : ∀ i, run c xs i ≠ s ∧ run c xs i ≠ d)
    (hn : 2 ≤ n) : frameStewart 4 (n+1) + 7 ≤ 4 * (xs.length + 1) := by
  have ok := (appendBase leg sd clear).1
  obtain ⟨g,price,_,lower⟩ := grosu_exact 4 (n+1) (by decide)
  have bound := lower _ _ ok (by
    intro i
    rw [visits_append]
    induction i using Fin.lastCases with
    | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
    | cast i => exact .inl ((liftPath s leg).2.2.2.2 i (all i)))
  simp only [List.length_append, liftMoves, List.length_map, List.length_cons, List.length_nil] at bound
  split at price <;> omega

variable {n : Nat}

private def replaceBelow (b : Fin n) (c : Board n 4) (s : Board b.val 4) : Board n 4 :=
  fun i => if h : i.val < b.val then s ⟨i.val,h⟩ else c i

private theorem replace_run (b : Fin n) (c : Board n 4)
    {s : Board b.val 4} {xs : List (Move b.val 4)} (leg : LegalPath s xs) :
    ∃ ys, LegalPath (replaceBelow b c s) ys ∧
      run (replaceBelow b c s) ys = replaceBelow b c (run s xs) ∧ ys.length = xs.length := by
  induction xs generalizing s with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons m xs ih =>
    obtain ⟨i,a⟩ := m
    obtain ⟨ys,ly,ey,ny⟩ := ih leg.2
    have step : Legal (replaceBelow b c s) (belowIndex b i,a) := by
      refine ⟨by simpa [replaceBelow,belowIndex,i.isLt] using leg.1.1,?_⟩
      intro j lt
      have small : j.val < b.val := Nat.lt_trans lt i.isLt
      simpa [replaceBelow,belowIndex,i.isLt,small] using leg.1.2 ⟨j.val,small⟩ lt
    have upd : place (replaceBelow b c s) (belowIndex b i) a =
        replaceBelow b c (place s i a) := by
      funext j
      by_cases lt : j.val < b.val
      · simp [place,replaceBelow,belowIndex,lt,Fin.ext_iff]
      · have ne : j ≠ belowIndex b i := by simp [belowIndex,Fin.ext_iff]; omega
        simp [place,replaceBelow,ne,lt]
    exact ⟨(belowIndex b i,a)::ys, ⟨step,by rwa [upd]⟩,
      by rw [run,upd,ey,run], by simp [ny]⟩

/-- The two charges in the middle of the four-peg equality argument.
The smaller disks begin on at most two pegs avoiding Y. They reach
exactly their positions at the move of the largest clearing disk N.
Only their own moves are charged before that move. The suffix starts
just after the move of N and ends with s and d clear. -/
theorem four_early_essential {s d z Y u : Fin 4} (sd : s ≠ d) (uy : u ≠ Y)
    (b : Fin n) (N : Fin n) (bn : b < N) (c : Board n 4)
    (cb : c b = Y) (step : Legal c (N,z))
    (high : ∀ i, b < i → i ≠ N → c i = d)
    {a : Board b.val 4} {xs : List (Move b.val 4)}
    (free : ∀ i, a i ≠ u ∧ a i ≠ Y)
    (left : LegalPath a xs) (target : run a xs = belowBoard b c)
    {ys : List (Move n 4)} (right : LegalPath (place c N z) ys)
    (clear : ∀ i, run (place c N z) ys i ≠ s ∧ run (place c N z) ys i ≠ d)
    (split : ∀ i, i < b → c i = Y ∨ c i = d) :
    frameStewart 4 (n+1) ≤ 4 * (xs.length + ys.length) + 5 := by
  let start := place (replaceBelow b c a) b u
  have first : Legal start (b,Y) := by
    refine ⟨by simpa [start,place] using uy, ?_⟩
    intro i hi
    have h : i.val < b.val := hi
    simpa [start,place,replaceBelow,Fin.ne_of_lt hi,h] using free ⟨i.val,h⟩
  have arr : place start b Y = replaceBelow b c a := by
    funext i
    by_cases hi : i = b <;> simp [start,place,hi,replaceBelow,cb]
  obtain ⟨us,lu,eu,nu⟩ := replace_run b c left
  have same : replaceBelow b c (belowBoard b c) = c := by
    funext i
    by_cases hi : i.val < b.val <;> simp [replaceBelow,belowBoard,belowIndex,hi]
  rw [target,same] at eu
  let path := (b,Y)::(us ++ (N,z)::ys)
  have valid : LegalPath start path := by
    refine ⟨first, ?_⟩
    rw [arr]
    exact (legalPath_append ..).mpr ⟨lu,by rw [eu]; exact ⟨step,right⟩⟩
  have finish : run start path = run (place c N z) ys := by
    simp only [path,run,arr,run_append,eu]
  have seen : ∀ i, Visits path i := by
    intro i
    apply Classical.byContradiction
    intro no
    have fixed : ∀ m ∈ path, m.1 ≠ i := fun m hm e => no ⟨m,hm,e⟩
    have ib : i ≠ b := (fixed _ List.mem_cons_self).symm
    have iN : i ≠ N :=
      (fixed (N,z) (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).symm
    have atStart := run_stationary start i ((b,Y)::us) (by
      intro m hm
      apply fixed
      exact List.mem_append_left ((N,z)::ys) hm)
    rw [run,arr,eu] at atStart
    have atEnd := run_stationary start i path fixed
    rw [finish,← atStart] at atEnd
    have nd : c i ≠ d := fun eq => (clear i).2 (atEnd.trans eq)
    have lt : i < b := by
      apply Nat.lt_of_not_ge
      intro h
      exact nd (high i (by omega) iN)
    have cy := (split i lt).resolve_right nd
    have hi : i.val < b.val := lt
    have eq := atStart.symm.trans cy
    exact (free ⟨i.val,hi⟩).2 (by simpa [start,place,ib,replaceBelow,hi] using eq)
  have price := augmented_price valid seen sd (by rwa [finish]) (by omega)
  simp only [path,List.length_cons,List.length_append,nu] at price
  omega

open Replay.Gates

private theorem prepend_reads {c : Board n 4} {xs ys : List (Move n 4)}
    {W V : Request 4} (h : LegalPath c xs) (k : Reads (run c xs) ys W V) :
    ∃ U, Reads c (xs ++ ys) W U := by
  induction xs generalizing c with
  | nil => exact ⟨_, k⟩
  | cons a xs ih =>
    obtain ⟨i,p⟩ := a
    obtain ⟨_,r⟩ := ih h.2 k
    exact ⟨_, .move h.1 r⟩

private theorem gate_price {s z u Y v w : Fin 4}
    {a : Board n 4} {xs ys : List (Move n 4)}
    (first : ∀ i, a i ≠ s ∧ a i ≠ z)
    (leg : LegalPath a (xs ++ ys)) (middle : ∀ i, run a xs i ≠ u ∧ run a xs i ≠ Y)
    (last : ∀ i, run a (xs ++ ys) i ≠ v ∧ run a (xs ++ ys) i ≠ w)
    (all : ∀ i, Visits (xs ++ ys) i)
    (gates : Emits 3 [] [ends s z, ends u Y, ends v w] 3) :
    frameStewart 4 (n+3) ≤ 4 * (xs.length + ys.length) + 5 := by
  rw [run_append] at last
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  have tail : Reads (run (run a xs) ys) [] [ends v w] [ends v w] :=
    .see (fun i => by simp [ends,(last i).1,(last i).2]) (.done _)
  obtain ⟨_,endPath⟩ := prepend_reads ly tail
  rw [List.append_nil] at endPath
  obtain ⟨_,midPath⟩ := prepend_reads lx (.see (A := ends u Y)
    (fun i => by simp [ends,(middle i).1,(middle i).2]) endPath)
  have start : Feasible n [ends s z, ends u Y, ends v w] (xs.length + ys.length) :=
    ⟨_,_,_,.see (fun i => by simp [ends,(first i).1,(first i).2]) midPath, all, List.length_append⟩
  obtain ⟨_,c,us,play,hits,len⟩ := (convolution n 3 [] (xs.length + ys.length + 3)).mpr
    ⟨_,_,_,start,gates,rfl⟩
  obtain ⟨g,price,_,lower⟩ := grosu_exact 4 (n+3) (by decide)
  have bound := lower _ _ play.legal hits
  split at price <;> omega

/-- With a late arrival on Y, the smaller disks have three successive
pairs of free pegs. All ranks occur in the intervening moves. Three
additional ranks can move once each, giving the required essential cost
even when the arrival on Y comes from z. -/
theorem four_late_essential {s d z Y u : Fin 4}
    (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y) (dz : d ≠ z) (dy : d ≠ Y)
    (zy : z ≠ Y) (uy : u ≠ Y) {a : Board n 4} {xs ys : List (Move n 4)}
    (first : ∀ i, a i ≠ s ∧ a i ≠ z)
    (leg : LegalPath a (xs ++ ys)) (middle : ∀ i, run a xs i ≠ u ∧ run a xs i ≠ Y)
    (last : ∀ i, run a (xs ++ ys) i ≠ s ∧ run a (xs ++ ys) i ≠ d) :
    frameStewart 4 (n+3) ≤ 4 * (xs.length + ys.length) + 5 := by
  have all (i) : Visits (xs ++ ys) i := by
    apply Classical.byContradiction
    intro no
    have fixed : ∀ m ∈ xs ++ ys, m.1 ≠ i := fun m hm e => no ⟨_,hm,e⟩
    have same := run_stationary a i xs (fun m hm => fixed m (List.mem_append_left _ hm))
    have same' := run_stationary a i (xs ++ ys) fixed
    have A := first i
    have B := (middle i).2
    have C := (last i).2
    omega
  by_cases uz : u = z
  · subst u
    refine gate_price (s := z) (z := s) (v := d) (w := s) (fun i => (first i).symm)
      leg middle (fun i => (last i).symm) all ?_
    let c : Board 3 4 := fun i => if i = 0 then d else z
    refine ⟨c,[(1,s),(2,Y),(0,s)],.move ?_ (.move ?_ (.move ?_ (.done _))), ?_,rfl⟩
    · refine ⟨sz.symm,?_⟩
      intro i h
      change i < 1 at h
      have : i = 0 := by omega
      subst i
      exact ⟨dz,sd.symm⟩
    · refine ⟨zy,?_⟩
      intro i h
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨dz,dy⟩
      · exact ⟨sz,sy⟩
    · exact ⟨sd.symm,by intro i h; change i < 0 at h; omega⟩
    · intro i
      simp [Visits]
      omega
  · refine gate_price first leg middle last all ?_
    let c : Board 3 4 := fun i => if i = 1 then u else s
    refine ⟨c,[(0,z),(1,Y),(2,d)],.move ?_ (.move ?_ (.move ?_ (.done _))),?_,rfl⟩
    · exact ⟨sz,by intro i h; change i < 0 at h; omega⟩
    · refine ⟨uy,?_⟩
      intro i h
      change i < 1 at h
      have : i = 0 := by omega
      subst i
      exact ⟨Ne.symm uz,zy⟩
    · refine ⟨sd,?_⟩
      intro i h
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨sz.symm,dz.symm⟩
      · exact ⟨sy.symm,dy.symm⟩
    · intro i
      simp [Visits]
      omega

end Hanoi
end
