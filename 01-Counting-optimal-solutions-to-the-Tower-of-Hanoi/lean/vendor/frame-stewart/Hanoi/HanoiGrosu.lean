module

public import HanoiEssential

@[expose] public section

/-! Essential paths for the four- and five-peg estimates used at the cutoff.
The splitting inequality is Lemma 11 of Grosu (Chen and Shen, Corollary 1). -/
namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n p a b G : Nat}

theorem ranks_sorted (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa using lt

/-- Count the ranks missed by a path shorter than a known essential bound,
within an arbitrary sorted list of candidate disks. -/
private theorem missing_disks (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (bound : EssentialLowerBound a p G) (c : Board n p) (ms : List (Move n p))
    (legal : LegalPath c ms) (short : ms.length < G) :
    ∃ missing : List (Fin n), missing.Pairwise (· < ·) ∧
      (∀ d, d ∈ missing ↔ d ∈ ds ∧ ¬ Visits ms d) ∧ ds.length < a+missing.length := by
  classical
  let hit := fun i : Fin n => decide (Visits ms i)
  let active := ds.filter hit
  let missing := ds.filter (fun i => !hit i)
  have few : active.length < a := by
    apply Nat.lt_of_not_ge
    intro many
    obtain ⟨ys,hy,_,cost,vis⟩ := replay active.get (order_get active (sorted.filter _))
      (fun _ => True) id (fun _ _ _ _ e => e) c ms legal (everywhere _ _ (fun _ _ => trivial))
    have lower := bound.mono many _ ys hy (fun i => vis i
      (of_decide_eq_true (List.mem_filter.mp (List.get_mem active i)).2))
    omega
  have sizes := List.length_eq_countP_add_countP hit (l := ds)
  simp only [List.countP_eq_length_filter] at sizes
  have flip : (fun d => decide (¬hit d = true)) = (fun d => !hit d) := by
    funext d; cases hit d <;> rfl
  rw [flip] at sizes
  refine ⟨missing,sorted.filter _,fun d => ?_,by dsimp [missing,active] at *; omega⟩
  simp [missing,hit]

/-- Remove the middle move from a putatively short path. Each half is
shorter than G. Among the remaining disks choose the smallest one missed by
either half. In that half it blocks a peg for all disks missed by the other. -/
theorem split_essential (full : EssentialLowerBound a (p+2) G)
    (reduced : EssentialLowerBound b (p+1) G) (apos : 0 < a) (bpos : 0 < b) :
    EssentialLowerBound (a+b) (p+2) (2*G) := by
  intro c ms legal all
  apply Nat.le_of_not_gt
  intro short
  have nonempty : ms ≠ [] := by
    intro eq
    obtain ⟨m,hm,_⟩ := all ⟨0,by omega⟩
    simp [eq] at hm
  let xs := ms.take (ms.length/2)
  let rest := ms.drop (ms.length/2)
  have split : xs++rest=ms := List.take_append_drop ..
  have positive : 0 < ms.length := List.length_pos_iff.mpr nonempty
  have restLen : rest.length=ms.length-ms.length/2 := List.length_drop
  obtain ⟨mid,ys,eq⟩ : ∃ mid ys, rest=mid::ys := by
    cases h : rest with
    | nil => rw [h] at restLen; simp at restLen; omega
    | cons m ms => exact ⟨m,ms,rfl⟩
  rw [eq] at split restLen
  simp only [List.length_cons] at restLen
  have frontLen : xs.length=min (ms.length/2) ms.length := List.length_take
  have parts := (legalPath_append ..).mp (split ▸ legal)
  let ds := (List.finRange (a+b)).erase mid.1
  have sorted := (ranks_sorted (a+b)).erase mid.1
  have memMid : mid.1 ∈ List.finRange (a+b) := List.mem_iff_get.mpr ⟨⟨mid.1,by simp⟩,by simp⟩
  have size : ds.length=a+b-1 := by simp [ds,List.length_erase_of_mem memMid]
  have nodup := (ranks_sorted (a+b)).imp (fun h => Fin.ne_of_lt h)
  have either (d : Fin (a+b)) (hd : d ∈ ds) : Visits xs d ∨ Visits ys d := by
    obtain ⟨m,hm,e⟩ := all d
    rw [←split] at hm
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl ⟨m,h,e⟩
    · rcases List.mem_cons.mp h with rfl | h
      · have distinct := ((List.Nodup.mem_erase_iff nodup).mp hd).1
        exact False.elim (distinct e.symm)
      · exact Or.inr ⟨m,h,e⟩
  obtain ⟨left,ls,lmem,lc⟩ := missing_disks ds sorted full c xs parts.1 (by omega)
  obtain ⟨right,rs,rmem,rc⟩ := missing_disks ds sorted full _ ys parts.2.2 (by omega)
  have manyL : b ≤ left.length := by omega
  have manyR : b ≤ right.length := by omega
  let l := left.get ⟨0,by omega⟩
  let r := right.get ⟨0,by omega⟩
  have lh := (lmem l).mp (List.get_mem _ _)
  have rh := (rmem r).mp (List.get_mem _ _)
  have leFirst {ds : List (Fin (a+b))} (ss : ds.Pairwise (· < ·)) (pos : 0 < ds.length) :
      ∀ d ∈ ds, ds.get ⟨0,pos⟩ ≤ d := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hd
    by_cases zero : i.val=0
    · have eq : i=⟨0,pos⟩ := Fin.ext zero
      rw [eq]; exact Fin.le_refl _
    · exact Fin.le_of_lt (order_get ds ss ⟨0,pos⟩ i (by change 0 < i.val; omega))
  by_cases lt : l < r
  · have lower := behind_fixed l right rs (fun d hd => Fin.lt_of_lt_of_le lt (leFirst rs _ d hd))
      c xs parts.1 lh.2 (fun d hd => (either d ((rmem d).mp hd).1).resolve_right ((rmem d).mp hd).2)
      reduced manyR
    omega
  · have different : r ≠ l := by
      intro e
      have moved := (either l lh.1).resolve_left lh.2
      rw [←e] at moved
      exact rh.2 moved
    have lt' : r < l := by omega
    have lower := behind_fixed r left ls (fun d hd => Fin.lt_of_lt_of_le lt' (leFirst ls _ d hd))
      _ ys parts.2.2 rh.2 (fun d hd => (either d ((lmem d).mp hd).1).resolve_left ((lmem d).mp hd).2)
      reduced manyL
    omega


theorem distinct_count {α : Type} [DecidableEq α] (ds xs : List α)
    (nodup : ds.Nodup) (sub : ∀ d ∈ ds, d ∈ xs) : ds.length ≤ xs.length := by
  induction xs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds => have := sub d List.mem_cons_self; contradiction
  | cons x xs ih =>
    have shorter := ih (ds.erase x) (nodup.erase _) (by
      intro d hd
      obtain ⟨ne,mem⟩ := nodup.mem_erase_iff.mp hd
      exact (List.mem_cons.mp (sub d mem)).resolve_left ne)
    by_cases mem : x ∈ ds
    · rw [List.length_erase_of_mem mem] at shorter
      simp only [List.length_cons]; omega
    · simpa [List.erase_of_not_mem mem] using Nat.le_step shorter

theorem disk_count (n p : Nat) : EssentialLowerBound n p n := by
  intro c ms legal all
  have h := distinct_count (List.finRange n) (ms.map Prod.fst)
    ((ranks_sorted n).imp (fun h => Fin.ne_of_lt h)) (fun d _ => List.mem_map.mpr (all d))
  simpa using h

private theorem weaken {n p A B : Nat} (h : EssentialLowerBound n p A) (le : B ≤ A) :
    EssentialLowerBound n p B :=
  fun c ms legal all => Nat.le_trans le (h c ms legal all)

/-- A triangular block of larger disks pays for either step of the
five-peg induction, using the four-peg essential lower bound. -/
private theorem triangular_block (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (m : Nat) (large : 6 ≤ m) : EssentialLowerBound (tri m) 4 ((2*m+2)*2^(m-6)) := by
  have size := tri_mono large
  apply weaken (four (tri m) (Nat.le_trans (by decide : 3 ≤ tri 6) size))
  have value := four_formula m 0 (Nat.zero_le _)
  simp only [Nat.add_zero,IntervalBound.four,if_neg (show m ≠ 0 by omega)] at value
  rw [value]
  have pow : 2^m=64*2^(m-6) := by conv => lhs; rw [show m=6+(m-6) by omega,Nat.pow_add]
  have coeff := Nat.mul_le_mul_right (2^(m-6)) (show 4*(2*m+2) ≤ (m-1)*64 by omega)
  rw [Nat.mul_assoc 4] at coeff
  rw [pow,←Nat.mul_assoc]; omega

/-- Grosu's two induction cases at five pegs. At the top of a level we
reuse its t=0 estimate. At lower positions we descend to (m-1,t+1). -/
theorem five_level_essential (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (m : Nat) (large : 6 ≤ m) (t : Nat) (slot : t ≤ m) :
    EssentialLowerBound (tet m+tri t+1) 5 ((m+t)*2^(m-6)) := by
  induction large generalizing t with
  | refl =>
    apply weaken (disk_count _ _)
    have size : tet 6=56 := by decide
    simp only [size,Nat.sub_self,Nat.pow_zero,Nat.mul_one]; omega
  | @step m large ih =>
    change 6 ≤ m at large
    let q := 2^(m-6)
    have pow : 2^((m+1)-6)=2*q := by
      rw [show m+1-6=(m-6)+1 by omega,Nat.pow_succ]; exact Nat.mul_comm _ _
    have pos := tri_mono large
    have plenty : 0 < tri m := Nat.lt_of_lt_of_le (by decide : 0 < tri 6) pos
    have fourBlock := triangular_block four m large
    have pay (u : Nat) (h : u ≤ m+1) : EssentialLowerBound (tri m) 4 ((m+1+u)*q) :=
      weaken fourBlock (Nat.mul_le_mul_right _ (by omega))
    have small (u : Nat) (hu : u < m) :
        EssentialLowerBound (tet (m+1)+tri u+1) 5 ((m+1+u)*(2*q)) := by
      have lower := ih (u+1) (by omega)
      rw [show m+(u+1)=m+1+u by omega] at lower
      have step := split_essential lower (pay u (by omega)) (by omega) plenty
      have room : (tet m+tri (u+1)+1)+tri m ≤ tet (m+1)+tri u+1 := by
        simp only [tet,tri_succ]; omega
      rw [show (m+1+u)*(2*q)=2*((m+1+u)*q) by ac_rfl]
      exact step.mono room
    rw [pow]
    by_cases low : t < m
    · exact small t low
    · have zero := small 0 (by omega)
      change EssentialLowerBound (tet (m+1)+0+1) 5 ((m+1+0)*(2*q)) at zero
      simp only [Nat.add_zero] at zero
      have pref := weaken zero (Nat.le_trans (Nat.mul_le_mul_right q (show m+1+t ≤ (m+1)*2 by omega))
        (Nat.le_of_eq (Nat.mul_assoc ..)))
      have step := split_essential pref (pay t slot) (by omega) plenty
      have room : (tet (m+1)+1)+tri m ≤ tet (m+1)+tri t+1 := by
        have := tri_mono (show m ≤ t by omega); omega
      rw [show (m+1+t)*(2*q)=2*((m+1+t)*q) by ac_rfl]
      exact step.mono room

/-- The five-peg premise used by the cutoff, derived from the four-peg
essential lower bound. The terminal slot is m=t=w-1. -/
theorem five_tetrahedral (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (w : Nat) (large : 7 ≤ w) : EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6)) := by
  obtain ⟨m,rfl⟩ : ∃ m, w=m+1 := ⟨w-1,by omega⟩
  have atEnd := five_level_essential four m (by omega) m (Nat.le_refl _)
  have room : tet m + tri m + 1 ≤ tet (m+1) := by rw [tet,tri_succ]; omega
  have eq : (m+1-1)*2^(m+1-6)=(m+m)*2^(m-6) := by
    rw [show m+1-1=m by omega,show m+1-6=(m-6)+1 by omega,Nat.pow_succ,Nat.add_mul,←Nat.mul_assoc]; omega
  rw [eq]; exact atEnd.mono room


/-- For three through six disks the sharp four-peg lower bound is just
one move per disk. -/
theorem four_small (y : Nat) (lo : 3 ≤ y) (hi : y ≤ 6) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  let e := y-3
  have value := four_level 2 e (by dsimp [e]; omega)
  change frameFour (3+e)=5+4*e at value
  rw [show 3+e=y by dsimp [e]; omega] at value
  apply weaken (disk_count _ _)
  dsimp [e] at value; omega

/-- Integer form of Grosu's Lemma 15. -/
theorem four_successor (k : Nat) (big : 2 ≤ k) : frameFour (k+1)+1 ≤ 2*frameFour k := by
  obtain ⟨v,e,coord,slot,_⟩ := coordinates k
  have now := four_level v e (by omega)
  have next := four_level v (e+1) (by omega)
  rw [←Nat.add_assoc,coord,Nat.mul_succ] at next
  rw [coord] at now
  have price := four_formula v e slot
  rw [coord] at price
  have nonzero : v ≠ 0 := by
    intro eq; subst v; have : e=0 := by omega
    subst e; change 0=k at coord; omega
  have enough : 1 ≤ v-1+e := by
    by_cases one : v=1
    · subst v; change 1+e=k at coord; omega
    · omega
  simp only [IntervalBound.four,if_neg nonzero] at price
  have lower := Nat.mul_le_mul_right (2^v) enough
  rw [Nat.one_mul] at lower
  omega

/-- The empty-spare-peg case in the proof of Theorem 5. At a largest-disk
move all smaller disks occupy one peg. From this tower the next smaller
disk must be reached on at least one side of the cut. -/
theorem four_one_stack {k : Nat} (pos : 1 ≤ k) (four : TowerLowerBound (k+1) 4 (frameFour (k+1)))
    (c : Board (k+2) 4) (xs ys : List (Move (k+2) 4)) (dst R : Fin 4)
    (legal : LegalPath c (xs++(Fin.last (k+1),dst)::ys))
    (stack : belowBoard (Fin.last (k+1)) (run c xs) = fun _ => R)
    (second : Visits (xs++(Fin.last (k+1),dst)::ys) (belowIndex (Fin.last (k+1)) (Fin.last k))) :
    (frameFour (k+2)+7)/4 ≤ (xs++(Fin.last (k+1),dst)::ys).length := by
  let b := Fin.last (k+1)
  let s := Fin.last k
  have parts := (legalPath_append ..).mp legal
  obtain ⟨hl,atCut⟩ := project_below b c xs parts.1
  obtain ⟨hr,_⟩ := project_below b _ ys parts.2.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst,←atCut] at hr
  have path := (legalPath_append ..).mpr ⟨hl,hr⟩
  have hit : Visits (belowMoves b xs++belowMoves b ys) s := by
    obtain ⟨m,hm,eq⟩ := second
    have side : Visits xs (belowIndex b s) ∨ Visits ys (belowIndex b s) := by
      rcases List.mem_append.mp hm with h | h
      · exact Or.inl ⟨_,h,eq⟩
      · rcases List.mem_cons.mp h with rfl | h
        · have ne : belowIndex b s < b := s.isLt
          exact False.elim (Fin.ne_of_lt ne eq.symm)
        · exact Or.inr ⟨_,h,eq⟩
    rcases side with h | h
    · obtain ⟨m,hm,eq⟩ := below_retains_visit (b := b) s h
      exact ⟨m,List.mem_append_left _ hm,eq⟩
    · obtain ⟨m,hm,eq⟩ := below_retains_visit (b := b) s h
      exact ⟨m,List.mem_append_right _ hm,eq⟩
  have tower : run (belowBoard b c) (belowMoves b xs) = fun _ => R := atCut.trans stack
  have prep : Reach (run (belowBoard b c) (belowMoves b xs) ∘ id) (fun _ => R) 0 := by
    rw [tower]; exact Reach.refl _
  have cost := tower_at_visit id (fun _ _ h => h) _ _ _ path hit R prep four
  have left := belowMoves_length_le b xs
  have right := belowMoves_length_le b ys
  have step : frameFour (k+2)+1 ≤ 2*frameFour (k+1) := four_successor (k+1) (by omega)
  simp only [List.length_append,List.length_cons]
  omega


theorem stationary_of_zero (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (zero : movesOf [d] ms=0) : run c ms d=c d := by
  apply run_stationary
  simpa [movesOf,List.countP_eq_zero] using zero

/-- Before a cut a disk with just one move is either on its initial peg
or already on its final peg. -/
private theorem single_at_cut (d : Fin n) (c : Board n p) (xs ys : List (Move n p))
    (one : movesOf [d] (xs++ys)=1) : run c xs d=c d ∨ run c xs d=run c (xs++ys) d := by
  by_cases zero : movesOf [d] xs=0
  · exact Or.inl (stationary_of_zero _ _ _ zero)
  · have split : movesOf [d] xs+movesOf [d] ys=1 := by simpa [movesOf] using one
    rw [run_append]
    exact Or.inr (stationary_of_zero _ _ _ (by omega)).symm

private theorem one_move (d : Fin n) (c : Board n p) (ms : List (Move n p))
    (vis : Visits ms d) (one : movesOf [d] ms=1) :
    ∃ xs dst ys, ms=xs++(d,dst)::ys ∧ run c xs d=c d ∧ run c ms d=dst := by
  obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move d ms vis
  have tail : movesOf [d] ys=0 := by
    have count : movesOf [d] xs+(movesOf [d] ys+1)=1 := by
      simpa [movesOf,List.countP_append,List.countP_cons] using one
    omega
  refine ⟨xs,dst,ys,rfl,run_stationary _ _ _ idle,?_⟩
  rw [run_append,run,stationary_of_zero _ _ _ tail]; simp [place]

private def edge (a b : Fin p) : Nat × Nat :=
  if a.val < b.val then (a.val,b.val) else (b.val,a.val)

private def pegPairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => pegPairs k ++ (List.range k).map (fun a => (a,k))

private theorem pairs_length (k : Nat) : (pegPairs (k+1)).length=tri k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pegPairs,List.length_append,List.length_map,List.length_range,ih,tri_succ]; omega

private theorem pair_mem {a b : Nat} (lt : a < b) (p : Nat) (room : b < p) : (a,b) ∈ pegPairs p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [pegPairs]
    by_cases last : b=p
    · subst b; exact List.mem_append_right _ (List.mem_map.mpr ⟨a,List.mem_range.mpr lt,rfl⟩)
    · exact List.mem_append_left _ (ih (by omega))

theorem single_changes (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (d : Fin n) (vis : Visits ms d) (one : movesOf [d] ms=1) : c d ≠ run c ms d := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move d c ms vis one
  have h := ((legalPath_append c xs ((d,dst)::ys)).mp (eq ▸ legal)).2.1.1
  simpa only [src,last] using h

private theorem singles_distinct (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (i j : Fin n) (vis : Visits ms j) (lt : i < j) (si : movesOf [i] ms=1) (sj : movesOf [j] ms=1) :
    edge (c i) (run c ms i) ≠ edge (c j) (run c ms j) := by
  obtain ⟨xs,dst,ys,eq,src,last⟩ := one_move j c ms vis sj
  have move := ((legalPath_append c xs ((j,dst)::ys)).mp (eq ▸ legal)).2.1
  have atCut := single_at_cut i c xs ((j,dst)::ys) (eq ▸ si)
  rw [←eq] at atCut
  have clear := move.2 i lt
  rw [src,←last] at clear
  have pairs (a b u v : Fin p) (eq : edge a b=edge u v) : (a=u ∨ a=v) ∧ (b=u ∨ b=v) := by
    by_cases h : a.val < b.val <;> by_cases t : u.val < v.val <;> simp_all [edge,Fin.ext_iff]
  intro same
  obtain ⟨start,finish⟩ := pairs _ _ _ _ same
  rcases atCut with h | h <;> rw [h] at clear
  · exact start.elim clear.1 clear.2
  · exact finish.elim clear.1 clear.2

theorem one_move_unique {c : Board n p} {ms : List (Move n p)} (legal : LegalPath c ms)
    {i j : Fin n} (src : c i=c j) (dst : run c ms i=run c ms j)
    (si : movesOf [i] ms=1) (sj : movesOf [j] ms=1) : i=j := by
  have visit (d : Fin n) (one : movesOf [d] ms=1) : Visits ms d := by
    obtain ⟨m,hm,h⟩ := List.countP_pos_iff.mp (show 0 < movesOf [d] ms by omega)
    exact ⟨m,hm,by simpa using h⟩
  by_cases ij : i < j
  · exact False.elim ((singles_distinct c ms legal i j (visit j sj) ij si sj) (by rw [src,dst]))
  by_cases ji : j < i
  · exact False.elim ((singles_distinct c ms legal j i (visit i si) ji sj si) (by rw [src,dst]))
  omega

/-- Every selected disk moves twice except for the explicitly counted
single-move disks. Other disks may remain stationary. -/
theorem twice_minus_singles (ms : List (Move n p)) (ds : List (Fin n)) (nd : ds.Nodup)
    (all : ∀ d ∈ ds, Visits ms d) :
    2*ds.length ≤ movesOf ds ms+(ds.filter (fun d => decide (movesOf [d] ms=1))).length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have tail := ih (List.nodup_cons.mp nd).2 (fun u hu => all u (List.mem_cons_of_mem _ hu))
    obtain ⟨m,hm,e⟩ := all d List.mem_cons_self
    have paid : 0 < movesOf [d] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [e]⟩
    rw [movesOf_cons ms d ds nd]
    by_cases h : movesOf [d] ms=1
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.length_cons]; omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.length_cons]; omega

/-- At most one singly moved disk uses each unordered peg pair. -/
theorem singles_count (n p : Nat) (c : Board n (p+1)) (ms : List (Move n (p+1)))
    (legal : LegalPath c ms) (all : ∀ i, Visits ms i) :
    ((List.finRange n).filter (fun d => decide (movesOf [d] ms=1))).length ≤ tri p := by
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  let label := fun d => edge (c d) (run c ms d)
  have unique : (singles.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ((ranks_sorted n).filter one)
    intro i j hi hj lt
    exact singles_distinct c ms legal i j (all j) lt (of_decide_eq_true (List.mem_filter.mp hi).2)
      (of_decide_eq_true (List.mem_filter.mp hj).2)
  have count := distinct_count (singles.map label) (pegPairs (p+1)) unique (by
    intro pair hp
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    have ne := single_changes c ms legal d (all d) (of_decide_eq_true (List.mem_filter.mp hd).2)
    unfold label edge
    split
    · rename_i lt; exact pair_mem lt _ (run c ms d).isLt
    · rename_i ge
      exact pair_mem (by simp [Fin.ext_iff] at ne; omega) _ (c d).isLt)
  simp only [List.length_map,pairs_length] at count
  exact count

/-- Subtract the available single-move discounts from two moves per disk. -/
theorem twice_minus_pairs (n p : Nat) : EssentialLowerBound n (p+1) (2*n-tri p) := by
  intro c ms legal all
  let allDisks := List.finRange n
  let one := fun d => decide (movesOf [d] ms=1)
  let singles := allDisks.filter one
  have count : singles.length ≤ tri p := singles_count n p c ms legal all
  have bound := twice_minus_singles ms allDisks ((ranks_sorted n).imp Fin.ne_of_lt) (fun d _ => all d)
  have steps : movesOf allDisks ms ≤ ms.length := List.countP_le_length
  change 2*(List.finRange n).length ≤ movesOf allDisks ms+singles.length at bound
  rw [List.length_finRange] at bound; omega

theorem four_twice_minus_six (n : Nat) : EssentialLowerBound n 4 (2*n-6) :=
  twice_minus_pairs n 3

theorem four_through_ten (y : Nat) (lo : 3 ≤ y) (hi : y ≤ 10) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  by_cases small : y ≤ 6
  · exact four_small y lo small
  let e := y-6
  have value := four_level 3 e (by dsimp [e]; omega)
  change frameFour (6+e)=17+8*e at value
  rw [show 6+e=y by dsimp [e]; omega] at value
  apply weaken (four_twice_minus_six y)
  dsimp [e] at value; omega


/-- Remaining part of Grosu's four-peg lower bound. With the tower
bound available, it suffices to treat 11 or more disks and paths where
the smaller disks occupy both free pegs at every largest-disk move. -/
theorem four_essential_of_two_stacks
    (four : ∀ y, TowerLowerBound y 4 (frameFour y))
    (twoStacks : ∀ k, 11 ≤ k+2 → ∀ (c : Board (k+2) 4) (ms : List (Move (k+2) 4)),
      LegalPath c ms → (∀ d, Visits ms d) →
      (∀ xs dst ys, ms=xs++(Fin.last (k+1),dst)::ys → ∀ R : Fin 4,
        belowBoard (Fin.last (k+1)) (run c xs) ≠ fun _ => R) →
      (frameFour (k+2)+7)/4 ≤ ms.length) :
    ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  intro y lo
  by_cases small : y ≤ 10
  · exact four_through_ten y lo small
  obtain ⟨k,rfl⟩ : ∃ k, y=k+2 := ⟨y-2,by omega⟩
  intro c ms legal all
  by_cases stack : ∃ xs dst ys R, ms=xs++(Fin.last (k+1),dst)::ys ∧
      belowBoard (Fin.last (k+1)) (run c xs)=fun _ => R
  · obtain ⟨xs,dst,ys,R,rfl,atCut⟩ := stack
    exact four_one_stack (by omega) (four _) c xs ys dst R legal atCut (all _)
  · exact twoStacks k (by omega) c ms legal all (fun xs dst ys eq R same => stack ⟨xs,dst,ys,R,eq,same⟩)

end Hanoi.Grosu
