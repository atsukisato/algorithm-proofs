module

public import HanoiReplayGeneral

@[expose] public section

/-! A tower and an essential path on the same number of disks.
Peel off the smallest of the maximum visitors to the occupied pegs.
The input path need not be shortest. -/
namespace Hanoi.Replay
open Essential GrosuCut Propagation

variable {n p r C : Nat} {g : Nat → Nat}

/-- Four times the savings on a tower word, plus a constant, pays
for g(n). The replay must still move all n disks. -/
def TowerClip (p : Nat) (g : Nat → Nat) (C : Nat) : Prop :=
  ∀ {n} {P : Fin p} {W : Word p}, Tower n P W →
    ∃ V, Plays n V ∧ V.Sublist W ∧ 4*V.length + g n ≤ 4*W.length + C

theorem avoid_high {c : Board n p} {xs : List (Move n p)} {L : Fin p}
    (off : ∀ j, r ≤ j.val → ¬AtPeg c xs j L) : Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have tail := ih (c := place c a.1 a.2) (fun j h t => off j h (atPeg_cons.mpr (.inr t)))
    simp only [high]
    split
    · exact tail
    next ge =>
      have no := off a.1 (by omega)
      have src : c a.1 ≠ L := fun h => no (atPeg_cons.mpr (.inl h))
      have dst : a.2 ≠ L := fun h =>
        no (atPeg_cons.mpr (.inr ⟨[],xs,rfl,by simp [run,place,h]⟩))
      exact (Avoids.single src dst).append tail

/-- Every occupied final peg has had a visitor at least as large as d,
and one of these pegs has never seen any larger visitor. -/
theorem visitor_cut (c : Board n p) (P X : Fin p) (m : Fin n) (xs : List (Move n p))
    (cm : c m = P) (last : m.val+1 = n) (pos : 0 < m.val)
    (idle : ¬Visits xs m)
    (clear : ∀ j, j < m → run c xs j ≠ P ∧ run c xs j ≠ X) :
    ∃ (d : Fin n) (L : Fin p), d < m ∧ L ≠ P ∧ L ≠ X ∧
      (∀ j, d < j → ¬AtPeg c xs j L) ∧
      ∀ j, j < m → ∃ k, d ≤ k ∧ k < m ∧
        AtPeg c xs k (run c xs j) := by
  let F (u : Nat) := ∃ j, j < m ∧ ∀ k, AtPeg c xs k (run c xs j) → k.val ≤ u
  have top (j) (lt : j < m) : ∃ k, k < m ∧ AtPeg c xs k (run c xs j) ∧
      ∀ i, AtPeg c xs i (run c xs j) → i ≤ k := by
    obtain ⟨r,_,above,h⟩ := topRank n (fun i => AtPeg c xs i (run c xs j))
    rcases h with rfl | ⟨k,rfl,v⟩
    · exact False.elim (above j (Nat.zero_le _) j.isLt (AtPeg.final ..))
    have ne : k ≠ m := by
      intro eq
      subst k
      exact (clear j lt).1 ((v.start_of_idle idle).symm.trans cm)
    exact ⟨k,by omega,v,fun i seen => Nat.le_of_not_gt (fun gt => above i gt i.isLt seen)⟩
  obtain ⟨u,⟨j,lt,up⟩,min⟩ := least_witness (A := F)
    ⟨n,⟨0,by omega⟩,pos,fun k _ => Nat.le_of_lt k.isLt⟩
  obtain ⟨d,small,seen,largest⟩ := top j lt
  have du := up d seen
  refine ⟨d,_,small,(clear _ lt).1,(clear _ lt).2,?_,?_⟩
  · intro k gt hit
    exact (Nat.not_le_of_gt gt) (largest k hit)
  intro i hi
  obtain ⟨v,vm,hit,bound⟩ := top i hi
  have uv := min v.val ⟨i,hi,bound⟩
  exact ⟨v,by omega,vm,hit⟩

theorem clip_upper {q : Nat} (prev : TowerClip (q+1) g C)
    (hr : r ≤ n) (P L : Fin (q+2)) (xs : List (Move n (q+2)))
    {c : Board n (q+2)} (base : ∀ j, r ≤ j.val → c j = P)
    (leg : LegalPath c xs) (live : ∀ i, r ≤ i.val → Visits xs i)
    (off : Avoids L (high r c xs)) :
    (q = 1 → n-r ≤ 1) ∧ ∃ V, Plays (n-r) V ∧ V.Sublist (high r c xs) ∧
      4*V.length + g (n-r) ≤ 4*(high r c xs).length + C := by
  obtain ⟨h,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left]
  obtain ⟨ys,ly,eq,hit⟩ := projectUpper r (m := h) _ _ leg
  have same : upper (r := r) c = fun _ => P := funext (fun j => base _ (by simp))
  rw [same] at ly eq
  have tower : Tower h P (high r c xs) :=
    ⟨ys,ly,fun i => hit i (live _ (by simp)),by rw [← eq]; exact .refl _⟩
  obtain ⟨V,tower',sub⟩ := tower.shrink off
  refine ⟨?_,?_⟩
  · intro hq
    subst q
    obtain ⟨as,la,all,sub⟩ := tower'
    exact two_size (W := word (fun _ => omitPeg L P) as) ⟨_,as,la,all,rfl⟩
  obtain ⟨Z,play,inc,gain⟩ := prev tower'
  have size := sub.length_le
  rw [List.length_map] at size
  exact ⟨_,play.map _ (fun _ _ => lift_inj L),(inc.map _).trans sub,by rw [List.length_map]; omega⟩

private theorem start_low {i : Nat} (P : Fin (i+3)) (d : Fin n)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) xs)
    (seen : Visits xs d) :
    ∃ as bs, xs = as ++ bs ∧ distance i (d.val+1) ≤ 2*as.length + 1 ∧
      high (d.val+1) (fun _ => P) as = [] ∧ ¬Visits as d ∧ Visits bs d := by
  obtain ⟨as,D,bs,rfl,idle⟩ := first_disk_move d xs seen
  have la := ((legalPath_append ..).mp leg).1
  have cut : LegalPath (fun _ => P) (as ++ [(d,D)]) :=
    ((legalPath_append _ (as ++ [(d,D)]) bs).mp (by simpa using leg)).1
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last d.val)) :=
    ⟨(d,D),by simp,rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (as ++ [(d,D)]) cut vis P
    (Reach.refl _) (tower_lower i _)
  simp only [List.length_nil,List.length_append,List.length_cons,Nat.mul_assoc 2] at cost
  have fix : ¬Visits as d := fun ⟨a,h,e⟩ => idle a h e
  refine ⟨as,(d,D)::bs,rfl,by omega,?_,fix,⟨_,List.mem_cons_self,rfl⟩⟩
  exact high_idle _ _ _ (fun i hi => (barrier d i hi _ _ la fix).1 rfl)

theorem clip_join {a b : Nat} (c : Board n p) (as bs : List (Move n p))
    (leg : LegalPath c (as++bs)) (hr : r ≤ n)
    (lo : Covers r bs) (saved : b ≤ 2*as.length+1)
    (empty : high r c as = [])
    {V : Word p} (play : Plays (n-r) V)
    (sub : V.Sublist (high r c (as++bs)))
    (cost : 4*V.length + g (n-r) ≤ 4*(high r c (as++bs)).length + C)
    (split : a ≤ 2*b + g (n-r)) :
    ∃ W, Plays n W ∧ W.Sublist (word c (as++bs)) ∧
      4*W.length + a ≤ 4*(word c (as++bs)).length + (C+2) := by
  rw [high_append,empty,List.nil_append] at sub cost
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [Nat.add_sub_cancel_left] at play cost split
  obtain ⟨W,h,inc,len⟩ := reinsert r _ _ ((legalPath_append ..).mp leg).2 lo sub play
  refine ⟨W,h,?_,?_⟩
  · rw [word_append]; exact inc.trans (List.sublist_append_right ..)
  rw [length_word,List.length_append]
  omega

private theorem clip_departure {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k)
    (P X : Fin (i+3)) (m : Fin n) (last : m.val+1=n) (pos : 0<m.val)
    (xs : List (Move n (i+3))) (leg : LegalPath (fun _ => P) (xs++[(m,X)]))
    (idle : ¬Visits xs m) :
    ∃ V, Plays n V ∧ V.Sublist (word (fun _ => P) (xs++[(m,X)])) ∧
      4*V.length + distance i n ≤ 4*(word (fun _ => P) (xs++[(m,X)])).length + (C+2) := by
  let c : Board n (i+3) := fun _ => P
  have ⟨lx,step⟩ := (legalPath_append c xs [(m,X)]).mp leg
  have old : run c xs m=P := run_stationary c m xs (fun a h e => idle ⟨a,h,e⟩)
  have clear (j) (lt : j < m) : run c xs j ≠ P ∧ run c xs j ≠ X := by
    rw [← old]; exact step.1.2 j lt
  have moved (j) (lt : j < m) : Visits xs j := by
    apply Classical.byContradiction
    intro no
    exact (clear j lt).1 (run_stationary _ j xs (fun a h e => no ⟨a,h,e⟩))
  have live (j) : Visits (xs++[(m,X)]) j := by
    rw [visits_append]
    by_cases eq : j = m
    · exact .inr ⟨_,List.mem_cons_self,eq.symm⟩
    exact .inl (moved j (by omega))
  obtain ⟨d,L,small,lp,ll,off,hit⟩ := visitor_cut c P X m xs rfl last pos idle clear
  have safe : Avoids L (high (d.val+1) c (xs++[(m,X)])) := by
    rw [high_append]
    apply Avoids.append (avoid_high off)
    simp only [high,old,if_neg (show ¬m.val < d.val+1 by omega)]
    exact Avoids.single lp.symm ll.symm
  obtain ⟨tiny,V,play,inc,cost⟩ := clip_upper (q := i+1) prev (show d.val+1 ≤ n from d.isLt) P L _ (c := c) (fun _ _ => rfl) leg (fun j _ => live j) safe
  obtain ⟨as,bs,rfl,saved,empty,fixed,active⟩ := start_low P d _ lx (moved d small)
  have hi (k) (ge : d ≤ k) : ¬Visits as k := by
    by_cases e : k=d
    · exact e.symm ▸ fixed
    exact (barrier d k (by omega) c as ((legalPath_append ..).mp lx).1 fixed).1 rfl
  have lo : Covers (d.val+1) (bs++[(m,X)]) := by
    intro i low
    rw [visits_append]
    left
    by_cases eq : i=d
    · exact eq.symm ▸ active
    obtain ⟨k,ge,km,on⟩ := hit i (by omega)
    have seen := on.split.resolve_left (fun early => (clear i (by omega)).1
      (early.start_of_idle (hi k ge)).symm)
    have v := ((visits_append ..).mp (moved k km)).resolve_left (hi k ge)
    apply seen.activation ((legalPath_append ..).mp lx).2 (show i < k by omega) v
    rw [run_append]
  rw [List.append_assoc] at leg inc cost ⊢
  exact clip_join c _ _ leg (show d.val+1 ≤ n from d.isLt) lo saved empty play inc cost (by
    have h := split (d.val+1) (n-(d.val+1)) (by omega) (fun e => tiny (by omega))
    rwa [Nat.add_sub_of_le (show d.val+1 ≤ n from d.isLt)] at h)

theorem TowerClip.step {i : Nat} (prev : TowerClip (i+2) g C)
    (split : ∀ r k, 0 < k → (i=0 → k≤1) →
      distance i (r+k) ≤ 2*distance i r + g k) :
    TowerClip (i+3) (distance i) (C+2) := by
  intro n P W tower
  obtain ⟨xs,lx,all,sub⟩ := tower
  by_cases small : n ≤ 1
  · have plan := (distance_spec i (start i 0+n)).2 _ (cell_plan i 0 n (by
      cases i <;> simpa [width] using small)).transfer
    have price : distance i n ≤ n := by cases i <;> simpa [start,cost,base] using plan
    exact ⟨_,⟨_,xs,lx,all,rfl⟩,sub,by have := sub.length_le; omega⟩
  let m : Fin n := ⟨n-1,by omega⟩
  obtain ⟨us,X,vs,rfl,idle⟩ := first_disk_move m xs (all m)
  rw [List.append_cons] at lx sub
  rw [word_append] at sub
  have front := (List.sublist_append_left ..).trans sub
  obtain ⟨V,h,i,len⟩ := clip_departure prev split P X m (by simp [m]; omega)
    (by simp [m]; omega) us ((legalPath_append ..).mp lx).1
    (fun ⟨a,mv,e⟩ => idle _ mv e)
  exact ⟨V,h,i.trans front,by have := front.length_le; omega⟩

/-- A half-transfer through the first departure of the bottom disk. -/
theorem tower_word_at_distance (i n : Nat) :
    ∃ (P : Fin (i+3)) (W : Word (i+3)), Tower n P W ∧ 2*W.length ≤ distance i n + 1 := by
  cases n with
  | zero =>
    let P : Fin (i+3) := ⟨0,by omega⟩
    exact ⟨P,[],⟨[],trivial,fun d => Fin.elim0 d,.refl _⟩,Nat.zero_le _⟩
  | succ n =>
    obtain ⟨P,Q,xs,ne,ev,len⟩ := evacuation_at_distance i n
    obtain ⟨l,w,_⟩ := appendBase ev.legal ne ev.evacuated
    have eq : withBase (n := n) (fun _ => P) P = fun _ => P := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [withBase]
      | cast j => simp [withBase]
    rw [eq] at l w
    refine ⟨P,_,⟨_,l,?_,.refl _⟩,by rw [w,List.length_append,length_word]; simp; omega⟩
    intro j
    rw [visits_append]
    induction j using Fin.lastCases with
    | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
    | cast j =>
      left
      apply (liftPath P ev.legal).2.2.2.2 j
      apply Classical.byContradiction
      intro fixed
      exact (ev.evacuated j).1 (run_stationary _ _ xs (fun a ha e => fixed ⟨a,ha,e⟩))

/-- The full price in terms of the true distance. There is no
Frame–Stewart or Grosu assumption at any smaller size or peg count. -/
theorem tower_clip (i : Nat) : TowerClip (i+3) (distance i) (2*i+3) := by
  induction i with
  | zero =>
    have base : TowerClip 2 (fun _ => 1) 1 := by
      intro n P W t
      obtain ⟨xs,h,v,sub⟩ := t
      exact ⟨_,⟨_,xs,h,v,rfl⟩,sub,by dsimp; have := sub.length_le; omega⟩
    intro n P W t
    refine TowerClip.step (i := 0) base ?_ t
    intro r k pos one
    have eq : k=1 := by have := one rfl; omega
    subst k
    have up := (distance_spec 0 (r+1)).2 _ (three_transfer _)
    obtain ⟨xs,legal,last,cost⟩ := (distance_spec 0 r).1 0 1
    have lo := three_tower r 0 1 (by decide) xs legal last
    rw [Nat.pow_succ] at up
    have := Nat.two_pow_pos r
    omega
  | succ i ih =>
    rw [show 2*(i+1)+3=2*i+3+2 by omega]
    intro n P W t
    refine TowerClip.step (i := i+1) (g := distance i) ih ?_ t
    intro r k _ _
    exact (distance_spec (i+1) (r+k)).2 _
      (split_transfer (p := i+3) (by omega) (distance_spec (i+1) r).1 (distance_spec i k).1)

/-- Four times the essential distance is at most H_p(n)+2p-1. -/
theorem same_size (i : Nat) {G : Nat} (g : EssentialLowerBound n (i+3) G) :
    4*G+1 ≤ distance i n + 2*(i+3) := by
  obtain ⟨P,W,tower,half⟩ := tower_word_at_distance i n
  obtain ⟨V,⟨c,xs,leg,all,rfl⟩,_,pay⟩ := tower_clip i tower
  have lower := g c xs leg all
  rw [length_word] at pay
  omega

theorem same_cell (i l e G : Nat) (room : e ≤ width i l)
    (low : EssentialLowerBound (start i l+e) (i+3) G)
    (sharp : cost i l e+2*(i+3) ≤ 4*G+1) :
    distance i (start i l+e) = cost i l e := by
  have upper := (distance_spec _ _).2 _ (cell_plan i l e room).transfer
  have lower := same_size i low
  omega

end Hanoi.Replay
