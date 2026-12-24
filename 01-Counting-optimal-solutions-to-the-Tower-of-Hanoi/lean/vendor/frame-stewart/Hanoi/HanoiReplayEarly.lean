module

public import HanoiReplayObservation

@[expose] public section

/-! An ordinary tower whose bottom has moved before the first high letter. -/
namespace Hanoi.Replay
open Essential GrosuCut IntervalBound
variable {n p r : Nat}

theorem liftMoves_append (xs ys : List (Move n p)) :
    liftMoves (xs++ys) = liftMoves xs ++ liftMoves ys := List.map_append

theorem clipBase {c : Board n p} {J T : Fin p} (hr : r ≤ n)
    (xs ys zs : List (Move n p)) (leg : LegalPath c (xs++ys++zs)) (jt : J ≠ T)
    (clear : ∀ i, run c (xs++ys++zs) i ≠ J ∧ run c (xs++ys++zs) i ≠ T)
    (lo : Covers r (ys++zs)) (hi : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Saves (n+1) (word c (xs++ys++zs) ++ [edge J T])
      (xs.length + (high r (run c xs) ys).length) := by
  obtain ⟨l,w,_⟩ := appendBase leg jt clear
  rw [← w]
  rw [liftMoves_append,liftMoves_append,List.append_assoc (liftMoves xs ++ _)] at l ⊢
  have ⟨la,lz⟩ := (legalPath_append ..).mp leg
  have ⟨lx,ly⟩ := (legalPath_append ..).mp la
  have ⟨_,ex,_,_,_⟩ := liftPath J lx
  have ey := (liftPath J ly).2.2.2.1 r
  rw [← ey,← ex,show xs.length = (liftMoves xs).length by simp [liftMoves]]
  apply clip (by omega)
  · exact l
  · intro i lt
    induction i using Fin.lastCases with
    | last => simp at lt; omega
    | cast i =>
      rw [← List.append_assoc,← liftMoves_append,visits_append]
      apply Or.inl
      rw [List.append_assoc] at leg
      exact (liftPath J ((legalPath_append ..).mp leg).2).2.2.2.2 i (lo i lt)
  · intro i ge
    rw [visits_append]
    induction i using Fin.lastCases with
    | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
    | cast i => exact .inl ((liftPath J lz).2.2.2.2 i (hi i ge))

theorem simple_price (t r a : Nat)
    (lo : 2^(t+1)*r ≤ a + 2^(t+1)*(tri (t+1)+1)) :
    2^(t+1)*(r+1) ≤ a + towerCharge t := by
  have h := clip_price t 0 r a 0 lo (by decide)
  simp only [Nat.add_zero,Nat.mul_add,Nat.mul_one] at h ⊢
  omega

theorem early_save (t : Nat) (P I J T : Fin 4) (pi : P ≠ I) (jt : J ≠ T)
    (m : Fin n) (hm : m.val+1=n) (xs : List (Move n 4))
    (leg : LegalPath (fun _ => P) xs) (vm : Visits xs m)
    (park : ∀ i, run (fun _ => P) xs i = I ∨ run (fun _ => P) xs i = P)
    (clear : ∀ i, run (fun _ => P) xs i ≠ J ∧ run (fun _ => P) xs i ≠ T) :
    ∃ d, Saves (n+1) (word (fun _ => P) xs ++ [edge J T]) d ∧
      2^(t+1)*(n+1) ≤ d + towerCharge t := by
  let c : Board n 4 := fun _ => P
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move m xs vm
  let ys := (m,D)::vs
  obtain ⟨lu,ly⟩ := (legalPath_append c us ys).mp leg
  have stay : run c us m = P := run_stationary c m us fix
  have pd : P ≠ D := stay ▸ ly.1.1
  have cm (i) (lt : i < m) : run c us i ≠ P ∧ run c us i ≠ D := by
    rw [← stay]; exact ly.1.2 i lt
  have ends (i) : run c (us++ys) i = I ∨ run c (us++ys) i = P := park i
  have moved : Visits ys m := ⟨_,List.mem_cons_self,rfl⟩
  have act (i) (endP : run c (us++ys) i = P ∨ run c (us++ys) i = D) : Visits ys i := by
    by_cases e : i = m
    · exact e.symm ▸ moved
    apply Classical.byContradiction
    intro fixed
    rw [run_append,run_stationary _ i ys (fun a ha eq => fixed ⟨a,ha,eq⟩)] at endP
    exact (endP.elim (cm i (by omega)).1 (cm i (by omega)).2)
  by_cases di : D = I
  · have pay := lowClear t P m us D (by
      rw [List.append_cons] at leg
      exact ((legalPath_append ..).mp leg).1)
    rw [hm] at pay
    have all (i) : Visits ys i := act i (by rw [di]; exact (ends i).symm)
    have save := clipBase (Nat.le_refl n) us [] ys (c := c)
      (by simpa using leg) jt (by simpa using clear)
      (by intro i _; exact all i) (fun i _ => all i)
    rw [List.append_nil] at save
    exact ⟨_,save,by have := simple_price t n _ pay; omega⟩
  obtain ⟨r,hr,off,hit⟩ := topRank m.val (fun i => AtPeg c (us++ys) i I)
  obtain ⟨as,bs,eq,start,empty,covered⟩ := lowStart t P I pi m us ys r hr leg
    (fun i lt => (cm i lt).1) hit
  have highPay := highClear m r hr P I D pi pd di us lu cm
    (fun i ge lt v => off i ge lt (v.front ys))
  change 2^(m.val-r)-1 ≤ (high r c us).length at highPay
  rw [eq,high_append,show high r c as = [] from empty,List.nil_append] at highPay
  have pay := clip_price t _ _ _ _ start highPay
  rw [show r+(m.val-r)+2 = n+1 by omega] at pay
  have activeHi (i : Fin n) (ge : r ≤ i.val) : Visits ys i := by
    by_cases e : i = m
    · exact e.symm ▸ moved
    exact act i (.inl ((ends i).resolve_left (fun atI => off i ge (by omega) ⟨_,[],by simp,atI⟩)))
  have actLo : Covers r (bs ++ ys) := by
    intro i hi
    rcases covered i hi with vi | ⟨d,lt,vd,seen⟩
    · exact vi
    rcases ends i with atI | atP
    · have l : LegalPath c (us++ys) := leg
      rw [eq,List.append_assoc] at l atI
      rw [run_append] at atI
      exact seen.activation ((legalPath_append ..).mp l).2 lt vd atI
    · exact (visits_append ..).mpr (.inr (act _ (.inl atP)))
  change LegalPath c (us++ys) at leg
  change ∀ i, run c (us++ys) i ≠ J ∧ run c (us++ys) i ≠ T at clear
  change ∃ d, Saves _ (word c (us++ys) ++ _) d ∧ _
  rw [eq] at leg clear ⊢
  exact ⟨_,clipBase (by omega) as bs ys leg jt clear actLo activeHi,pay⟩

variable {c : Board n 5} {P Q I J T : Fin 5} {B : Fin n → Prop}
  {xs us vs : List (Move n 5)} {a : Move n 5}

theorem early_strong (t : Nat) (m : Fin n) (hm : m.val+1=n) (leg : LegalPath c xs)
    (vm : Visits xs m) (off : Avoids Q (word c xs)) (pq : P ≠ Q) (out : Outside P Q I)
    (init : ∀ i, c i = P) (park : ∀ i, run c xs i = I ∨ run c xs i = P)
    (jt : J ≠ T) (jq : J ≠ Q) (tq : T ≠ Q)
    (clear : ∀ i, run c xs i ≠ J ∧ run c xs i ≠ T) :
    Strong t (n+1) (word c xs ++ [edge J T]) := by
  obtain ⟨ys,ly,last,w,mov⟩ := shrink c xs leg off (fun i => by rw [init]; exact pq)
  have start : omitPeg Q ∘ c = fun _ => omitPeg Q P := by funext i; simp [init]
  have avoid (i) : run c xs i ≠ Q := (park i).elim
    (fun e => e.symm ▸ out.2) (fun e => e.symm ▸ pq)
  rw [start] at ly last w
  obtain ⟨d,⟨V,play,sub,len⟩,pay⟩ :=
    early_save t (omitPeg Q P) (omitPeg Q I) (omitPeg Q J) (omitPeg Q T)
      (fun eq => out.1.symm (omit_inj pq out.2 eq)) (fun eq => jt (omit_inj jq tq eq))
      m hm ys ly (mov _ vm)
      (by rw [last]; intro i; exact (park i).imp (congrArg _) (congrArg _))
      (by rw [last]; intro i; exact ⟨fun eq => (clear i).1 (omit_inj (avoid i) jq eq),
        fun eq => (clear i).2 (omit_inj (avoid i) tq eq)⟩)
  have sc : Score (2^(t+1)) (word (fun _ => omitPeg Q P) ys ++ [edge (omitPeg Q J) (omitPeg Q T)])
      (2*2^(t+1)*(n+1)) (towerCharge t) :=
    ⟨_,V,play,sub,by rw [Nat.mul_assoc]; omega⟩
  have h := sc.map (liftPeg Q) (fun _ _ => lift_inj Q)
  rw [List.map_append,w,List.map_cons,List.map_nil,rename_edge,lift_omit _ _ jq,lift_omit _ _ tq] at h
  exact h

theorem Stage.earlyBottom (h : Stage c us a vs r B P Q I)
    (t : Nat) (size : n = r+1) (nt : ¬Touch (run c us) a P)
    (d : Fin n) (ord : Ordinary B r d)
    (last : ∀ i, Ordinary B r i → i ≤ d) (mv : Visits us d) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have parts := (legalPath_append ..).mp h.legal
  have off := h.off
  rw [word_append,word] at off
  obtain ⟨zs,u⟩ := focusRanks (Ordinary B r) parts.1
  have ordinary (i) : Ordinary B r ((ranks (Ordinary B r)).get i) :=
    (members _ _).mpr ⟨i,rfl⟩
  obtain ⟨j,ej⟩ := (members _ _).mp ord
  have top : j.val+1 = (ranks (Ordinary B r)).length := by
    by_cases e : j.val+1 < (ranks (Ordinary B r)).length
    · let k : Fin (ranks (Ordinary B r)).length := ⟨j.val+1,e⟩
      have gt := order_get _ (ranks_sorted _) j k (Nat.lt_succ_self _)
      rw [ej] at gt
      have := last _ (ordinary k); omega
    · omega
  have eq := count_ordinary h.low (show r ≤ n by omega)
  have sz : n-count B = (ranks (Ordinary B r)).length + 1 := by unfold count at *; omega
  have full := early_strong t j top u.legal (u.hit _ (by rwa [ej])) (off.parts.1.sub u.letters)
    h.ne h.out (fun i => h.tower _ (ordinary i).1 (ordinary i).2)
    (by rw [u.last]; exact fun i => h.parked nt _ (ordinary i).1)
    parts.2.1.1 off.parts.2.step.1.1 off.parts.2.step.1.2
    (by rw [u.last]; exact fun i => parts.2.1.2 _ (Nat.lt_of_lt_of_le (ordinary i).1 h.highA))
  rw [sz,word_append,word]
  exact (full.repay (credit_cap ..)).mono (u.letters.append (.cons₂ _ (List.nil_sublist _)))


theorem ObservationPrice.mixed (proof : ObservationPrice) : MixedPrice := by
  intro n r c ys B P Q I h t
  obtain ⟨us,a,vs,eq,ge,prior,elig⟩ := h.event
  subst ys
  have s : Stage c us a vs r B P Q I := ⟨h,ge,prior,elig⟩
  by_cases big : r+3 ≤ n
  · exact s.regular t (by omega) (.inl big)
  by_cases touch : Touch (run c us) a P
  · by_cases two : r+2 ≤ n
    · exact s.regular t two (.inr touch)
    · exact startHigh s (by omega) touch t
  by_cases two : n = r+2
  · exact s.two proof t two touch
  have size : n = r+1 := by omega
  obtain ⟨k,_,none,hit⟩ := topRank r (Ordinary B r)
  rcases hit with rfl | ⟨d,rfl,ord⟩
  · have e : count (Ordinary B r) = 0 := by
      rw [← count_none n]
      exact count_congr (fun i => iff_false_intro (fun hi => none i (Nat.zero_le _) hi.1 hi))
    have eq := count_ordinary h.low (show r ≤ n by omega)
    rw [show n-count B = 1 by omega]
    apply Strong.repay _ (credit_cap ..)
    apply Score.empty
    have tr : 1 ≤ tri (t+2) := by
      exact Nat.le_trans (show 1 ≤ tri 2 by decide) (FrameLevels.tri_mono (by omega))
    have pay := Nat.mul_le_mul_left (2^(t+1)) tr
    rw [towerCharge,Nat.mul_add,Nat.mul_one,Nat.mul_one]
    omega
  · have last : ∀ i, Ordinary B r i → i ≤ d := by
      intro i hi
      exact Nat.le_of_not_gt (fun gt => none i gt hi.1 hi)
    by_cases mv : Visits us d
    · exact s.earlyBottom t size touch d ord last mv
    · exact s.one_idle proof t size touch d ord last mv

end Hanoi.Replay
