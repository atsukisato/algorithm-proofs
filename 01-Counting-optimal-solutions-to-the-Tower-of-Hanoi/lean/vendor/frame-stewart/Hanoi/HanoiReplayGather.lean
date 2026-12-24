module

public import HanoiReplayGeometry

@[expose] public section

/-! Gathering selected disks on the three exterior pegs. -/
namespace Hanoi.Replay
open Essential

variable {n p : Nat}

theorem count_congr {A B : Fin n → Prop} (eq : ∀ i, A i ↔ B i) : count A = count B :=
  congrArg count (funext (fun i => propext (eq i)))

theorem count_add {A B : Fin n → Prop} (apart : ∀ i, A i → B i → False) :
    count (fun i => A i ∨ B i) = count A + count B := by
  classical
  have split (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i ∨ B i))).length =
        (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := apart i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at this ih ⊢ <;> omega
  simpa [count,ranks] using split (List.finRange n)

theorem count_one (i : Fin n) : count (fun j => j = i) = 1 := by
  let A := fun j => j = i
  have pos : 0 < (ranks A).length := List.length_pos_of_mem
    ((mem_ranks (A := A) (i := i)).mpr rfl)
  have hi : (ranks A).length ≤ 1 := by
    apply Nat.le_of_not_gt
    intro large
    have eq (j : Fin (ranks A).length) : (ranks A).get j = i :=
      (mem_ranks (A := A)).mp (List.get_mem _ j)
    have lt := order_get _ (ranks_sorted A) ⟨0,pos⟩ ⟨1,large⟩ (by simp [Fin.lt_def])
    rw [eq,eq] at lt
    omega
  exact Nat.le_antisymm hi pos

theorem count_remove {A : Fin n → Prop} {i : Fin n} (a : A i) :
    count (fun j => A j ∧ j ≠ i) + 1 = count A := by
  rw [← count_one i,← count_add (fun _ h e => h.2 e)]
  apply count_congr
  intro j; by_cases eq : j = i <;> simp [eq,a]

theorem lift_off {k : Nat} (P : Fin (k+2)) (i : Fin (k+1)) : liftPeg P i ≠ P := by
  unfold liftPeg
  split <;> simp [Fin.ext_iff] <;> omega

def Outside (P Q A : Fin 5) := A ≠ P ∧ A ≠ Q

theorem thirdOutside (P Q A B : Fin 5) :
    ∃ T, Outside P Q T ∧ T ≠ A ∧ T ≠ B := by
  let R := omitPeg P Q
  let f := fun x => omitPeg R (omitPeg P x)
  obtain ⟨s,sa,sb⟩ := spare_peg (by decide) (f A) (f B)
  let T := liftPeg P (liftPeg R s)
  have unlift {k : Nat} (p : Fin (k+2)) (j : Fin (k+1)) : omitPeg p (liftPeg p j) = j :=
    lift_inj p (lift_omit p _ (lift_off p j))
  have tq : T ≠ Q := by
    intro eq
    have e := congrArg (omitPeg P) eq
    exact lift_off R s ((unlift P _).symm.trans e)
  have back : f T = s := by simp [T,f,unlift]
  exact ⟨T,⟨lift_off _ _,tq⟩,fun e => sa (back.symm.trans (congrArg f e)),
    fun e => sb (back.symm.trans (congrArg f e))⟩

variable {S : Fin n → Prop} {P Q I : Fin 5} {c : Board n 5} {xs : List (Move n 5)}

structure FreeGroup (S : Fin n → Prop) (c : Board n 5) (P Q : Fin 5) : Prop where
  out : ∀ i, S i → Outside P Q (c i)
  smaller : ∀ i, S i → ∀ j, j < i → ¬S j → c j = P ∨ c j = Q

structure Gather (S : Fin n → Prop) (c : Board n 5) (P Q I : Fin 5)
    (xs : List (Move n 5)) : Prop where
  legal : LegalPath c xs
  moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2
  finish : ∀ i, S i → run c xs i = I

theorem Gather.fixed (h : Gather S c P Q I xs) {i : Fin n} (no : ¬S i) :
    run c xs i = c i :=
  run_stationary _ _ _ (fun a ha e => no (e ▸ (h.moves a ha).1))

theorem Gather.clean (h : Gather S c P Q I xs) (init : ∀ i, S i → Outside P Q (c i)) :
    Avoids P (word c xs) ∧ Avoids Q (word c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,word]
  | cons a xs ih =>
    have tail : Gather S (place c a.1 a.2) P Q I xs :=
      ⟨h.legal.2,fun b hb => h.moves b (List.mem_cons_of_mem _ hb),h.finish⟩
    obtain ⟨s,b⟩ := h.moves a List.mem_cons_self
    have u := init _ s
    obtain ⟨p,q⟩ := ih tail (fun i hi => by
      by_cases e : i = a.1
      · simpa [place,e] using b
      · simpa [place,e] using init i hi)
    rw [word]
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | m
      · unfold edge; split <;> exact (by first | exact ⟨u.1,b.1⟩ | exact ⟨b.1,u.1⟩)
      · exact p _ m
    · intro e he
      rcases List.mem_cons.mp he with rfl | m
      · unfold edge; split <;> exact (by first | exact ⟨u.2,b.2⟩ | exact ⟨b.2,u.2⟩)
      · exact q _ m

theorem FreeGroup.removeTop (h : FreeGroup S c P Q) (d : Fin n) (top : ∀ i, S i → i ≤ d) :
    FreeGroup (fun i => S i ∧ i ≠ d) c P Q := by
  refine ⟨fun i hi => h.out i hi.1,?_⟩
  intro i hi j lt no
  have := top i hi.1
  exact h.smaller i hi.1 j lt (fun sj => no ⟨sj,by omega⟩)

theorem FreeGroup.after (h : FreeGroup S c P Q)
    (moves : ∀ a ∈ xs, S a.1 ∧ Outside P Q a.2) :
    FreeGroup S (run c xs) P Q := by
  induction xs generalizing c with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨sa,ha⟩ := moves a List.mem_cons_self
    apply ih _ (fun b hb => moves b (List.mem_cons_of_mem _ hb))
    refine ⟨?_,?_⟩
    · intro i hi
      by_cases e : i = a.1
      · simpa [place,e] using ha
      · simpa [place,e] using h.out i hi
    · intro i hi j lt no
      have ne : j ≠ a.1 := fun e => no (e.symm ▸ sa)
      simpa [place,ne] using h.smaller i hi j lt no

theorem gather_bound (h : FreeGroup S c P Q) (out : Outside P Q I) :
    ∃ xs, Gather S c P Q I xs ∧ xs.length < 2^(count S) := by
  suffices main : ∀ z, ∀ (A : Fin n → Prop) (b : Board n 5) (T : Fin 5),
      count A = z → FreeGroup A b P Q → Outside P Q T →
      ∃ xs, Gather A b P Q T xs ∧ xs.length < 2^z from main _ _ _ _ rfl h out
  intro z
  induction z with
  | zero =>
    intro A b T sz _ _
    have no (i) : ¬A i := by
      intro hi
      have lt : 0 < count A := List.length_pos_of_mem (mem_ranks.mpr hi)
      omega
    exact ⟨[],⟨trivial,by simp,fun i hi => False.elim (no i hi)⟩,by simp⟩
  | succ z ih =>
    intro A b T sz free ot
    obtain ⟨r,_,off,hit⟩ := topRank n A
    rcases hit with rfl | ⟨d,rfl,hd⟩
    · have nil : ranks A = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        exact fun i hi => off i (Nat.zero_le _) i.isLt (mem_ranks.mp hi)
      simp [count,nil] at sz
    have top (i) (hi : A i) : i ≤ d :=
      Nat.le_of_not_gt (fun lt => off i lt i.isLt hi)
    let B := fun i => A i ∧ i ≠ d
    have size : count B = z := Nat.add_right_cancel ((count_remove hd).trans sz)
    have sub := free.removeTop d top
    by_cases here : b d = T
    · obtain ⟨ys,hy,len⟩ := ih B b T size sub ot
      refine ⟨ys,⟨hy.legal,fun a ha => ⟨(hy.moves _ ha).1.1,(hy.moves _ ha).2⟩,?_⟩,?_⟩
      · intro i hi
        by_cases e : i = d
        · subst i; exact (hy.fixed (i := d) (fun h => h.2 rfl)).trans here
        · exact hy.finish _ ⟨hi,e⟩
      · rw [Nat.pow_succ]; omega
    obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (b d) T
    obtain ⟨us,hu,lenU⟩ := ih B b R size sub orr
    have hold : run b us d = b d := hu.fixed (fun h => h.2 rfl)
    have step : Legal (run b us) (d,T) := by
      simp only [Legal,hold]
      refine ⟨here,?_⟩
      intro i lt
      by_cases hi : A i
      · rw [hu.finish i ⟨hi,by omega⟩]; exact ⟨rs,rt⟩
      · rw [hu.fixed (fun hit => hi hit.1)]
        have := free.smaller d hd i lt hi
        have ho := free.out d hd
        unfold Outside at ho ot
        omega
    let pre := us ++ [(d,T)]
    have inc : ∀ a ∈ pre, A a.1 ∧ Outside P Q a.2 := by
      intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact ⟨(hu.moves a m).1.1,(hu.moves a m).2⟩
      · rw [List.mem_singleton.mp m]; exact ⟨hd,ot⟩
    have ok : LegalPath b pre := (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
    obtain ⟨vs,hv,lenV⟩ := ih B (run b pre) T size ((free.after inc).removeTop d top) ot
    refine ⟨pre ++ vs,⟨(legalPath_append ..).mpr ⟨ok,hv.legal⟩,?_,?_⟩,?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with m | m
      · exact inc a m
      · exact ⟨(hv.moves a m).1.1,(hv.moves a m).2⟩
    · intro i hi
      rw [run_append]
      by_cases e : i = d
      · subst i
        rw [hv.fixed (fun h => h.2 rfl)]
        simp [pre,run_append,run,place]
      · exact hv.finish _ ⟨hi,e⟩
    · simp only [List.length_append,pre,List.length_cons,List.length_nil,Nat.pow_succ]
      omega

def Shared (xs ys : List (Move n 5)) (i : Fin n) := Visits xs i ∧ Visits ys i

variable {ys : List (Move n 5)} {t : Nat} {f g : Fin n}

theorem RightData.leftOut (h : RightData t c xs ys P Q f g) : Outside P Q (c f) :=
  ⟨h.startL ((h.cover _).resolve_right h.outerL.1),h.outerL.2⟩

theorem OrderedArms.leftOut (h : OrderedArms t c xs ys P Q f g) : Outside P Q (c f) :=
  h.data.leftOut

theorem RightData.rightOut (h : RightData t c xs ys P Q f g) : Outside P Q (c g) :=
  ⟨h.outerR.2,h.offR.start ((h.cover _).resolve_left h.outerR.1)⟩

theorem OrderedArms.rightOut (h : OrderedArms t c xs ys P Q f g) : Outside P Q (c g) :=
  h.data.rightOut

theorem RightData.sharedFree (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q := by
  refine ⟨fun i s => ⟨h.startL s.1,h.offR.start s.2⟩,?_⟩
  intro i si j lt no
  have top := small i si
  have fg := h.order
  by_cases vx : Visits xs j
  · exact .inr (Classical.byContradiction (fun ne => by
      have := h.firstL j ⟨fun vy => no ⟨vx,vy⟩,ne⟩
      omega))
  · exact .inl (Classical.byContradiction (fun ne => by
      have := h.firstR j ⟨vx,ne⟩
      omega))

theorem OrderedArms.sharedFree (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) : FreeGroup (Shared xs ys) c P Q :=
  h.data.sharedFree small

theorem RightData.prepare (h : RightData t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    {J : Fin 5} (out : Outside P Q J) (ji : J ≠ c f) (jt : J ≠ c g) :
    Legal (run c us) (g,J) := by
  have held := gath.fixed (i := g) (fun s => h.outerR.1 s.1)
  simp only [Legal,held]
  refine ⟨jt.symm,?_⟩
  intro i lt
  have dis := h.separate
  by_cases si : Shared xs ys i
  · rw [gath.finish _ si]; exact ⟨dis,ji.symm⟩
  rw [gath.fixed si]
  by_cases vx : Visits xs i
  · have ny : ¬Visits ys i := fun vy => si ⟨vx,vy⟩
    by_cases eq : c i = Q
    · rw [eq]; exact ⟨h.rightOut.2.symm,out.2.symm⟩
    · rw [h.early i lt ⟨ny,eq⟩]; exact ⟨dis,ji.symm⟩
  · have eq : c i = P := Classical.byContradiction (fun ne => by
      have := h.firstR i ⟨vx,ne⟩
      omega)
    rw [eq]; exact ⟨h.rightOut.1.symm,out.1.symm⟩

theorem OrderedArms.prepare (h : OrderedArms t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    {J : Fin 5} (out : Outside P Q J) (ji : J ≠ c f) (jt : J ≠ c g) :
    Legal (run c us) (g,J) :=
  h.data.prepare us gath out ji jt

theorem Avoids.reverse {w : Word p} {A : Fin p} (off : Avoids A w) : Avoids A w.reverse :=
  fun e he => off e (List.mem_reverse.mp he)

theorem Avoids.append {u v : Word p} {A : Fin p} (x : Avoids A u) (y : Avoids A v) :
    Avoids A (u++v) := fun e he => (List.mem_append.mp he).elim (x e) (y e)

theorem Avoids.single {A B C : Fin p} (x : A ≠ C) (y : B ≠ C) :
    Avoids C [edge A B] := by
  intro e he
  rw [List.mem_singleton.mp he]
  unfold edge; split
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

/-- Play the extra bottom edge, undo the gathering, then play the real
left path. Only this last part contributes letters to the replay. -/
theorem OrderedArms.bonus (h : OrderedArms t c xs ys P Q f g)
    (us : List (Move n 5)) (gath : Gather (Shared xs ys) c P Q (c f) us)
    (short : us.length < 2^(t+2)) :
    Score (2^(t+1)) (word c xs) (2*2^(t+1)*(count (Visits xs)+1))
      (freeCharge t + (us.length+1)) := by
  obtain ⟨J,out,ji,jt⟩ := thirdOutside P Q (c f) (c g)
  have step := h.prepare us gath out ji jt
  obtain ⟨back,restore⟩ := undo _ _ step
  obtain ⟨vs,lv,endV,letters,seen⟩ := backwards _ _ gath.legal
  let a : Move n 5 := (g,run c us g)
  let b := place (run c us) g J
  have restore' : place b a.1 a.2 = run c us := restore
  have leg : LegalPath b (a :: (vs++xs)) :=
    ⟨back,by rw [restore']; exact (legalPath_append ..).mpr ⟨lv,by rw [endV]; exact h.left⟩⟩
  have countAll : count (Visits (a::(vs++xs))) = count (Visits xs)+1 := by
    rw [← count_one g,← count_add (fun i (vi : Visits xs i) (eq : i = g) => h.outerR.1 (eq ▸ vi))]
    apply count_congr
    intro i
    rw [visits_cons,visits_append,seen]
    change g = i ∨ Visits us i ∨ Visits xs i ↔ Visits xs i ∨ i = g
    have subset : Visits us i → Visits xs i := by
      rintro ⟨d,hd,rfl⟩
      exact (gath.moves d hd).1.1
    exact ⟨fun v => v.elim (fun e => .inr e.symm) (fun w => .inl (w.elim subset id)),
      fun v => v.elim (fun u => .inr (.inr u)) (fun e => .inl e.symm)⟩
  have aug := active _ _ leg
  rw [countAll,word,restore',word_append,endV,letters] at aug
  have held : run c us g = c g := gath.fixed (fun s => h.outerR.1 s.1)
  have e : edge (b a.1) a.2 = edge J (c g) := by simp [a,b,place,held]
  rw [e] at aug
  obtain ⟨x,y⟩ := gath.clean (fun i s => ⟨h.offL.start s.1,h.offR.start s.2⟩)
  have off := ((Avoids.single out.1 h.rightOut.1).append x.reverse).append h.offL
  have price := prefixedFive t (a := edge J (c g)) (U := (word c us).reverse)
    aug (active c xs h.left) h.ne off y.reverse (by simpa)
  simpa only [List.length_cons,List.length_reverse,length_word] using price

end Hanoi.Replay
