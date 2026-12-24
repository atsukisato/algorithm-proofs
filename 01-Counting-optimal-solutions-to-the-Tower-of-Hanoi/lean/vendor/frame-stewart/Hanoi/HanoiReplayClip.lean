module

public import HanoiReplayFiveCases

@[expose] public section

/-! Replaying groups with different starting times. -/
namespace Hanoi.Replay
open Essential GrosuCut FrameLevels IntervalBound

variable {p n r : Nat}

theorem high_append (r : Nat) (c : Board n p) (xs ys : List (Move n p)) :
    high r c (xs ++ ys) = high r c xs ++ high r (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,run,ih]; split <;> rfl

theorem high_idle (r : Nat) (c : Board n p) (xs : List (Move n p))
    (idle : ∀ i : Fin n, r ≤ i.val → ¬Visits xs i) : high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    have lo : a.1.val < r :=
      Nat.lt_of_not_le (fun ge => idle _ ge ⟨_,List.mem_cons_self,rfl⟩)
    rw [high,if_pos lo]
    exact ih _ (fun i ge v => idle i ge ((visits_cons ..).mpr (.inr v)))

def Saves (n : Nat) (w : Word p) (d : Nat) : Prop :=
  ∃ V, Plays n V ∧ V.Sublist w ∧ V.length + d ≤ w.length

theorem Saves.mono {w v : Word p} {d : Nat} (s : Saves n w d) (inc : w.Sublist v) :
    Saves n v d := by
  obtain ⟨U,pU,sub,h⟩ := s
  exact ⟨U,pU,sub.trans inc,Nat.le_trans h inc.length_le⟩

/-- The low group starts after xs. The upper group starts after xs++ys.
The saved moves are all of xs and just the upper moves in ys. -/
theorem clip (hr : r ≤ n) (c : Board n p) (xs ys zs : List (Move n p))
    (leg : LegalPath c (xs ++ ys ++ zs)) (lo : Covers r (ys ++ zs))
    (hi : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Saves n (word c (xs ++ ys ++ zs)) (xs.length + (high r (run c xs) ys).length) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [List.append_assoc] at leg ⊢
  have arm := ((legalPath_append ..).mp leg).2
  obtain ⟨bs,hb,eq,h⟩ := projectUpper r _ _ ((legalPath_append ..).mp arm).2
  have play : Plays m (high r (run (run c xs) ys) zs) :=
    ⟨_,bs,hb,fun i => h i (hi _ (Nat.le_add_right ..)),eq⟩
  obtain ⟨V,hv,sub,len⟩ := reinsert r _ _ arm lo
    (by rw [high_append]; exact List.sublist_append_right ..) play
  rw [high_append,List.length_append,List.length_append] at len
  refine ⟨V,hv,?_,?_⟩
  · rw [word_append]; exact sub.trans (List.sublist_append_right ..)
  · rw [length_word,List.length_append,List.length_append]; omega


theorem AtPeg.final (c : Board n p) (xs : List (Move n p)) (i : Fin n) :
    AtPeg c xs i (run c xs i) := ⟨xs,[],by simp,rfl⟩

theorem AtPeg.suffix {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg (run c xs) ys i P) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨xs++us,vs,by simp [eq],by rw [run_append,e]⟩

theorem AtPeg.front {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (ys : List (Move n p)) : AtPeg c (xs++ys) i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  exact ⟨us,vs++ys,by simp [eq],e⟩

theorem AtPeg.split {c : Board n p} {xs ys : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c (xs++ys) i P) : AtPeg c xs i P ∨ AtPeg (run c xs) ys i P := by
  obtain ⟨us,vs,eq,e⟩ := h
  rcases List.append_eq_append_iff.mp eq with ⟨bs,rfl,rfl⟩ | ⟨bs,rfl,rfl⟩
  · right; exact ⟨bs,_,rfl,by rwa [← run_append]⟩
  · left; exact ⟨_,bs,rfl,e⟩

theorem AtPeg.start_of_idle {c : Board n p} {xs : List (Move n p)} {i : Fin n} {P : Fin p}
    (h : AtPeg c xs i P) (idle : ¬Visits xs i) : c i = P := by
  obtain ⟨us,vs,rfl,eq⟩ := h
  rw [visits_append] at idle
  rw [run_stationary c i us (fun m hm e => idle (.inl ⟨m,hm,e⟩))] at eq
  exact eq

theorem AtPeg.activation {c : Board n p} {xs : List (Move n p)} {i j : Fin n} {P : Fin p}
    (h : AtPeg c xs j P) (leg : LegalPath c xs) (lt : i < j)
    (v : Visits xs j) (endAt : run c xs i = P) : Visits xs i := by
  apply Classical.byContradiction
  intro idle
  have b := barrier i j lt c xs leg idle
  have eq : c i = P := (run_stationary c i xs (fun a ha e => idle ⟨a,ha,e⟩)).symm.trans endAt
  obtain ⟨us,vs,rfl,e⟩ := h
  have sep := blocked_larger_stays_off c lt us ((legalPath_append ..).mp leg).1
    (fun m hm e => idle ⟨m,List.mem_append_left _ hm,e⟩) (fun z => b.1 z v)
  exact sep (e.trans eq.symm)

theorem high_length (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).length = xs.countP (fun a => decide (r ≤ a.1.val)) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : r ≤ a.1.val
    · simp [high,List.countP_cons,h,Nat.not_lt_of_le h,ih]
    · simp [high,List.countP_cons,h,Nat.lt_of_not_le h,ih]

/-- Three-peg price of a selected set of upper disks avoiding one peg. -/
theorem upperTransfer {k : Nat} (r : Nat) (f : Fin k → Fin n)
    (ord : ∀ i j, i < j → f i < f j) (large : ∀ i, r ≤ (f i).val)
    (c : Board n 4) (xs : List (Move n 4)) (leg : LegalPath c xs)
    (P L : Fin 4) (pl : P ≠ L)
    (init : ∀ i, c (f i) = P) (off : ∀ i, ¬AtPeg c xs (f i) L)
    (endAt : ∃ T, T ≠ P ∧ ∀ i, run c xs (f i) = T) :
    2^k - 1 ≤ (high r c xs).length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    obtain ⟨T,tp,last⟩ := endAt
    have tl : T ≠ L := fun e => off 0 ⟨xs,[],by simp,(last _).trans e⟩
    have safe : Throughout (fun b => ∀ i, (b ∘ f) i ≠ L) c xs :=
      throughout_of_prefixes _ _ (fun us vs e i bad => off i ⟨us,vs,e,bad⟩)
    obtain ⟨ys,ly,runY,lenY,keep⟩ := project_selected_throughout f ord
      (fun i => decide (r ≤ i.val)) (fun i => by simp [large]) c xs leg
      (fun b => ∀ i, b i ≠ L) safe
    obtain ⟨zs,lz,runZ,lenZ,_⟩ := replay id (fun _ _ lt => lt) (· ≠ L)
      (omitPeg L) (fun _ _ => omit_inj) _ _ ly keep
    rw [runY] at runZ
    have start : omitPeg L ∘ (c ∘ f) ∘ id = fun _ => omitPeg L P := by
      funext i; simp [init]
    have finish : omitPeg L ∘ (run c xs ∘ f) ∘ id = fun _ => omitPeg L T := by
      funext i; simp [last]
    rw [start] at lz runZ
    rw [finish] at runZ
    have lb := three_tower _ _ _ (fun eq => tp (omit_inj tl pl eq.symm)) zs lz runZ
    rw [high_length]; omega

theorem lowClear (t : Nat) (P : Fin 4) (d : Fin n) (xs : List (Move n 4)) (B : Fin 4)
    (leg : LegalPath (fun _ => P) (xs ++ [(d,B)])) :
    2^(t+1)*(d.val+1) ≤ xs.length + 2^(t+1)*(tri (t+1)+1) := by
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (xs ++ [(d,B)])) (f (Fin.last d.val)) :=
    ⟨(d,B),by simp,rfl⟩
  have cost := tower_at_visit f (fun _ _ lt => lt) _ [] (xs ++ [(d,B)]) leg vis P (Reach.refl _) (four_tower _)
  simp only [List.length_nil,List.length_append,List.length_cons] at cost
  have line := four_support (t+2) (d.val+1)
  rw [costFour_succ,tri_succ (t+1),Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,
    Nat.mul_comm (t+1) (2*2^(t+1))] at line
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at line ⊢
  omega

theorem clip_price (t k r a b : Nat)
    (lo : 2^(t+1)*r ≤ a + 2^(t+1)*(tri (t+1)+1)) (hi : 2^k-1 ≤ b) :
    2^(t+1)*(r+k+2) ≤ a+b+towerCharge t := by
  have pow := three_support (t+1) k
  have := Nat.two_pow_pos (t+1)
  have pos := Nat.two_pow_pos k
  rw [towerCharge,tri_succ (t+1)]
  simp only [Nat.mul_add,Nat.mul_one] at lo pow ⊢
  omega

theorem saved_strong {t d : Nat} {W : Word 5} (s : Saves n W d)
    (le : 2^(t+1)*n ≤ d+towerCharge t) : Strong t n W := by
  obtain ⟨V,h,sub,len⟩ := s
  exact ⟨n,V,h,sub,by rw [Nat.mul_assoc]; omega⟩

/-- Existence of a top index plus one, including the empty choice. -/
theorem topRank (k : Nat) (A : Fin n → Prop) :
    ∃ r, r ≤ k ∧ (∀ i : Fin n, r ≤ i.val → i.val < k → ¬A i) ∧
      (r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ A i) := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,fun _ _ h => by omega,.inl rfl⟩
  | succ k ih =>
    by_cases hit : ∃ i : Fin n, i.val = k ∧ A i
    · obtain ⟨i,eq,h⟩ := hit
      exact ⟨_,Nat.le_refl _,fun _ l u => by omega,.inr ⟨i,by omega,h⟩⟩
    · obtain ⟨r,hr,maxr,w⟩ := ih
      refine ⟨r,by omega,?_,w⟩
      intro i lo hi v
      by_cases e : i.val = k
      · exact hit ⟨i,e,v⟩
      · exact maxr i lo (by omega) v

/-- Split the prefix before the first move of m at a lower bottom d, or
use the empty prefix if the lower group is empty. -/
theorem lowStart (t : Nat) (P L : Fin 4) (pl : P ≠ L) (m : Fin n)
    (xs ys : List (Move n 4)) (r : Nat) (hr : r ≤ m.val)
    (leg : LegalPath (fun _ => P) (xs ++ ys))
    (clear : ∀ i, i < m → run (fun _ => P) xs i ≠ P)
    (hit : r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ AtPeg (fun _ => P) (xs++ys) i L) :
    ∃ as bs, xs = as ++ bs ∧
       2^(t+1)*r ≤ as.length + 2^(t+1)*(tri (t+1)+1) ∧
       high r (fun _ => P) as = [] ∧
       ∀ i : Fin n, i.val < r →
         Visits (bs ++ ys) i ∨ ∃ d, i < d ∧ Visits (bs ++ ys) d ∧
           AtPeg (run (fun _ => P) as) (bs++ys) d L := by
  rcases hit with rfl | ⟨d,rfl,dl⟩
  · exact ⟨[],xs,rfl,by simp,rfl,fun i hi => by omega⟩
  have seen : Visits xs d := by
    apply Classical.byContradiction
    intro no
    exact clear d (by omega) (run_stationary _ d xs (fun m hm e => no ⟨m,hm,e⟩))
  obtain ⟨as,D,bs,rfl,idle⟩ := first_disk_move d xs seen
  have before := ((legalPath_append ..).mp leg).1
  have la := ((legalPath_append ..).mp before).1
  have cut : LegalPath (fun _ => P) (as ++ [(d,D)]) :=
    ((legalPath_append _ (as ++ [(d,D)]) bs).mp (by simpa using before)).1
  have v : Visits (((d,D)::bs) ++ ys) d := ⟨_,List.mem_cons_self,rfl⟩
  refine ⟨as,(d,D)::bs,rfl,lowClear t P d as D cut,?_,?_⟩
  · apply high_idle
    intro i hi
    exact (barrier d i (by omega) _ _ la (fun ⟨a,h,e⟩ => idle a h e)).1 rfl
  · intro i hi
    by_cases eq : i = d
    · subst i; exact .inl v
    · rw [List.append_assoc] at dl
      exact .inr ⟨d,by omega,v,dl.split.resolve_left (fun earlier =>
        pl (earlier.start_of_idle (fun ⟨a,h,e⟩ => idle a h e)))⟩

theorem highClear (m : Fin n) (r : Nat) (hr : r ≤ m.val)
    (P L D : Fin 4) (pl : P ≠ L) (pd : P ≠ D) (dl : D ≠ L)
    (xs : List (Move n 4)) (leg : LegalPath (fun _ => P) xs)
    (clear : ∀ i, i < m → run (fun _ => P) xs i ≠ P ∧ run (fun _ => P) xs i ≠ D)
    (off : ∀ i : Fin n, r ≤ i.val → i.val < m.val → ¬AtPeg (fun _ => P) xs i L) :
    2^(m.val-r)-1 ≤ (high r (fun _ => P) xs).length := by
  let f : Fin (m.val-r) → Fin n := fun i => ⟨r+i.val,by omega⟩
  have large (i) : r ≤ (f i).val := Nat.le_add_right ..
  have lt (i) : f i < m := by simp [Fin.lt_def,f]; omega
  have ord : ∀ i j, i < j → f i < f j := by simp [Fin.lt_def,f]
  apply upperTransfer r f ord large _ _ leg P L pl (fun _ => rfl)
    (fun i => off _ (large i) (lt i))
  by_cases pos : 0 < m.val-r
  · let z : Fin (m.val-r) := ⟨0,pos⟩
    have safe (i) : run (fun _ => P) xs (f i) ≠ L :=
      fun e => off _ (large i) (lt i) ⟨xs,[],by simp,e⟩
    have a := clear _ (lt z)
    refine ⟨_,a.1,?_⟩
    intro i
    have b := clear _ (lt i)
    have hz := safe z
    have hi := safe i
    omega
  · exact ⟨D,pd.symm,fun i => by have := i.isLt; omega⟩

/-- The primary target is the first destination of m if that destination
is available at the end. Otherwise use the final peg of m. The secondary
target is distinct from this first destination in both cases. -/
theorem twoTargets (P X D T : Fin 4) (px : P ≠ X) (pd : P ≠ D)
    (tp : T ≠ P) (tx : T ≠ X) :
    ∃ R L, P ≠ L ∧ D ≠ L ∧ (R = D ∨ R = T) ∧
      ∀ a : Fin 4, a ≠ P → a ≠ X → a = R ∨ a = L := by
  have spare (b : Fin 4) (bp : b ≠ P) (bx : b ≠ X) :
      ∃ L : Fin 4, L ≠ P ∧ L ≠ X ∧ L ≠ b := by
    by_cases h0 : (0 : Fin 4) ≠ P ∧ (0 : Fin 4) ≠ X ∧ (0 : Fin 4) ≠ b
    · exact ⟨0,h0⟩
    by_cases h1 : (1 : Fin 4) ≠ P ∧ (1 : Fin 4) ≠ X ∧ (1 : Fin 4) ≠ b
    · exact ⟨1,h1⟩
    by_cases h2 : (2 : Fin 4) ≠ P ∧ (2 : Fin 4) ≠ X ∧ (2 : Fin 4) ≠ b
    · exact ⟨2,h2⟩
    exact ⟨3,by omega⟩
  by_cases dx : D = X
  · obtain ⟨L,lp,lx,lt⟩ := spare T tp tx
    exact ⟨T,L,lp.symm,by omega,.inr rfl,fun _ _ _ => by omega⟩
  · obtain ⟨L,lp,lx,ld⟩ := spare D pd.symm dx
    exact ⟨D,L,lp.symm,ld.symm,.inl rfl,fun _ _ _ => by omega⟩

/-- At a clearing, keep the first move of the original tower bottom b.
The next largest disk m determines the primary target. It does not have
to stay there, since its arrival already forces the required activity. -/
theorem clearing_save (t : Nat) (P X : Fin 4) (b m : Fin n)
    (hb : b.val+1=n) (hm : m.val+1=b.val) (xs : List (Move n 4))
    (leg : LegalPath (fun _ => P) (xs ++ [(b,X)]))
    (idle : ∀ a ∈ xs, a.1 ≠ b) :
    ∃ d, Saves n (word (fun _ => P) (xs ++ [(b,X)])) d ∧
      2^(t+1)*n ≤ d + towerCharge t := by
  let c : Board n 4 := fun _ => P
  have ⟨lx,last⟩ := (legalPath_append c xs [(b,X)]).mp leg
  have old : run c xs b = P := run_stationary c b xs idle
  have px : P ≠ X := old ▸ last.1.1
  have clear (i) (lt : i < b) : run c xs i ≠ P ∧ run c xs i ≠ X := by
    rw [← old]; exact last.1.2 i lt
  have vm : Visits xs m := by
    apply Classical.byContradiction
    intro fixed
    exact (clear m (by omega)).1 (run_stationary _ m xs (fun a ha e => fixed ⟨a,ha,e⟩))
  obtain ⟨us,D,vs,rfl,fix⟩ := first_disk_move m xs vm
  let ys := (m,D)::vs
  obtain ⟨lu,ly⟩ := (legalPath_append c us ys).mp lx
  have stay : run c us m = P := run_stationary c m us fix
  have pd : P ≠ D := stay ▸ ly.1.1
  have cm (i) (lt : i < m) : run c us i ≠ P ∧ run c us i ≠ D := by
    rw [← stay]; exact ly.1.2 i lt
  obtain ⟨R,L,pl,dl,whereR,targets⟩ := twoTargets P X D _ px pd
    (clear m (by omega)).1 (clear m (by omega)).2
  have onR : AtPeg (run c us) ys m R := by
    rcases whereR with rfl | rfl
    · exact ⟨[(m,R)],vs,rfl,by simp [run,place]⟩
    · rw [run_append]; exact AtPeg.final _ _ _
  have moved : Visits ys m := ⟨_,List.mem_cons_self,rfl⟩
  obtain ⟨r,hr,off,hit⟩ := topRank m.val (fun i => AtPeg c (us++ys) i L)
  obtain ⟨as,bs,eq,start,empty,covered⟩ := lowStart t P L pl m us ys r hr lx
    (fun i lt => (cm i lt).1) hit
  have highPay := highClear m r hr P L D pl pd dl us lu cm
    (fun i ge lt v => off i ge lt (v.front ys))
  change 2^(m.val-r)-1 ≤ (high r c us).length at highPay
  rw [eq,high_append,show high r c as = [] from empty,List.nil_append] at highPay
  have pay := clip_price t _ _ _ _ start highPay
  rw [show r+(m.val-r)+2 = n by omega] at pay
  have cover (i) (lt : i < b) :
      run c (us++ys) i = R ∨ run c (us++ys) i = L :=
    targets _ (clear i lt).1 (clear i lt).2
  have activeHi (i : Fin n) (ge : r ≤ i.val) : Visits (ys ++ [(b,X)]) i := by
    rw [visits_append]
    by_cases eqb : i = b
    · exact .inr ⟨_,List.mem_cons_self,eqb.symm⟩
    by_cases eqm : i = m
    · exact .inl (eqm.symm ▸ moved)
    have atR := (cover i (by omega)).resolve_right
      (fun atL => off i ge (by omega) ⟨_,[],by simp,atL⟩)
    rw [run_append] at atR
    exact .inl (onR.activation ly (by omega) moved atR)
  have actLo : Covers r (bs ++ (ys ++ [(b,X)])) := by
    intro i hi
    rw [← List.append_assoc,visits_append]
    left
    rcases covered i hi with vi | ⟨d,lt,vd,seen⟩
    · exact vi
    have endAt := cover i (by omega)
    have l : LegalPath c (us++ys) := lx
    rw [eq,List.append_assoc] at l endAt
    rw [run_append] at endAt
    have tail := ((legalPath_append ..).mp l).2
    rcases endAt with atR | atL
    · rw [eq,run_append] at onR
      exact onR.suffix.activation tail (by omega) ((visits_append ..).mpr (.inr moved)) atR
    · exact seen.activation tail lt vd atL
  have join : (us++ys) ++ [(b,X)] = as ++ bs ++ (ys ++ [(b,X)]) := by
    rw [eq,List.append_assoc (as ++ bs)]
  change LegalPath c ((us++ys) ++ [(b,X)]) at leg
  change ∃ d, Saves n (word c ((us++ys) ++ [(b,X)])) d ∧ _
  rw [join] at leg ⊢
  exact ⟨_,clip (by omega) c as bs _ leg actLo activeHi,pay⟩

theorem towerFour (t : Nat) {A : Fin 4} {W : Word 4} (h : Tower n A W) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (towerCharge t) := by
  obtain ⟨xs,leg,all,inc⟩ := h
  apply Score.mono _ inc
  match n with
  | 0 => exact Score.empty (by simp)
  | 1 =>
    have bound : 2^(t+1) ≤ towerCharge t := by
      rw [towerCharge,Nat.mul_add,Nat.mul_one]; omega
    exact Plays.keep (n := 1) ⟨_,xs,leg,all,rfl⟩ (by rw [Nat.mul_one,Nat.mul_one]; omega)
  | k+2 =>
    let b := Fin.last (k+1)
    let m : Fin (k+2) := ⟨k,by omega⟩
    obtain ⟨us,X,vs,rfl,idle⟩ := first_disk_move b xs (all b)
    rw [List.append_cons] at leg ⊢
    obtain ⟨d,saved,pay⟩ := clearing_save t A X b m rfl rfl us ((legalPath_append ..).mp leg).1 idle
    rw [word_append]
    obtain ⟨V,hv,sub,len⟩ := saved.mono (List.sublist_append_left _ (word (run (fun _ => A) (us ++ [(b,X)])) vs))
    change 2^(t+1)*(k+2) ≤ d + towerCharge t at pay
    exact ⟨k+2,V,hv,sub,by rw [Nat.mul_assoc]; simp only [List.length_append,length_word] at len ⊢; omega⟩

theorem towerFourOff (t : Nat) {P A : Fin 5} {W : Word 5}
    (h : Tower n A W) (off : Avoids P W) : Strong t n W := by
  obtain ⟨V,hv,sub⟩ := h.shrink off
  exact ((towerFour t hv).map _ (fun _ _ => lift_inj P)).mono sub

end Hanoi.Replay
