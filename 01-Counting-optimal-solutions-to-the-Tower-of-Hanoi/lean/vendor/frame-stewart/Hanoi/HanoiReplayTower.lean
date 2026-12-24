module

public import HanoiReplayThree

@[expose] public section

/-! Tower prices. If a single large disk moves from a separate peg
onto the original tower peg, reverse just that edge in the replay. -/
namespace Hanoi.Replay
open Essential FrameLevels

variable {n p k : Nat} {W : Word p}

def Tower (n : Nat) (A : Fin p) (w : Word p) : Prop :=
  ∃ xs : List (Move n p), LegalPath (fun _ => A) xs ∧ (∀ i, Visits xs i) ∧
    (word (fun _ => A) xs).Sublist w

theorem Tower.inc {A : Fin p} {U : Word p} (h : Tower n A U) (sub : U.Sublist W) :
    Tower n A W := by
  obtain ⟨xs,hx,all,w⟩ := h
  exact ⟨xs,hx,all,w.trans sub⟩

theorem Tower.shrink {w : Word (k+2)} {P A : Fin (k+2)} (h : Tower n A w)
    (off : Avoids P w) :
    ∃ V, Tower n (omitPeg P A) V ∧ (V.map (renameEdge (liftPeg P))).Sublist w := by
  obtain ⟨xs,hx,all,sub⟩ := h
  have a := off.sub sub
  obtain ⟨ys,hy,_,eq,vis⟩ := Replay.shrink _ xs hx a (fun i => a.start (all i))
  exact ⟨_,⟨ys,hy,fun i => vis i (all i),.refl _⟩,by simpa only [Function.comp_def,← eq] using sub⟩

/-- A disk larger than all the others is irrelevant until its first move. -/
theorem changeBase (c d : Board n p) (j : Fin n) (last : ∀ i, i ≠ j → i < j)
    (same : ∀ i, i ≠ j → c i = d i) (xs : List (Move n p)) (leg : LegalPath c xs)
    (fixed : ¬Visits xs j) :
    LegalPath d xs ∧ word d xs = word c xs ∧ ∀ i, i ≠ j → run c xs i = run d xs i := by
  induction xs generalizing c d with
  | nil => exact ⟨trivial,rfl,same⟩
  | cons a xs ih =>
    have ne : a.1 ≠ j := fun eq => fixed ⟨_,List.mem_cons_self,eq⟩
    have step : Legal d a := by
      have h := same a.1 ne
      refine ⟨by rw [← h]; exact leg.1.1,?_⟩
      intro i hi
      have lt := last _ ne
      rw [← h,← same i (by omega)]
      exact leg.1.2 i hi
    have next : ∀ i, i ≠ j → place c a.1 a.2 i = place d a.1 a.2 i :=
      fun i h => by simp [place,same i h]
    obtain ⟨ly,eq,after⟩ := ih _ _ next leg.2 (fun v => fixed ((visits_cons ..).mpr (.inr v)))
    exact ⟨⟨step,ly⟩,by simp [word,eq,same a.1 ne],after⟩

theorem towerArrival (c : Board n p) (j : Fin n) (A : Fin p)
    (others : ∀ i, i ≠ j → i < j ∧ c i = A)
    (xs : List (Move n p)) (leg : LegalPath c (xs ++ [(j,A)]))
    (idle : ∀ m ∈ xs, m.1 ≠ j) : Tower n A (word c (xs ++ [(j,A)])) := by
  let d : Board n p := fun _ => A
  obtain ⟨before,after⟩ := (legalPath_append ..).mp leg
  have old := run_stationary c j xs idle
  have new := run_stationary d j xs idle
  change run d xs j = A at new
  obtain ⟨ld,eq,last⟩ := changeBase c d j (fun i ne => (others i ne).1)
    (fun i ne => (others i ne).2) xs before (fun ⟨m,hm,e⟩ => idle m hm e)
  have step : Legal (run d xs) (j,c j) := by
    simp only [Legal,new,← old]
    exact ⟨after.1.1.symm,fun i lt => by
      rw [← last i (by omega)]; exact (after.1.2 i lt).symm⟩
  refine ⟨xs ++ [(j,c j)],(legalPath_append ..).mpr ⟨ld,step,trivial⟩,?_,?_⟩
  · intro i
    rw [visits_append]
    by_cases e : i = j
    · subst i; exact .inr ⟨_,List.mem_cons_self,rfl⟩
    · left
      apply Classical.byContradiction
      intro nv
      have fix := run_stationary c i xs (fun m hm e => nv ⟨m,hm,e⟩)
      exact (after.1.2 i (others i e).1).2 (fix.trans (others i e).2)
  · change (word d _).Sublist _
    simp only [word_append,word,new,old,eq,edge_symm A (c j)]
    exact .refl _

/-- It suffices that all but the largest are on A, and its first move
is incident with A. -/
theorem toTower (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (all : ∀ i, Visits xs i) (A : Fin p)
    (special : ∀ j, c j ≠ A → (∀ i, i ≠ j → i < j ∧ c i = A) ∧
      ∀ us B vs, xs = us ++ (j,B)::vs → (∀ m ∈ us, m.1 ≠ j) → B = A) :
    Tower n A (word c xs) := by
  by_cases tower : ∀ i, c i = A
  · have eq : c = fun _ => A := funext tower
    subst c; exact ⟨xs,leg,all,.refl _⟩
  obtain ⟨j,ne⟩ := Classical.not_forall.mp tower
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move j xs (all j)
  have e := (special j ne).2 us B vs eq idle
  subst B
  have join : xs = (us ++ [(j,A)]) ++ vs := by simp [eq]
  rw [join] at leg ⊢
  rw [word_append]
  exact (towerArrival c j A (special j ne).1 us ((legalPath_append ..).mp leg).1 idle).inc
    (List.sublist_append_left ..)

/-- Before the last move in a clearing, if two disks end on the same
peg, the smaller one must move again from the larger one's first move. -/
theorem active_after (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    {i j : Fin n} (lt : i < j) (vj : Visits xs j) (together : run c xs i = run c xs j) :
    Visits xs i := by
  apply Classical.byContradiction
  intro nv
  have fix : ∀ m ∈ xs, m.1 ≠ i := fun m hm e => nv ⟨m,hm,e⟩
  have apart : c j ≠ c i := fun e => (barrier i j lt c xs leg nv).1 e vj
  exact blocked_larger_stays_off c lt xs leg fix apart
    (together.symm.trans (run_stationary c i xs fix))

theorem towerThreeSave (A : Fin 3) (xs : List (Move (k+2) 3))
    (leg : LegalPath (fun _ => A) xs) (all : ∀ i, Visits xs i) :
    ∃ V, Plays (k+2) V ∧ V.Sublist (word (fun _ => A) xs) ∧
      V.length + 2^k ≤ xs.length + 1 := by
  let c : Board (k+2) 3 := fun _ => A
  let b := Fin.last (k+1)
  let d : Fin (k+2) := ⟨k,by omega⟩
  have lt : d < b := by simp [d,b,Fin.lt_def]
  obtain ⟨us,B,vs,eq,idle⟩ := first_disk_move b xs (all b)
  subst xs
  have ⟨lu,lv⟩ := (legalPath_append ..).mp leg
  have vb : Visits us d := by
    apply Classical.byContradiction
    intro nv
    have ed := run_stationary c d us (fun m hm e => nv ⟨m,hm,e⟩)
    exact (lv.1.2 d lt).1 (ed.trans (run_stationary c b us idle).symm)
  obtain ⟨as,D,bs,eu,idled⟩ := first_disk_move d us vb
  subst us
  let rest := (d,D)::bs
  have pre : LegalPath c as := ((legalPath_append ..).mp lu).1
  have lr : LegalPath (run c as) rest := ((legalPath_append ..).mp lu).2
  have whole : LegalPath (run c as) (rest ++ (b,B)::vs) :=
    (legalPath_append ..).mpr ⟨lr,by rw [← run_append]; exact lv⟩
  have cover (i : Fin (k+2)) : Visits (rest ++ (b,B)::vs) i := by
    rw [visits_append]
    have vd : Visits rest d := ⟨_,List.mem_cons_self,rfl⟩
    by_cases ib : i = b
    · exact .inr ⟨_,List.mem_cons_self,ib.symm⟩
    by_cases id : i = d
    · exact .inl (id.symm ▸ vd)
    have bval : b.val = k+1 := rfl
    have dval : d.val = k := rfl
    apply Or.inl
    apply active_after _ _ lr (show i < d by omega) vd
    rw [← run_append]
    have hd := lv.1.2 d lt
    have hi := lv.1.2 i (show i < b by omega)
    have ne := lv.1.1
    change run c (as ++ (d,D)::bs) i = run c (as ++ (d,D)::bs) d
    dsimp only [c] at *
    omega
  have saved : 2^k ≤ as.length+1 := by
    let f : Fin (k+1) → Fin (k+2) := fun i => i.castAdd 1
    have cut : LegalPath c ([] ++ (as ++ [(d,D)])) :=
      ((legalPath_append c (as ++ [(d,D)]) bs).mp (by simpa using lu)).1
    have vis : Visits ([] ++ (as ++ [(d,D)])) (f (Fin.last k)) :=
      ⟨(d,D),by simp,rfl⟩
    have cost := tower_at_visit f (fun _ _ lt => lt) c [] _ cut vis A
      (Reach.refl _) (three_tower (k+1))
    have := Nat.two_pow_pos k
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_succ] at cost
    omega
  refine ⟨_,⟨_,_,whole,cover,rfl⟩,?_,?_⟩
  · rw [List.append_assoc,word_append _ as]
    exact List.sublist_append_right ..
  · simp only [length_word,rest,List.length_append,List.length_cons]
    omega

theorem towerThree (t : Nat) {A : Fin 3} {w : Word 3} (h : Tower n A w) :
    Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨xs,leg,all,inc⟩ := h
  apply Score.mono _ inc
  match n with
  | 0 => exact Score.empty (by simp)
  | 1 =>
    have x := Nat.mul_le_mul_left (2^(t+1)) (show 2 ≤ t+2 by omega)
    rw [Nat.mul_comm _ 2] at x
    exact Score.empty (by rw [Nat.mul_one]; omega)
  | k+2 =>
    obtain ⟨V,play,sub,len⟩ := towerThreeSave A xs leg all
    refine ⟨_,V,play,sub,?_⟩
    have line := three_support (t+1) k
    have ha := Nat.two_pow_pos (t+1)
    have hb := Nat.two_pow_pos k
    rw [length_word,Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.mul_one] at line ⊢
    omega

theorem towerThreeOff (t : Nat) {P A : Fin 4} {w : Word 4} (h : Tower n A w)
    (off : Avoids P w) : Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*(t+2)+1) := by
  obtain ⟨V,hv,sub⟩ := h.shrink off
  exact ((towerThree t hv).map _ (fun _ _ => lift_inj P)).mono sub

end Hanoi.Replay
