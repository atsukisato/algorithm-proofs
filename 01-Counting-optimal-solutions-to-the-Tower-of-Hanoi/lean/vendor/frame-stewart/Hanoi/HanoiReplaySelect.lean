module

public import HanoiReplaySupport

@[expose] public section

/-! Selecting active disks and omitting unused pegs while preserving
ordered edge words. -/
namespace Hanoi.Replay
open Essential

variable {n p q k j μ L D : Nat} {w t : Word p}

def Score (μ : Nat) (w : Word p) (L D : Nat) : Prop :=
  ∃ j, ∃ V : Word p, Plays j V ∧ V.Sublist w ∧ L + V.length ≤ w.length + μ*j + D

theorem Score.weaken {L' D' : Nat} (s : Score μ w L D) (cost : L'+D ≤ L+D') :
    Score μ w L' D' := by
  obtain ⟨i,V,play,sub,h⟩ := s
  exact ⟨i,V,play,sub,by omega⟩

theorem Score.sub {L' D' : Nat} (s : Score μ w L D) (inc : w.Sublist t)
    (cost : L'+w.length+D ≤ L+t.length+D') : Score μ t L' D' := by
  obtain ⟨i,V,play,h,e⟩ := s
  exact ⟨i,V,play,h.trans inc,by omega⟩

theorem Score.mono (s : Score μ w L D) (inc : w.Sublist t) : Score μ t L D :=
  s.sub inc (by have := inc.length_le; omega)

theorem empty_play (p : Nat) : Plays 0 ([] : Word p) :=
  ⟨Fin.elim0,[],trivial,fun i => Fin.elim0 i,rfl⟩

theorem Score.empty (le : L ≤ w.length + D) : Score μ w L D :=
  ⟨0,[],empty_play p,List.nil_sublist _,by simpa⟩

theorem Plays.keep (play : Plays n w) (le : L ≤ μ*n + D) : Score μ w L D :=
  ⟨n,w,play,.refl _,by omega⟩

def liftPeg (P : Fin (k+2)) (a : Fin (k+1)) : Fin (k+2) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩

theorem lift_omit (P a : Fin (k+2)) (h : a ≠ P) : liftPeg P (omitPeg P a) = a := by
  unfold liftPeg omitPeg
  by_cases lt : a.val < P.val
  · simp [lt]
  · have e : ¬a.val - 1 < P.val := by omega
    simp [lt,e,Fin.ext_iff]; omega

theorem lift_inj (P : Fin (k+2)) {a b : Fin (k+1)} (h : liftPeg P a = liftPeg P b) :
    a = b := by
  unfold liftPeg at h
  split at h <;> split at h <;> simp [Fin.ext_iff] at * <;> omega

def renameEdge (f : Fin p → Fin q) (e : Edge p) : Edge q := edge (f e.1) (f e.2)

@[simp] theorem rename_edge (f : Fin p → Fin q) (a b : Fin p) :
    renameEdge f (edge a b) = edge (f a) (f b) := by
  unfold renameEdge edge
  split <;> simp only <;> first | rfl | exact edge_symm _ _

theorem relabel (f : Fin p → Fin q) (ok : Fin p → Prop)
    (inj : ∀ a b, ok a → ok b → f a = f b → a = b)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs)
    (init : ∀ i, ok (c i)) (dests : ∀ a ∈ xs, ok a.2) :
    ∃ ys, LegalPath (f ∘ c) ys ∧ run (f ∘ c) ys = f ∘ run c xs ∧
      word (f ∘ c) ys = (word c xs).map (renameEdge f) ∧
      ∀ i, Visits xs i → Visits ys i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    have hd := dests a List.mem_cons_self
    have eq : place (f ∘ c) a.1 (f a.2) = f ∘ place c a.1 a.2 := by
      funext i; by_cases e : i = a.1 <;> simp [place,e]
    obtain ⟨ys,ly,last,letters,v⟩ := ih _ leg.2
      (by intro i; by_cases e : i = a.1 <;> simp [place,e,hd,init])
      (fun b hb => dests _ (List.mem_cons_of_mem _ hb))
    refine ⟨(a.1,f a.2)::ys,⟨?_,by rwa [eq]⟩,?_,?_,?_⟩
    · refine ⟨fun h => leg.1.1 (inj _ _ (init _) hd h),?_⟩
      intro i hi
      have z := leg.1.2 i hi
      exact ⟨fun h => z.1 (inj _ _ (init _) (init _) h),fun h => z.2 (inj _ _ (init _) hd h)⟩
    · simp only [run,eq,last]
    · simp [word,eq,letters]
    · intro i h; rw [visits_cons] at h ⊢; exact h.imp id (v i)

theorem Plays.map (play : Plays n w) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Plays n (w.map (renameEdge f)) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := relabel f (fun _ => True) (fun _ _ _ _ e => inj e)
    c xs hx (fun _ => trivial) (fun _ _ => trivial)
  exact ⟨_,ys,ly,fun i => v i (all i),letters⟩

theorem Score.map (s : Score μ w L D) (f : Fin p → Fin q)
    (inj : ∀ ⦃a b⦄, f a = f b → a = b) : Score μ (w.map (renameEdge f)) L D := by
  obtain ⟨i,V,h,sub,cost⟩ := s
  exact ⟨i,_,h.map f inj,sub.map _,by simpa⟩

theorem Avoids.dests {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) : ∀ a ∈ xs, a.2 ≠ P := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    rw [word] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact h.step.1.2
    · exact ih h.step.2 b m

theorem Avoids.restore {P : Fin (k+2)} {c : Board n (k+2)}
    {xs : List (Move n (k+2))} (h : Avoids P (word c xs)) :
    ((word c xs).map (renameEdge (omitPeg P))).map (renameEdge (liftPeg P)) = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [word] at h ⊢
    simp only [List.map_cons,rename_edge, lift_omit P _ h.step.1.1,
      lift_omit P _ h.step.1.2,ih h.step.2]

theorem shrink {P : Fin (k+2)} (c : Board n (k+2)) (xs : List (Move n (k+2)))
    (leg : LegalPath c xs) (away : Avoids P (word c xs)) (init : ∀ i, c i ≠ P) :
    ∃ ys, LegalPath (omitPeg P ∘ c) ys ∧ run (omitPeg P ∘ c) ys = omitPeg P ∘ run c xs ∧
      (word (omitPeg P ∘ c) ys).map (renameEdge (liftPeg P)) = word c xs ∧
      ∀ i, Visits xs i → Visits ys i := by
  obtain ⟨ys,ly,last,letters,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs leg init away.dests
  exact ⟨ys,ly,last,by rw [letters,away.restore],v⟩

theorem Plays.shrink {P : Fin (k+2)} {W : Word (k+2)} (play : Plays n W) (off : Avoids P W) :
    ∃ V : Word (k+1), Plays n V ∧ V.map (renameEdge (liftPeg P)) = W := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,letters,v⟩ := Replay.shrink c xs hx off (fun i => off.start (all i))
  exact ⟨_,⟨_,ys,ly,fun i => v i (all i),rfl⟩,letters⟩

theorem Support.freeOff {K B : Nat} (s : Support (k+1) μ K) (hp : 2 ≤ k+1)
    (q : PairPrice (k+1) μ B) {P : Fin (k+2)} {W : Word (k+2)}
    (play : Plays n W) (off : Avoids P W) :
    Score μ W (2*μ*n) (K+B+1) := by
  obtain ⟨V,hv,rfl⟩ := play.shrink off
  have price : Score μ V (2*μ*n) (K+B+1) := s.free hp q hv
  exact price.map _ (fun _ _ => lift_inj P)

@[simp] theorem high_zero (c : Board n p) (xs : List (Move n p)) : high 0 c xs = word c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [high,word,ih]

/-- A visit is a board observation, possibly the initial or final board. -/
def AtPeg (c : Board n p) (xs : List (Move n p)) (i : Fin n) (P : Fin p) : Prop :=
  ∃ us vs, xs = us ++ vs ∧ run c us i = P

noncomputable def work (S : Fin n → Prop) (xs : List (Move n p)) : Nat := by
  classical
  exact xs.countP (fun a => decide (S a.1))

theorem atPeg_cons {c : Board n p} {xs : List (Move n p)} {i : Fin n} {a : Move n p} {A : Fin p} :
    AtPeg c (a::xs) i A ↔ c i = A ∨ AtPeg (place c a.1 a.2) xs i A := by
  constructor
  · rintro ⟨us,vs,eq,e⟩
    cases us with
    | nil => exact .inl e
    | cons b us =>
      have h := List.cons.inj eq
      refine .inr ⟨us,vs,h.2,?_⟩
      rw [h.1]; exact e
  · rintro (e | ⟨us,vs,eq,e⟩)
    · exact ⟨[],_,rfl,e⟩
    · exact ⟨a::us,vs,by simp [eq],e⟩

/-- The projection keeps exactly the letters of the selected ranks. -/
theorem select_full (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      (∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) ys i A) ∧
      (∀ S, (∀ i, S i ↔ ∃ j, f j = i) → ys.length = work S xs) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  classical
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,.refl _,fun _ h => by simp [Visits] at h,fun _ => rfl,
      by simp [AtPeg,run],fun _ _ => rfl,fun _ _ _ => .refl _⟩
  | cons a xs ih =>
    obtain ⟨ys,legal,last,sub,visit,len,obs,pay,hiSub⟩ := ih _ leg.2
    by_cases hit : ∃ i, f i = a.1
    · obtain ⟨i,hi⟩ := hit
      have same : ∀ j, f j = a.1 ↔ j = i := by
        intro j
        have a := ord i j
        have b := ord j i
        rw [← hi]
        exact ⟨fun _ => by omega,congrArg f⟩
      have update : place c a.1 a.2 ∘ f = place (c ∘ f) i a.2 := by
        funext j; simp [place,same]
      rw [update] at legal last sub obs hiSub
      have step : Legal (c ∘ f) (i,a.2) := by
        simp only [Legal,Function.comp_apply,hi]
        exact ⟨leg.1.1,fun j hj => leg.1.2 _ (by simpa only [hi] using ord j i hj)⟩
      refine ⟨(i,a.2)::ys,⟨step,legal⟩,last,?_,?_,?_,?_,?_,?_⟩
      · simp only [word,Function.comp_apply,hi]
        exact .cons₂ _ sub
      · intro j h
        rw [visits_cons] at h ⊢
        exact h.imp (fun e => ((same j).mp e.symm).symm) (visit j)
      · intro cover
        rw [List.length_cons,List.length_cons,len (fun j h => cover j ((visits_cons ..).mpr (.inr h)))]
      · intro j A
        rw [atPeg_cons,atPeg_cons,obs]
        rfl
      · intro S sel
        have mem := (sel _).mpr ⟨i,hi⟩
        rw [List.length_cons,pay S sel]
        simp [work,List.countP_cons,mem]
      · intro r s bound
        have tail := hiSub r s bound
        simp only [high,Function.comp_apply,hi]
        by_cases lo : i.val < s
        · rw [if_pos lo]
          split
          · exact tail
          · exact .cons _ tail
        · have hr : ¬a.1.val < r := by have := bound i (by omega); omega
          rw [if_neg lo,if_neg hr]
          exact .cons₂ _ tail
    · have update : place c a.1 a.2 ∘ f = c ∘ f := by
        funext j; simp [place,show f j ≠ a.1 from fun h => hit ⟨j,h⟩]
      rw [update] at legal last sub obs hiSub
      refine ⟨ys,legal,last,?_,?_,fun cov => False.elim (hit (cov _ ((visits_cons ..).mpr (.inl rfl)))),?_,?_,?_⟩
      · rw [word]; exact .cons _ sub
      · intro i h
        exact visit i (((visits_cons ..).mp h).resolve_left (fun e => hit ⟨i,e.symm⟩))
      · intro i A
        rw [atPeg_cons,obs]
        exact or_iff_right_of_imp (fun e => ⟨[],ys,rfl,e⟩)
      · intro S sel
        have miss := mt (sel _).mp hit
        rw [pay S sel]
        simp [work,List.countP_cons,miss]
      · intro r s bound
        simp only [high]
        split
        · exact hiSub r s bound
        · exact .cons _ (hiSub r s bound)

theorem select (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (c ∘ f) ys ∧ run (c ∘ f) ys = run c xs ∘ f ∧
      (word (c ∘ f) ys).Sublist (word c xs) ∧
      (∀ i, Visits xs (f i) → Visits ys i) ∧
      ((∀ i, Visits xs i → ∃ j, f j = i) → ys.length = xs.length) ∧
      ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) ys).Sublist (high r c xs) := by
  obtain ⟨ys,ly,last,sub,hit,len,_,_,hi⟩ := select_full f ord c xs leg
  exact ⟨ys,ly,last,sub,hit,len,hi⟩

theorem rank_mem (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩

theorem rank_order (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt; simpa [Fin.lt_def] using lt

noncomputable def ranks (A : Fin n → Prop) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (A i))

@[simp] theorem mem_ranks {A : Fin n → Prop} {i : Fin n} : i ∈ ranks A ↔ A i := by
  classical
  simp [ranks,rank_mem]

theorem ranks_sorted (A : Fin n → Prop) : (ranks A).Pairwise (· < ·) :=
  List.Pairwise.filter _ (rank_order n)

theorem selectRanks (A : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, A i → Visits xs i) :
    ∃ ys, LegalPath (c ∘ (ranks A).get) ys ∧
      run (c ∘ (ranks A).get) ys = run c xs ∘ (ranks A).get ∧
      (word (c ∘ (ranks A).get) ys).Sublist (word c xs) ∧
      (∀ i, Visits ys i) ∧ ((∀ i, Visits xs i → A i) → ys.length = xs.length) := by
  obtain ⟨ys,ly,last,sub,h,len,_⟩ := select _ (order_get _ (ranks_sorted A)) c xs leg
  refine ⟨ys,ly,last,sub,fun i => h i (vis _ (mem_ranks.mp (List.get_mem ..))),?_⟩
  exact fun a => len (fun i vi => List.mem_iff_get.mp (mem_ranks.mpr (a i vi)))

noncomputable def count (A : Fin n → Prop) := (ranks A).length

theorem active (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    Plays (count (Visits xs)) (word c xs) := by
  obtain ⟨ys,ly,_,sub,all,len⟩ := selectRanks (Visits xs) c xs leg (fun _ => id)
  exact ⟨_,ys,ly,all,sub.eq_of_length (by simp [len (fun _ => id)])⟩

theorem count_union {A B : Fin n → Prop} (cover : ∀ i, A i ∨ B i) :
    count A + count B = n + count (fun i => A i ∧ B i) := by
  classical
  have aux (ds : List (Fin n)) :
      (ds.filter (fun i => decide (A i))).length + (ds.filter (fun i => decide (B i))).length =
      ds.length + (ds.filter (fun i => decide (A i ∧ B i))).length := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      have := cover i
      by_cases a : A i <;> by_cases b : B i <;>
        simp [List.filter,a,b] at ih this ⊢ <;> omega
  simpa [count,ranks] using aux (List.finRange n)

theorem count_compl (A : Fin n → Prop) :
    count A + count (fun i => ¬A i) = n := by
  have eq := count_union (A := A) (B := fun i => ¬A i) (fun i => Classical.em (A i))
  have zero : ranks (fun i => A i ∧ ¬A i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  simpa only [count,zero,List.length_nil,Nat.add_zero] using eq

/-- The disks not visited on the left project to an essential path on
the right which still avoids the right blocked peg. -/
theorem Fork.missing (f : Fork n w) :
    ∃ m, ∃ V : Word p, m + count (Visits f.xs) = n ∧
      Plays m V ∧ V.Sublist (word f.v f.ys) ∧ Avoids f.Q V := by
  let A := fun i => ¬ Visits f.xs i
  obtain ⟨ys,ly,_,sub,vis,_,hs⟩ := select _ (order_get _ (ranks_sorted A)) _ _ f.right
  have missed (i) : ¬ Visits f.xs ((ranks A).get i) := (mem_ranks (A := A)).mp (List.get_mem _ i)
  refine ⟨count A,_,by rw [Nat.add_comm]; exact count_compl _,⟨_,ys,ly,?_,rfl⟩,sub,?_⟩
  · exact fun i => vis i ((f.seen _).resolve_left (missed i))
  · have sub' := hs f.low 0 (fun i _ => Nat.le_of_not_gt (fun lt => missed i (f.loL _ lt)))
    rw [high_zero] at sub'
    exact f.offR.sub sub'

end Hanoi.Replay
