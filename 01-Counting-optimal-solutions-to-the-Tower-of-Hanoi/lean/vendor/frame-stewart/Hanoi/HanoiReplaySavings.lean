module

public import HanoiReplayEarly

@[expose] public section

/-! Savings from two groups at a clearing. The lower group is retained
from a departure, while the upper group may be reranked. -/
namespace Hanoi.Replay
open Essential GrosuCut IntervalBound

variable {n p r j a b t k g : Nat} {P D : Fin p} {c : Board n p}
  {xs ys zs : List (Move n p)} {V : Word p}

theorem Savings.insert (hr : r ≤ n) (leg : LegalPath c (xs++ys))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D)
    (lo : Covers r ys)
    (save : Saves j (high r (run c xs) ys ++ [edge P D]) b) :
    Saves (r+j) (word c (xs++ys) ++ [edge P D]) (xs.length+b) := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  rw [run_append] at clear
  obtain ⟨l,w,h⟩ := appendBase ((legalPath_append ..).mp leg).2 pd clear
  have all : Covers r (liftMoves ys ++ [(Fin.last (r+m),D)]) := by
    intro i hi
    induction i using Fin.lastCases with
    | last => simp at hi; omega
    | cast i => exact (visits_append ..).mpr (.inl
        ((liftPath P ((legalPath_append ..).mp leg).2).2.2.2.2 i (lo i hi)))
  obtain ⟨W,play,sub,len⟩ := save
  rw [← h r hr] at sub len
  obtain ⟨U,u,inc,eq⟩ := reinsert (m := m+1) r _ _ l all sub play
  rw [word_append,List.append_assoc]
  rw [w] at inc
  refine ⟨U,u,inc.trans (List.sublist_append_right ..),?_⟩
  simp only [liftMoves,List.length_map,List.length_append,List.length_cons,List.length_nil,
    length_word] at len eq ⊢
  omega

theorem Savings.price (hb : b ≤ n) (save : Saves j V a)
    (enough : n+1 ≤ j+g) (paid : 2^(t+1)*(n-b+1+g) ≤ a + towerCharge t) :
    Score (2^(t+1)) V (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  obtain ⟨W,play,sub,len⟩ := save
  refine ⟨j,W,play,sub,?_⟩
  have h := Nat.mul_le_mul_left (2^(t+1)) (show n-b+1+b ≤ j+g by omega)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at h paid ⊢
  omega

theorem work_disjoint {A C : Fin n → Prop} (apart : ∀ i, A i → C i → False)
    (xs : List (Move n p)) : work A xs + work C xs ≤ xs.length := by
  have u := work_mono (C := fun i => ¬ A i) (fun i h a => apart i a h) xs
  have e := work_split (A := A) (B := fun i => ¬ A i) (xs := xs)
    (fun _ h no => no h) (fun i _ => Classical.em (A i))
  omega

theorem work_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) (xs : List (Move n p)) : work A xs ≤ (high r c xs).length := by
  rw [high_length]
  apply Nat.le_trans (work_mono (C := fun i => r ≤ i.val) ge xs)
  apply Nat.le_of_eq
  unfold work
  congr 1
  funext a
  exact decide_eq_decide.mpr Iff.rfl

theorem gap_high {A : Fin n → Prop} (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (c : Board n p) {i : Fin n} (mv : Visits xs i) (gi : r ≤ i.val) (no : ¬ A i) :
    work A xs + 1 ≤ (high r c xs).length := by
  obtain ⟨m,hm,e⟩ := mv
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  have ha := work_high ge c ls
  have hb := work_high ge (place (run c ls) m.1 m.2) rs
  rw [work_append,high_append,List.length_append,high,if_neg (by omega),List.length_cons]
  have skip : work A (m::rs) = work A rs := by simp [work,List.countP_cons,e,no]
  omega

theorem Savings.combine {A : Fin n → Prop} (hr : r ≤ n) (hb : b ≤ n)
    (leg : LegalPath c (xs++ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D)
    (lo : Covers r (ys++zs)) (ge : ∀ i : Fin n, A i → r ≤ i.val)
    (low : 2^(t+1)*a ≤ work (fun i => i.val < r) xs + 2^(t+1)*(tri (t+1)+1))
    (transfer : 2^(count A)-1 ≤ work A (xs++ys))
    (save : Saves j (high r (run c xs) ys ++
      (high r (run c (xs++ys)) zs ++ [edge P D])) (work A ys))
    (enough : n+1 ≤ r+j+g) (cnt : n-b+1+g ≤ a+count A+2) :
    Score (2^(t+1)) (word c (xs++ys++zs) ++ [edge P D])
      (2*2^(t+1)*(n-b+1)+2^(t+1)*b) (towerCharge t) := by
  rw [List.append_assoc] at leg clear ⊢
  rw [run_append,← List.append_assoc,← high_append] at save
  refine Savings.price hb (Savings.insert hr leg pd clear lo save) enough ?_
  have h := clip_price t _ _ _ _ low transfer
  have w := work_disjoint (A := fun i : Fin n => i.val < r) (C := A)
    (fun i lt hi => Nat.not_lt_of_ge (ge i hi) lt) xs
  rw [work_append] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ cnt) (by omega)

theorem upperPlay {A : Fin n → Prop} (leg : LegalPath c xs)
    (pd : P ≠ D) (clear : ∀ i, run c xs i ≠ P ∧ run c xs i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (all : ∀ i, A i → Visits xs i) :
    ∃ W, Plays (count A+1) W ∧ W.Sublist (high r c xs ++ [edge P D]) := by
  change ∃ W, Plays ((ranks A).length+1) W ∧ W.Sublist (high r c xs ++ [edge P D])
  obtain ⟨ys,h⟩ := focusRanks A leg
  have mem (j) : A ((ranks A).get j) := (members A _).mpr ⟨j,rfl⟩
  have sub := h.upper r 0 (fun j _ => ge _ (mem j))
  rw [high_zero] at sub
  obtain ⟨l,w,_⟩ := appendBase h.legal pd (by rw [h.last]; exact fun j => clear _)
  refine ⟨_,⟨_,_,l,?_,w⟩,sub.append (.refl _)⟩
  intro i
  rw [visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | cast j => exact .inl ((liftPath P h.legal).2.2.2.2 j (h.hit _ (all _ (mem j))))

theorem upperSave {A S : Fin n → Prop} (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i) :
    Saves (count S+1) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨W,play,sub.trans (List.sublist_append_right ..),?_⟩
  rw [List.length_append]
  have := work_high ge c ys
  have := sub.length_le
  omega


theorem stackIdle {L : Fin p} (leg : LegalPath c xs) (off : Avoids L (word c xs)) :
    ∃ ys, LegalPath (stack (fun _ : Fin 1 => L) c) ys ∧
      word (stack (fun _ : Fin 1 => L) c) ys = word c xs ∧
      ∀ i, Visits xs i → Visits ys (Fin.natAdd 1 i) := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    rw [word] at off
    obtain ⟨ys,ly,w,h⟩ := ih leg.2 off.step.2
    refine ⟨(Fin.natAdd 1 i,b)::ys,?_,?_,?_⟩
    · simp only [LegalPath,legal_right,place_right]
      exact ⟨⟨leg.1,fun _ => ⟨off.step.1.1.symm,off.step.1.2.symm⟩⟩,ly⟩
    · simp only [word,stack_right,place_right,w]
    · intro j v
      rw [visits_cons] at v ⊢
      exact v.imp (congrArg (Fin.natAdd 1)) (h j)

theorem Plays.park {U L : Fin p} (play : Plays n V) (ne : U ≠ L)
    (off : Avoids L V) : Plays (1+n) (edge U L::V) := by
  obtain ⟨c,xs,leg,all,rfl⟩ := play
  obtain ⟨ys,ly,w,h⟩ := stackIdle leg off
  let z : Fin 1 := 0
  let f : Board 1 p := fun _ => U
  have eq : place f z L = fun _ => L := by
    funext i
    have : i = z := by omega
    simp [place,this]
  refine ⟨stack f c,(z.castAdd n,L)::ys,?_,?_,?_⟩
  · simp only [LegalPath,legal_left,place_left,eq]
    exact ⟨⟨ne,fun i hi => by change i < z at hi; omega⟩,ly⟩
  · intro i
    rw [visits_cons]
    induction i using Fin.addCases with
    | left i => exact .inl (congrArg (fun j : Fin 1 => j.castAdd n) (show z = i by omega))
    | right i => exact .inr (h i (all _))
  · simp only [word,stack_left,place_left,eq,w]; rfl

theorem arrivalLetter {i : Fin n} {L : Fin p} (ge : r ≤ i.val)
    (init : c i ≠ L) (atL : run c xs i = L) :
    ∃ U, U ≠ L ∧ edge U L ∈ high r c xs := by
  induction xs generalizing c with
  | nil => exact False.elim (init atL)
  | cons a xs ih =>
    by_cases hit : place c a.1 a.2 i = L
    · have eq : i = a.1 := by
        by_cases e : i = a.1
        · exact e
        · simp [place,e] at hit; contradiction
      subst i
      simp [place] at hit
      exact ⟨_,init,by rw [high,if_neg (Nat.not_lt_of_ge ge),hit]; exact List.mem_cons_self⟩
    · obtain ⟨U,ne,m⟩ := ih hit atL
      exact ⟨U,ne,by rw [high]; split; exact m; exact List.mem_cons_of_mem _ m⟩


theorem avoids_band {L : Fin p} {s : Nat} (h : Avoids L (high s c xs))
    (lo : ∀ i : Fin n, r ≤ i.val → i.val < s → Visits xs i → ¬AtPeg c xs i L) :
    Avoids L (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [high,Avoids]
  | cons a xs ih =>
    have miss (i : Fin n) (ge : r ≤ i.val) (lt : i.val < s) (v : Visits xs i) :
        ¬AtPeg (place c a.1 a.2) xs i L :=
      fun w => lo i ge lt ((visits_cons ..).mpr (.inr v)) (atPeg_cons.mpr (.inr w))
    have tail : Avoids L (high s (place c a.1 a.2) xs) := by
      rw [high] at h; split at h; exact h; exact h.step.2
    have good := ih tail miss
    rw [high]; split
    · exact good
    · rename_i ge
      by_cases lt : a.1.val < s
      · have no := lo _ (Nat.le_of_not_gt ge) lt ⟨_,List.mem_cons_self,rfl⟩
        have u : c a.1 ≠ L := fun e => no (atPeg_cons.mpr (.inl e))
        have v : a.2 ≠ L := fun e => no (atPeg_cons.mpr
          (.inr ⟨[],xs,rfl,by simp [place,run,e]⟩))
        exact (Avoids.single u v).append good
      · rw [high,if_neg lt] at h
        exact (Avoids.single h.step.1.1 h.step.1.2).append good

theorem parkedSave {A S : Fin n → Prop} {e : Fin n} {L U : Fin p}
    (leg : LegalPath c (ys++zs))
    (pd : P ≠ D) (clear : ∀ i, run c (ys++zs) i ≠ P ∧ run c (ys++zs) i ≠ D)
    (ge : ∀ i : Fin n, A i → r ≤ i.val) (gs : ∀ i : Fin n, S i → r ≤ i.val)
    (all : ∀ i, S i → Visits zs i)
    (arrive : edge U L ∈ high r c ys) (ne : U ≠ L)
    (mv : Visits ys e) (big : r ≤ e.val) (no : ¬A e)
    (off : Avoids L (high r (run c ys) zs ++ [edge P D])) :
    Saves (1+(count S+1)) (high r c ys ++
      (high r (run c ys) zs ++ [edge P D])) (work A ys) := by
  rw [run_append] at clear
  obtain ⟨W,play,sub⟩ := upperPlay ((legalPath_append ..).mp leg).2 pd clear gs all
  refine ⟨edge U L::W,play.park ne (off.sub sub),?_,?_⟩
  · exact (List.singleton_sublist.mpr arrive).append sub
  · rw [List.length_cons,List.length_append]
    have := gap_high ge c mv big no
    have := sub.length_le
    omega

end Hanoi.Replay
