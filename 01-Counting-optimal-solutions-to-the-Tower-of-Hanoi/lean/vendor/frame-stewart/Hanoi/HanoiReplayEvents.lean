module

public import HanoiReplayLine

@[expose] public section

/-! Events of the high disks. A stationary low disk outside the two
forbidden pegs leaves just one pair of pegs available to the high disks. -/
namespace Hanoi.Replay
open Essential

variable {n r s : Nat} {P Q I : Fin 5} {c : Board n 5}
  {xs ys : List (Move n 5)} {B : Fin n → Prop}

theorem Avoids.parts {p : Nat} {A : Fin p} {U V : Word p} (h : Avoids A (U++V)) :
    Avoids A U ∧ Avoids A V := ⟨h.sub (List.sublist_append_left ..),h.sub (List.sublist_append_right ..)⟩

theorem avoids_pieces (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, i.val < r → ¬AtPeg c xs i I) : Avoids I (word c xs) := by
  induction xs generalizing c with
  | nil => simp [word,Avoids]
  | cons a xs ih =>
    have low (i : Fin n) (hi : i.val < r) : ¬AtPeg (place c a.1 a.2) xs i I :=
      fun v => lo i hi (atPeg_cons.mpr (.inr v))
    rw [word]
    simp only [high] at h
    split at h
    · rename_i lt
      have u : c a.1 ≠ I := fun e => lo _ lt (atPeg_cons.mpr (.inl e))
      have v : a.2 ≠ I := fun e => low _ lt ⟨[],xs,rfl,by simp [place,run,e]⟩
      exact (Avoids.single u v).append (ih h low)
    · have e := h.step
      exact (Avoids.single e.1.1 e.1.2).append (ih e.2 low)

theorem Focus.off {S : Fin n → Prop} {zs : List (Move (ranks S).length 5)}
    (u : Focus S (ranks S).get c xs zs) (h : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Avoids I (word (c ∘ (ranks S).get) zs) := by
  have miss (j) (lt : ((ranks S).get j).val < r) :
      ¬AtPeg (c ∘ (ranks S).get) zs j I :=
    fun v => lo _ ((members S _).mpr ⟨j,rfl⟩) lt ((u.obs j I).mpr v)
  by_cases ex : ∃ i : Fin n, S i ∧ r ≤ i.val
  · obtain ⟨k,_,eq⟩ := rankCut _ _ ex
    exact avoids_pieces (h.sub (u.upper r k (fun i => (eq i).mp)))
      (fun i lt => miss i (Nat.lt_of_not_le (mt (eq i).mpr (Nat.not_le_of_lt lt))))
  · apply avoids_pieces (r := (ranks S).length)
    · rw [high_empty (Nat.le_refl _)]; simp [Avoids]
    · exact fun i _ => miss i (Nat.lt_of_not_le
        (fun le => ex ⟨_,(members S _).mpr ⟨i,rfl⟩,le⟩))

theorem high_nonempty (h : Avoids I (high r c xs)) (i : Fin n) (ge : r ≤ i.val)
    (vi : Visits xs i) : c i ≠ I ∧ high r c xs ≠ [] := by
  refine ⟨?_,fun eq => high_nil eq i ge vi⟩
  induction xs generalizing c with
  | nil => simp [Visits] at vi
  | cons a xs ih =>
    simp only [high] at h
    by_cases e : i = a.1
    · subst i; rw [if_neg (Nat.not_lt_of_le ge)] at h; exact h.step.1.1
    · have tail : Avoids I (high r (place c a.1 a.2) xs) := by
        split at h
        · exact h
        · exact h.step.2
      simpa [place,e] using ih tail (((visits_cons ..).mp vi).resolve_left (Ne.symm e))

theorem only_one_high (leg : LegalPath c xs)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (high r c xs)) (offI : Avoids I (high r c xs))
    (offP : Avoids P (high r c xs))
    {j k : Fin n} (gj : r ≤ j.val) (gk : r ≤ k.val)
    (vj : Visits xs j) (vk : Visits xs k) : j = k := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (high_nonempty offQ j gj vj).2
  have eq := offQ _ he
  have ei := offI _ he
  have ep := offP _ he
  have lt := proper _ _ leg _ ((high_sub _ _ _).subset he)
  have cover {a} (aq : a ≠ Q) (ai : a ≠ I) (ap : a ≠ P) : a = e.1 ∨ a = e.2 :=
    fiveCover eq.1 ei.1 (Fin.ne_of_lt lt) ep.1 qi eq.2.symm pq.symm ei.2.symm pi.symm ep.2 aq ai ap
  have one : OneEdge e.1 e.2 (high r c xs) := by
    rintro ⟨a,b⟩ h
    have ab : a < b := proper _ _ leg _ ((high_sub _ _ _).subset h)
    have ha : a = e.1 ∨ a = e.2 := cover (offQ _ h).1 (offI _ h).1 (offP _ h).1
    have hb : b = e.1 ∨ b = e.2 := cover (offQ _ h).2 (offI _ h).2 (offP _ h).2
    unfold edge; rw [if_pos lt]; congr 1 <;> omega
  by_cases a : j < k
  · exact False.elim (one.blocks leg gj a (one.starts gj vj) vk)
  by_cases b : k < j
  · exact False.elim (one.blocks leg gk b (one.starts gk vk) vj)
  omega

def TwoHigh (r : Nat) (xs : List (Move n 5)) : Prop :=
  ∃ j k : Fin n, r ≤ j.val ∧ r ≤ k.val ∧ j ≠ k ∧ Visits xs j ∧ Visits xs k

theorem active_outside (leg : LegalPath c xs) (qi : Q ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs)
    {i : Fin n} (low : i.val < r) (iq : c i ≠ Q) (ii : c i ≠ I) : Visits xs i := by
  apply Classical.byContradiction
  intro fixed
  obtain ⟨j,k,gj,gk,ne,vj,vk⟩ := two
  exact ne (only_one_high leg qi iq ii (offQ.sub (high_sub ..)) offI
    (locked i (Nat.le_of_lt low) c xs leg fixed) gj gk vj vk)

theorem two_of_all (big : r+2 ≤ n) (all : ∀ i : Fin n, r ≤ i.val → Visits xs i) :
    TwoHigh r xs :=
  ⟨⟨r,by omega⟩,⟨r+1,by omega⟩,Nat.le_refl _,by simp,by simp,all _ (Nat.le_refl _),all _ (by simp)⟩

theorem two_after_single (big : r+3 ≤ n) (none : ¬ TwoHigh r xs)
    (all : ∀ i : Fin n, r ≤ i.val → Visits (xs++ys) i) : TwoHigh r ys := by
  let a : Fin n := ⟨r,by omega⟩
  let b : Fin n := ⟨r+1,by omega⟩
  let d : Fin n := ⟨r+2,by omega⟩
  have ra : r ≤ a.val := Nat.le_refl _
  have rb : r ≤ b.val := by simp [b]
  have rd : r ≤ d.val := by simp [d]
  have ab : a ≠ b := by simp [a,b]
  have ad : a ≠ d := by simp [a,d]
  have bd : b ≠ d := by simp [b,d]
  have va := (visits_append ..).mp (all a ra)
  have vb := (visits_append ..).mp (all b rb)
  have vd := (visits_append ..).mp (all d rd)
  by_cases first : Visits xs a
  · exact ⟨b,d,rb,rd,bd,vb.resolve_left (fun h => none ⟨a,b,ra,rb,ab,first,h⟩),
      vd.resolve_left (fun h => none ⟨a,d,ra,rd,ad,first,h⟩)⟩
  by_cases second : Visits xs b
  · exact ⟨a,d,ra,rd,ad,va.resolve_left first,
      vd.resolve_left (fun h => none ⟨b,d,rb,rd,bd,second,h⟩)⟩
  exact ⟨a,b,ra,rb,ab,va.resolve_left first,vb.resolve_left second⟩

theorem last_step {p : Nat} {xs : List (Move n p)} (ne : xs ≠ []) :
    ∃ as a, xs = as ++ [a] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : xs = []
    · exact ⟨[],a,by simp [e]⟩
    · obtain ⟨as,b,eq⟩ := ih e
      exact ⟨a::as,b,by simp [eq]⟩

theorem firstAfterPair (t : Nat) (leg : LegalPath c (xs ++ ys))
    (all : ∀ i, Visits (xs++ys) i)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (word c (xs++ys))) (offI : Avoids I (word c (xs++ys)))
    (offP : Avoids P (word c xs)) :
    Score (2^(t+1)) (word (run c xs) ys) (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  by_cases nil : xs = []
  · subst xs
    have price := threeOnFive t ⟨c,ys,leg,all,rfl⟩ qi offQ offI
    exact price.weaken (by omega)
  obtain ⟨pre,a,rfl⟩ := last_step nil
  rw [word_append] at offQ offI
  have one (i : Fin n) (v : Visits (pre++[a]) i) : i = a.1 :=
    only_one_high ((legalPath_append ..).mp leg).1 qi pq pi
      (r := 0) (by rw [high_zero]; exact offQ.parts.1) (by rw [high_zero]; exact offI.parts.1)
      (by rw [high_zero]; exact offP) (Nat.zero_le _) (Nat.zero_le _) v
      ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
  have sub : (edge (run c pre a.1) a.2 :: word (run c (pre++[a])) ys).Sublist
      (word c (pre++[a]) ++ word (run c (pre++[a])) ys) := by
    rw [word_append,List.append_assoc]
    exact List.sublist_append_right ..
  apply firstOnFive (e := edge (run c pre a.1) a.2) t _ qi (offQ.sub sub) (offI.sub sub)
  rw [List.append_assoc] at leg
  refine ⟨run c pre,a::ys,((legalPath_append ..).mp leg).2,?_,?_⟩
  · intro i
    exact (visits_cons ..).mpr (((visits_append ..).mp (all i)).imp (fun v => (one i v).symm) id)
  · rw [word,run_append]; rfl

/-- The high projection can include an initial segment using just two
pegs. Charge one unavailable letter, regardless of the segment length. -/
theorem upperLate (t : Nat) (S : Fin n → Prop) (above : ∀ i : Fin n, S i → s ≤ i.val)
    (leg : LegalPath c (xs++ys)) (seen : ∀ i, S i → Visits (xs++ys) i)
    (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I) (offQ : Avoids Q (word c (xs++ys)))
    (offI : Avoids I (high r c (xs++ys)))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c (xs++ys) i I)
    (offP : Avoids P (high s c xs)) :
    Score (2^(t+1)) (high s (run c xs) ys) (2*2^(t+1)*count S) (2^(t+1)*(t+4)+1) := by
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  obtain ⟨as,a⟩ := focusRanks S lx
  obtain ⟨bs,b⟩ := focusRanks S ly
  have h := a.append b
  have all i := h.hit i (seen _ ((members _ _).mpr ⟨i,rfl⟩))
  have only := a.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at only
  have price := firstAfterPair t h.legal all qi pq pi (offQ.sub h.letters) (h.off offI lo)
    (offP.sub only)
  rw [a.last] at price
  have inc := b.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at inc
  exact price.mono inc

theorem upperEarly (t : Nat) (S : Fin n → Prop) (above : ∀ i : Fin n, S i → s ≤ i.val)
    (leg : LegalPath c xs) (seen : ∀ i, S i → Visits xs i)
    (qi : Q ≠ I) (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs))
    (lo : ∀ i : Fin n, S i → i.val < r → ¬AtPeg c xs i I) :
    Score (2^(t+1)) (high s c xs) (2*2^(t+1)*count S) (2^(t+1)*(t+4)+0) := by
  obtain ⟨as,h⟩ := focusRanks S leg
  have all i := h.hit i (seen _ ((members _ _).mpr ⟨i,rfl⟩))
  have inc := h.upper s 0 (fun i _ => above _ ((members _ _).mpr ⟨i,rfl⟩))
  rw [high_zero] at inc
  exact (threeOnFive t ⟨_,_,h.legal,all,rfl⟩ qi (offQ.sub h.letters) (h.off offI lo)).mono inc

end Hanoi.Replay
