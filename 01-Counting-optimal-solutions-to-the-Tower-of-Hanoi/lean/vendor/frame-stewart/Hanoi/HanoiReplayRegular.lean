module

public import HanoiReplayEvents

@[expose] public section

/-! The mixed estimate with three or more high disks, or two high
disks when the first high move touches the original tower peg. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r t : Nat} {c : Board n 5} {us vs xs ys : List (Move n 5)}
  {a : Move n 5} {P Q I : Fin 5} {B : Fin n → Prop}

structure Stage (c : Board n 5) (us : List (Move n 5)) (a : Move n 5) (vs : List (Move n 5))
    (r : Nat) (B : Fin n → Prop) (P Q I : Fin 5) : Prop extends Mixed c (us++a::vs) r B P Q I where
  highA : r ≤ a.1.val
  prior : high r c us = []
  elig : Eligible B (fun _ => True) c us P I

def Touch (u : Board n 5) (a : Move n 5) (P : Fin 5) := u a.1 = P ∨ a.2 = P

theorem departure {i : Fin n} (init : c i = P) (final : run c xs i ≠ P) :
    ∃ ls D rs, xs = ls++(i,D)::rs ∧ (∀ m ∈ ls, m.1 ≠ i) ∧ run c ls i = P := by
  have seen : Visits xs i := by
    apply Classical.byContradiction
    intro no
    exact final ((run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)).trans init)
  obtain ⟨ls,D,rs,eq,idle⟩ := first_disk_move _ _ seen
  exact ⟨ls,D,rs,eq,idle,(run_stationary _ _ _ idle).trans init⟩

theorem departure_from_visit {i : Fin n} (init : AtPeg c xs i P)
    (final : run c xs i ≠ P) :
    ∃ ls D rs, xs = ls++(i,D)::rs ∧ run c ls i = P := by
  obtain ⟨pre,tail,rfl,e⟩ := init
  rw [run_append] at final
  obtain ⟨ls,D,rs,eq,_,atP⟩ := departure e final
  exact ⟨pre++ls,D,rs,by simp [eq],by rw [run_append,atP]⟩

theorem covers_to_I (leg : LegalPath c xs) (offQ : Avoids Q (word c xs))
    (start : ∀ i, c i ≠ Q) (offI : Avoids I (high r c xs))
    (qi : Q ≠ I) (two : TwoHigh r xs) {d : Fin n} (low : d.val < r)
    (vd : Visits xs d) (endAt : AtPeg c xs d I) : Covers (d.val+1) xs := by
  intro i hi
  by_cases eq : i = d
  · subst i; exact vd
  by_cases onI : c i = I
  · apply Classical.byContradiction
    intro nv
    exact endAt.activation leg (by omega : i < d) vd
      ((run_stationary _ _ _ (fun a ha e => nv ⟨a,ha,e⟩)).trans onI) |> nv
  · exact active_outside leg qi offQ offI two (by omega) (start i) onI

theorem before_two (two : TwoHigh r ys) (xs : List (Move n 5)) : TwoHigh r (xs++ys) := by
  obtain ⟨j,k,gj,gk,ne,vj,vk⟩ := two
  exact ⟨j,k,gj,gk,ne,(visits_append ..).mpr (.inr vj),(visits_append ..).mpr (.inr vk)⟩

theorem cleanSuffix (mix : Mixed c (xs++ys) r B P Q I) :
    LegalPath (run c xs) ys ∧ Avoids Q (word (run c xs) ys) ∧
    (∀ i, run c xs i ≠ Q) ∧ Avoids I (high r (run c xs) ys) := by
  have q := mix.off
  have l := mix.locked
  rw [word_append] at q
  rw [high_append] at l
  exact ⟨((legalPath_append ..).mp mix.legal).2,q.parts.2,
    fun i => off_after q.parts.1 i (mix.off.start (mix.all i)),l.parts.2⟩

theorem clearDeparture {i : Fin n} {D : Fin 5} (t : Nat)
    (mix : Mixed c (xs++(i,D)::ys) r B P Q I) (lo : i.val < r)
    (fromP : run c xs i = P) :
    2^(t+1)*count (Ordinary B (i.val+1)) ≤
      work (Ordinary B i.val) xs + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp mix.legal
  have step : Legal (run c xs) (i,D) := parts.2.1
  simp only [Legal,fromP] at step
  have off := mix.off
  rw [word_append] at off
  have q := off.parts.2
  rw [word] at q
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ordinary_step B i))
  exact clearPrice t parts.1 off.parts.1 _ mix.ne q.step.1.2 step.1
    (fun j hj => mix.tower j (Nat.lt_trans hj.1 lo) hj.2)
    (fun j hj => step.2 j hj.1)

namespace Stage

variable (h : Stage c us a vs r B P Q I)
include h

theorem highSeen (i : Fin n) (ge : r ≤ i.val) : Visits (a::vs) i :=
  ((visits_append ..).mp (h.all i)).resolve_left (high_nil h.prior i ge)

theorem touches (q : Fin n) (low : q.val < r)
    (away : run c us q ≠ I) (ap : run c us q ≠ P) : Touch (run c us) a P := by
  obtain ⟨leg,off,qoff,lock⟩ := cleanSuffix h.toMixed
  have lt : q < a.1 := Nat.lt_of_lt_of_le low h.highA
  have b := leg.1.2 q lt
  have diff : run c us a.1 ≠ a.2 := leg.1.1
  rw [word] at off
  rw [high,if_neg (Nat.not_lt_of_le h.highA)] at lock
  have z : run c us a.1 ≠ Q ∧ a.2 ≠ Q := off.step.1
  have y : run c us a.1 ≠ I ∧ a.2 ≠ I := lock.step.1
  exact (fiveCover z.1 y.1 diff b.1.symm h.out.2.symm z.2.symm (qoff q).symm
    y.2.symm away.symm b.2.symm h.ne h.out.1.symm ap.symm).imp Eq.symm Eq.symm

theorem clearFirst (t : Nat) {q : Fin n} (low : q.val < r)
    (touch : Touch (run c us) a P) :
    2^(t+1)*count (Ordinary B (q.val+1)) ≤ us.length + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp h.legal
  have step : Legal (run c us) a := parts.2.1
  have off := h.off
  rw [word_append] at off
  have z := off.parts.2
  rw [word] at z
  have exist : ∃ D, D ≠ Q ∧ P ≠ D ∧ ∀ i, i < a.1 → run c us i ≠ P ∧ run c us i ≠ D := by
    rcases touch with e | e
    · subst P; exact ⟨_,z.step.1.2,step.1,step.2⟩
    · subst P; exact ⟨_,z.step.1.1,step.1.symm,fun i lt => (step.2 i lt).symm⟩
  obtain ⟨D,dq,pd,clear⟩ := exist
  have pay := clearPrice t parts.1 off.parts.1 (Ordinary B q.val) h.ne dq pd
    (fun i hi => h.tower i (Nat.lt_trans hi.1 low) hi.2)
    (fun i hi => clear i (Nat.lt_of_lt_of_le (Nat.lt_trans hi.1 low) h.highA))
  have fit := Nat.mul_le_mul_left (2^(t+1)) (ordinary_step B q)
  have le := work_le (A := Ordinary B q.val) us
  omega

theorem retained {s : Nat}
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (big : r+2 ≤ n) :
    (∀ i, Retain B (Qualifies c us P I) s i → Visits (a::vs) i) ∧
    ∀ i : Fin n, Retain B (Qualifies c us P I) s i → i.val < r →
      ¬AtPeg (run c us) (a::vs) i I := by
  have avoid (i) (sel : Retain B (Qualifies c us P I) s i) (lo : i.val < r)
      (atI : AtPeg (run c us) (a::vs) i I) := miss i sel.1 lo ⟨sel.2,atI⟩
  refine ⟨?_,avoid⟩
  intro i hi
  by_cases lt : i.val < r
  · obtain ⟨leg,off,init,lock⟩ := cleanSuffix h.toMixed
    exact active_outside leg h.out.2.symm off lock (two_of_all big h.highSeen)
      lt (init i) (fun e => avoid i hi lt ⟨[],_,rfl,e⟩)
  · exact h.highSeen i (Nat.le_of_not_gt lt)

theorem early (t : Nat) {s : Nat} (hs : s ≤ n) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, s ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (ls ds : List (Move n 5)) (split : us = ls++ds)
    (all : Covers s (ds++(a::vs)))
    (pay : 2^(t+1)*count (Ordinary B s) ≤ ls.length + 2^(t+1)*(tri (t+1)+1)) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  obtain ⟨seen,safe⟩ := h.retained miss big
  have upper := upperEarly (s := s) t _ (fun _ sel => sel.1) leg seen h.out.2.symm off lock safe
  have size := retain_size hs h.elig.size h.elig.good
  have lx := h.legal
  rw [split,run_append] at upper
  rw [split] at size
  rw [split,List.append_assoc] at lx ⊢
  apply mixed_line (d := 0) _ _ _ lx hs all (count_le _) size pay
  rw [high_append]
  exact upper.mono (List.sublist_append_right ..)

theorem throughArrival (t : Nat) {q : Fin n} (low : q.val < r) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (onI : run c us q = I) (qual : ¬B q ∨ Qualifies c us P I q) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have visit : AtPeg c us q P := by
    rcases qual with ord | e
    · exact ⟨[],us,rfl,h.tower q low ord⟩
    · exact e.resolve_right (fun ne => ne onI)
  obtain ⟨ls,D,rs,eq,fromP⟩ := departure_from_visit visit
    (show run c us q ≠ P from onI ▸ h.out.1)
  have mix := h.toMixed
  rw [eq,List.append_assoc,List.cons_append] at mix
  have pay := clearDeparture t mix low fromP
  have le := work_le (A := Ordinary B q.val) ls
  refine h.early t (s := q.val+1) (by omega) big miss ls ((q,D)::rs) eq ?_ (by omega)
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix mix
  rw [eq,run_append] at onI
  apply covers_to_I _ _ _ _ h.out.2.symm (before_two (two_of_all big h.highSeen) ((q,D)::rs))
    low ⟨_,List.mem_cons_self,rfl⟩ (AtPeg.front ⟨_,[],by simp,onI⟩ _)
  · exact leg
  · exact off
  · exact start
  · exact lock

theorem throughUnused (t : Nat) {q : Fin n} (low : q.val < r) (big : r+2 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (atI : AtPeg (run c us) (a::vs) q I)
    (away : run c us q ≠ I) (ap : run c us q ≠ P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have pay := h.clearFirst t low (h.touches _ low away ap)
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix h.toMixed
  have two := two_of_all big h.highSeen
  have vq := active_outside leg h.out.2.symm off lock two low (start q) away
  exact h.early t (by omega) big miss us [] (by simp)
    (covers_to_I leg off start lock h.out.2.symm two low vq atI) pay

theorem throughSource (t : Nat) {q : Fin n} (low : q.val < r) (big : r+3 ≤ n)
    (miss : ∀ i : Fin n, q.val+1 ≤ i.val → i.val < r →
      ¬((¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I))
    (atI : AtPeg (run c us) (a::vs) q I) (onP : run c us q = P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have two := two_of_all (show r+2 ≤ n by omega) h.highSeen
  obtain ⟨leg,off,start,lock⟩ := cleanSuffix h.toMixed
  have vq := active_outside leg h.out.2.symm off lock two low (start q)
    (fun e => h.out.1 (e.symm.trans onP))
  obtain ⟨as,D,bs,eq,idle⟩ := first_disk_move _ _ vq
  have fixed : ¬Visits as q := fun ⟨m,hm,e⟩ => idle m hm e
  have fromP : run c (us++as) q = P := by
    rw [run_append,run_stationary _ _ _ idle,onP]
  have mix := h.toMixed
  rw [eq,← List.append_assoc] at mix
  have pay := clearDeparture t mix low fromP
  have pre : Visits (us++as) a.1 := by
    apply (visits_append ..).mpr
    right
    cases as with
    | nil =>
      have e : a = (q,D) := (List.cons.inj eq).1
      have bad := h.highA
      rw [e] at bad; change r ≤ q.val at bad; omega
    | cons b as => exact ⟨b,List.mem_cons_self,congrArg Prod.fst (List.cons.inj eq).1.symm⟩
  have gap := work_gap (A := Ordinary B q.val) pre
    (fun e => Nat.not_lt_of_ge h.highA (Nat.lt_trans e.1 low))
  have size := retain_size (show q.val+1 ≤ n from q.isLt) h.elig.size h.elig.good
  obtain ⟨seen,safe⟩ := h.retained miss (by omega)
  have all := h.highSeen
  rw [eq] at leg off lock atI seen safe all
  have la := ((legalPath_append ..).mp leg).1
  have offP := locked q (Nat.le_succ _) _ _ la fixed
  rw [onP] at offP
  have upper := upperLate (s := q.val+1) t _ (fun _ sel => sel.1) leg seen
    h.out.2.symm h.ne h.out.1.symm off lock safe offP
  have atI' := atI.split.resolve_left (fun old =>
    h.out.1 ((old.start_of_idle fixed).symm.trans onP))
  have none : ¬TwoHigh r as := by
    rw [word_append] at off
    rw [high_append] at lock
    have noP := locked q (Nat.le_of_lt low) _ _ la fixed
    rw [onP] at noP
    rintro ⟨j,k,gj,gk,ne,vj,vk⟩
    exact ne (only_one_high la h.out.2.symm h.ne h.out.1.symm
      (off.parts.1.sub (high_sub ..)) lock.parts.1 noP gj gk vj vk)
  have two' := two_after_single big none all
  obtain ⟨ly,ay,init,highY⟩ := cleanSuffix mix
  rw [← run_append] at atI' upper
  have covered := covers_to_I ly ay init highY h.out.2.symm two' low
    ⟨_,List.mem_cons_self,rfl⟩ atI'
  rw [eq,← List.append_assoc]
  exact mixed_line _ _ _ mix.legal q.isLt covered (count_le _) size (by omega) upper

theorem regular (t : Nat) (big : r+2 ≤ n) (extra : r+3 ≤ n ∨ Touch (run c us) a P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨s,le,miss,choice⟩ := topRank r
    (fun i => (¬B i ∨ Qualifies c us P I i) ∧ AtPeg (run c us) (a::vs) i I)
  rcases choice with rfl | ⟨q,rfl,good,seen⟩
  · have z := count_zero (A := Ordinary B 0) (fun _ hi => Nat.not_lt_zero _ hi.1)
    exact h.early t (Nat.zero_le _) big miss us [] (by simp) (fun _ bad => by omega)
      (by simp [z])
  have lo : q.val < r := le
  by_cases onI : run c us q = I
  · exact h.throughArrival t lo big miss onI good
  by_cases onP : run c us q = P
  · have clear := (((legalPath_append ..).mp h.legal).2.1).2 q
      (show q < a.1 from Nat.lt_of_lt_of_le lo h.highA)
    have huge := extra.resolve_right (fun touch =>
      touch.elim (fun e => clear.1 (onP.trans e.symm)) (fun e => clear.2 (onP.trans e.symm)))
    exact h.throughSource t lo huge miss seen onP
  · exact h.throughUnused t lo big miss seen onI onP

end Stage

end Hanoi.Replay
