module

public import HanoiReplayTransfer

@[expose] public section

/-! Choosing the lower group and its starting time in a clearing.
The upper group starts after the intermediate observation. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B : Fin n → Prop}

structure Window (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) : Prop extends Observation c xs (ys++zs) B P Q I D where
  top : m.val+1 = n
  pl : P ≠ L
  lq : L ≠ Q
  ld : L ≠ D
  pu : P ≠ U
  lu : L ≠ U
  uq : U ≠ Q
  before : ∀ i, i < m → run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ U
  ends : ∀ i, run c (xs++ys++zs) i = R ∨ run c (xs++ys++zs) i = L
  move : Visits zs m
  reach : AtPeg (run c (xs++ys)) zs m R

theorem Observation.window (h : Observation c xs ys B P Q I D)
    (hm : m.val+1=n) (onP : run c xs m = P) :
    ∃ us vs U R L, ys = us++vs ∧ Window c xs us vs B P Q I D U R L m := by
  have away : run c (xs++ys) m ≠ Q := off_after h.off m (h.away m)
  have endP := (h.clear m).1
  rw [run_append] at endP
  obtain ⟨us,U,vs,eq,_,fromP⟩ := departure onP endP
  subst ys
  let ws := (m,U)::vs
  have orig : run c (xs++us) m = P := by rw [run_append]; exact fromP
  have leg := h.legal
  have off := h.off
  rw [← List.append_assoc] at leg off
  have step : Legal (run c (xs++us)) (m,U) := ((legalPath_append ..).mp leg).2.1
  simp only [Legal,orig] at step
  rw [word_append,word] at off
  have uq : U ≠ Q := off.parts.2.step.1.2
  have target : ∃ R, R ≠ P ∧ R ≠ Q ∧ R ≠ D ∧ (R = U ∨ U = D) ∧
      AtPeg (run c (xs++us)) ws m R := by
    by_cases ud : U = D
    · refine ⟨_,(h.clear m).1,away,(h.clear m).2,.inr ud,?_⟩
      rw [← List.append_assoc,run_append c (xs++us)]
      exact AtPeg.final _ _ _
    · exact ⟨U,step.1.symm,uq,ud,.inl rfl,[(m,U)],vs,rfl,by simp [run,place]⟩
  obtain ⟨R,rp,rq,rd,pos,v⟩ := target
  obtain ⟨L,⟨lp,lq⟩,ld,lr⟩ := thirdOutside P Q D R
  have lu : L ≠ U := by rcases pos with e | e <;> omega
  refine ⟨us,ws,U,R,L,rfl,h,hm,lp.symm,lq,ld,step.1,lu,uq,step.2,?_,⟨_,List.mem_cons_self,rfl⟩,v⟩
  intro i
  rw [List.append_assoc]
  exact fiveCover rp rq lr.symm rd h.ne lp.symm h.pd lq.symm h.dq.symm ld
    (h.clear i).1 (off_after h.off i (h.away i)) (h.clear i).2

def Relevant (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P L : Fin 5) (i : Fin n) : Prop :=
  (¬B i ∧ AtPeg c (xs++ys++zs) i L) ∨
    (AtPeg c xs i P ∧ AtPeg (run c xs) (ys++zs) i L)

structure Route (c : Board n 5) (xs ys zs : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D U R L : Fin 5) (m : Fin n) (r : Nat) : Prop
    extends Window c xs ys zs B P Q I D U R L m where
  bound : r ≤ m.val
  miss : ∀ i : Fin n, r ≤ i.val → i.val < m.val → ¬ Relevant c xs ys zs B P L i
  hit : r = 0 ∨ ∃ i : Fin n, r = i.val+1 ∧ Relevant c xs ys zs B P L i

def ExceptionAt (c : Board n 5) (xs : List (Move n 5)) (B : Fin n → Prop)
    (P : Fin 5) (r : Nat) (e : Fin n) : Prop := r ≤ e.val ∧ B e ∧ ¬AtPeg c xs e P

namespace Route
variable (h : Route c xs ys zs B P Q I D U R L m r)
include h

theorem path : LegalPath c (xs++ys++zs) := by rw [List.append_assoc]; exact h.legal
theorem avoid : Avoids Q (word c (xs++ys++zs)) := by rw [List.append_assoc]; exact h.off
theorem last (i) : run c (xs++ys++zs) i ≠ P ∧ run c (xs++ys++zs) i ≠ D := by
  rw [List.append_assoc]; exact h.clear i

theorem exception {e} (he : ExceptionAt c xs B P r e) :
    ∃ z, B z ∧ e < z ∧ AtPeg c xs z P ∧ run c xs e = I ∧ ∀ i, B i → i = e ∨ i = z := by
  obtain ⟨_,be,no⟩ := he
  obtain ⟨z,bz,lt,v⟩ := (h.eligible _ be).resolve_left no
  exact ⟨z,bz,lt,v,(h.middle e).resolve_right (fun eq => no ⟨_,[],by simp,eq⟩),
    count_exhausted be bz (Fin.ne_of_lt lt) h.size⟩

theorem initial {d : Fin n} (rel : Relevant c xs ys zs B P L d) :
    ∃ us vs, xs = us++vs ∧ run c us d = P ∧
      AtPeg (run c us) (vs++ys++zs) d L ∧ (B d ∨ us = []) := by
  by_cases b : B d
  · obtain ⟨⟨us,vs,eq,v⟩,onL⟩ := rel.resolve_left (fun a => a.1 b)
    rw [eq,run_append] at onL
    exact ⟨us,vs,eq,v,by rw [List.append_assoc]; exact onL.suffix,.inl b⟩
  · refine ⟨[],xs,rfl,h.tower _ b,?_,.inr rfl⟩
    rcases rel with ⟨_,hl⟩ | ⟨_,hl⟩
    · exact hl
    · rw [List.append_assoc]; exact hl.suffix

theorem beforeMiddle {d : Fin n} (rd : r = d.val+1)
    (split : xs++ys = as++bs)
    (idle : B d ∨ ¬Visits as d)
    {e : Fin n} (he : ExceptionAt c xs B P r e) : AtPeg (run c as) bs e I := by
  obtain ⟨z,bz,lt,v,onI,ex⟩ := h.exception he
  have er := he.1
  have nb : ¬B d := by intro bd; have := ex d bd; omega
  have init := h.tower d nb
  have fixed := idle.resolve_left nb
  rcases List.append_eq_append_iff.mp split with ⟨us,eqa,_⟩ | ⟨us,eqx,eqb⟩
  · have still : ¬Visits xs d := by
      rw [eqa,visits_append] at fixed
      exact fun u => fixed (.inl u)
    obtain ⟨ls,rs,eq,atP⟩ := v
    have l := ((legalPath_append ..).mp h.legal).1
    rw [eq] at l still
    have away := blocked_larger_stays_off c (show d < z by omega) ls
      ((legalPath_append ..).mp l).1 (fun a ha eq => still ⟨a,List.mem_append_left _ ha,eq⟩)
      (fun eq => h.extraAway _ bz (eq.trans init))
    exact False.elim (away (atP.trans init.symm))
  · rw [eqx,run_append] at onI
    exact ⟨us,ys,eqb,onI⟩

theorem lowerStart (t : Nat) :
    ∃ as bs, xs++ys = as++bs ∧
      2^(t+1)*count (Ordinary B r) ≤ work (fun i => i.val < r) as +
        2^(t+1)*(tri (t+1)+1) ∧
      Covers r (bs++zs) ∧
      ∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I := by
  have hr := h.bound
  rcases h.hit with r0 | ⟨d,rd,rel⟩
  · have emp : count (Ordinary B r) = 0 := count_zero (fun i h => by have := h.1; omega)
    refine ⟨[],xs++ys,rfl,by simp [emp],fun i lt => by omega,?_⟩
    intro e he
    obtain ⟨_,_,_,_,onI,_⟩ := h.exception he
    exact ⟨xs,ys,rfl,onI⟩
  obtain ⟨us,vs,eq,atP,onL,init⟩ := h.initial rel
  have endP := (h.before d (by omega)).1
  rw [eq,List.append_assoc,run_append] at endP
  obtain ⟨ls,F,rs,eqs,fix,start⟩ := departure atP endP
  let as := us++ls
  let bs := (d,F)::rs
  have split : xs++ys = as++bs := by simp [as,bs,eq,eqs]
  have l := h.path
  have off := h.avoid
  rw [split,List.append_assoc] at l off
  have orig : run c as d = P := by rw [show as = us++ls from rfl,run_append]; exact start
  have lo := beforeDeparture t (B := B) (xs := as) (ys := rs++zs) l off h.ne h.tower orig
  rw [← rd] at lo
  refine ⟨as,bs,split,lo,?_,fun e => h.beforeMiddle (e := e) rd split ?_⟩
  · have seen : AtPeg (run c as) (bs++zs) d L := by
      rw [eqs,List.append_assoc] at onL
      rw [show as = us++ls from rfl,run_append]
      exact onL.split.resolve_left (fun earlier => h.pl
        (atP.symm.trans (earlier.start_of_idle (fun ⟨a,ha,e⟩ => fix a ha e))))
    have vd : Visits (bs++zs) d := ⟨_,List.mem_cons_self,rfl⟩
    have vm : Visits (bs++zs) m := (visits_append ..).mpr (.inr h.move)
    have reach := h.reach
    rw [split,run_append] at reach
    intro i lt
    by_cases e : i = d
    · exact e.symm ▸ vd
    have endAt := h.ends i
    rw [split,List.append_assoc,run_append] at endAt
    have tail := ((legalPath_append ..).mp l).2
    rcases endAt with onR | onL
    · exact reach.suffix.activation tail (by omega) vm onR
    · exact seen.activation tail (by omega) vd onL
  · exact init.imp_right (fun u => by
      rw [show as = us++ls from rfl,u,List.nil_append]
      exact fun ⟨m,hm,e⟩ => fix m hm e)

end Route
end Hanoi.Replay
