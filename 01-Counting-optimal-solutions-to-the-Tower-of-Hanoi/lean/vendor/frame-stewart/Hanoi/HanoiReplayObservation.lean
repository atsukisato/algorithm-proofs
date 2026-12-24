module

public import HanoiReplayLast

@[expose] public section

/-! Reducing a path with at most two high disks to a clearing with
an intermediate observation. -/
namespace Hanoi.Replay
open Essential

variable {n r k t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}

structure Observation (c : Board n 5) (xs ys : List (Move n 5)) (B : Fin n → Prop)
    (P Q I D : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  pd : P ≠ D
  dq : D ≠ Q
  legal : LegalPath c (xs++ys)
  off : Avoids Q (word c (xs++ys))
  tower : ∀ i, ¬B i → c i = P
  extraAway : ∀ i, B i → c i ≠ P
  middle : ∀ i, run c xs i = I ∨ run c xs i = P
  clear : ∀ i, run c (xs++ys) i ≠ P ∧ run c (xs++ys) i ≠ D
  size : count B ≤ 2
  eligible : ∀ i, B i → AtPeg c xs i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c xs j P

def ObservationPrice : Prop :=
  ∀ {n : Nat} {c : Board n 5} {xs ys : List (Move n 5)} {B : Fin n → Prop} {P Q I D : Fin 5},
    Observation c xs ys B P Q I D → ∀ t : Nat,
      Score (2^(t+1)) (word c (xs++ys) ++ [edge P D])
        (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)

namespace Stage
variable (h : Stage c us a vs r B P Q I)
include h

theorem parked (nt : ¬Touch (run c us) a P) (i : Fin n) (lo : i.val < r) :
    run c us i = I ∨ run c us i = P := by
  apply Classical.or_iff_not_imp_left.mpr
  exact fun away => Classical.byContradiction (fun ap => nt (h.touches i lo away ap))

theorem visited (nt : ¬Touch (run c us) a P) {i : Fin n} (hi : B i)
    (qual : Qualifies c us P I i) : AtPeg c us i P := by
  rcases qual with v | off
  · exact v
  · exact ⟨us,[],by simp,(h.parked nt i (h.low i hi)).resolve_left off⟩

theorem observed (nt : ¬Touch (run c us) a P) (i : Fin n) (hi : B i) :
    AtPeg c us i P ∨ ∃ j, B j ∧ i < j ∧ AtPeg c us j P := by
  rcases h.elig.good i hi with q | ⟨j,hj,lt,q⟩
  · exact .inl (h.visited nt hi q)
  · exact .inr ⟨j,hj,lt,h.visited nt hj q⟩

/-- Project below k, omitting at least the first high letter. The next
distinguished edge is the virtual bottom move of the clearing. -/
theorem observe (proof : ObservationPrice) (t : Nat) (nt : ¬Touch (run c us) a P)
    (size : n = k+2) (le : k ≤ r) (lowB : ∀ i : Fin n, B i → i.val < k)
    (ls : List (Move n 5)) (b : Move n 5) (rs : List (Move n 5))
    (split : vs = ls++b::rs) (large : k ≤ b.1.val) (touch : Touch (run c (us++a::ls)) b P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  let S := fun i : Fin n => i.val < k
  let F := (ranks S).get
  have short (i) : (F i).val < k := (members S _).mpr ⟨i,rfl⟩
  have len : (ranks S).length = k := count_lt (by omega)
  have sub : ∀ i, B i → S i := lowB
  have countB := count_focus sub
  have whole : us++a::vs = (us++a::ls)++b::rs := by simp [split]
  have path := h.legal
  have avoid := h.off
  rw [whole] at path avoid ⊢
  rw [word_append,word] at avoid
  have ⟨pre,tail⟩ := (legalPath_append ..).mp path
  obtain ⟨D,pd,dq,e,clear⟩ := endpoint (a := b) (c := run c (us++a::ls))
    ⟨tail.1,trivial⟩ (by rw [word]; exact Avoids.single avoid.parts.2.step.1.1 avoid.parts.2.step.1.2) touch
  have ⟨first,second⟩ := (legalPath_append ..).mp pre
  obtain ⟨as,u⟩ := focusRanks S first
  obtain ⟨bs,v⟩ := focusRanks S second
  have w := u.append v
  have obs : Observation (c ∘ F) as bs (B ∘ F) P Q I D := by
    refine ⟨h.ne,h.out,pd,dq,w.legal,avoid.parts.1.sub w.letters,?_,?_,?_,?_,?_,?_⟩
    · exact fun i no => h.tower _ (Nat.lt_of_lt_of_le (short i) le) no
    · exact fun i hi => h.extraAway (F i) hi
    · intro i
      rw [show run (c ∘ F) as = run c us ∘ F from u.last]
      exact h.parked nt _ (Nat.lt_of_lt_of_le (short i) le)
    · intro i
      rw [show run (c ∘ F) (as++bs) = run c (us++a::ls) ∘ F from w.last]
      exact clear _ (Nat.lt_of_lt_of_le (short i) large)
    · rw [show count (B ∘ F) = count B from countB]; exact h.elig.size
    · intro i hi
      rcases h.observed nt (F i) hi with p | ⟨j,bj,lt,p⟩
      · exact .inl ((u.obs i P).mp p)
      · obtain ⟨d,rfl⟩ := (members S j).mp (sub _ bj)
        refine .inr ⟨d,bj,?_,(u.obs d P).mp p⟩
        have back := order_get _ (ranks_sorted S) d i
        unfold F at lt
        by_cases eq : i = d
        · subst d; omega
        · omega
  have price := proof obs t
  rw [show count (B ∘ F) = count B from countB,
    show (ranks S).length-count B = k-count B by omega] at price
  have gap := work_gap (A := S) (xs := us++a::ls) (i := a.1)
    ((visits_append ..).mpr (.inr ⟨_,List.mem_cons_self,rfl⟩))
    (fun l => Nat.not_lt_of_ge (Nat.le_trans le h.highA) l)
  have small := count_le (B ∘ F)
  rw [show count (B ∘ F) = count B from countB,len] at small
  rw [word_append,word,e]
  apply Score.sub price (w.letters.append (.cons₂ _ (List.nil_sublist _)))
  unfold F
  simp only [List.length_append,List.length_cons,List.length_nil,length_word]
  simp only [List.length_append,List.length_cons] at gap
  have l := w.len
  rw [List.length_append] at l
  have cap : credit t (count B) ≤ 2^(t+1)*count B := Nat.min_le_left ..
  rw [show n-count B = k-count B+1+1 by omega,Nat.mul_add _ (k-count B+1) 1,Nat.mul_one]
  omega

theorem two (proof : ObservationPrice) (t : Nat) (size : n = r+2)
    (nt : ¬Touch (run c us) a P) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  obtain ⟨leg,off,_,lock⟩ := cleanSuffix h.toMixed
  have two := two_of_all (show r+2 ≤ n by omega) h.highSeen
  obtain ⟨ls,b,rs,eq,ge,touch⟩ := touches_later leg h.out.2.symm h.ne h.out.1.symm off lock two
  cases ls with
  | nil =>
    have ea : a = b := (List.cons.inj eq).1
    subst b; exact False.elim (nt touch)
  | cons d ls =>
    have eqs := List.cons.inj eq
    obtain ⟨rfl,split⟩ := eqs
    exact h.observe proof t nt size (Nat.le_refl _) h.low ls b rs split ge
      (by rw [run_append]; exact touch)

/-- If the bottom of the ordinary low tower is still on P at the
first high move, all additional disks are smaller than it. -/
theorem idle_bottom (nt : ¬Touch (run c us) a P) (d : Fin n) (ord : Ordinary B r d)
    (idle : ¬Visits us d) : ∀ i, B i → i < d := by
  have leg := ((legalPath_append ..).mp h.legal).1
  have start := h.tower d ord.1 ord.2
  have bound (j) (bj : B j) (v : AtPeg c us j P) : j < d := by
    apply Nat.lt_of_not_ge
    intro ge
    have ne : j ≠ d := fun e => ord.2 (e ▸ bj)
    obtain ⟨ls,rs,eq,atP⟩ := v
    have fix : ∀ m ∈ ls, m.1 ≠ d := by
      intro m hm e
      exact idle ⟨m,by rw [eq]; exact List.mem_append_left _ hm,e⟩
    rw [eq] at leg
    exact blocked_larger_stays_off c (show d < j by omega) ls
      ((legalPath_append ..).mp leg).1 fix (by rw [start]; exact h.extraAway _ bj)
      (atP.trans start.symm)
  intro i hi
  rcases h.observed nt i hi with u | ⟨j,hj,lt,v⟩
  · exact bound i hi u
  · have := bound j hj v; omega

theorem one_idle (proof : ObservationPrice) (t : Nat) (size : n = r+1)
    (nt : ¬Touch (run c us) a P) (d : Fin n) (ord : Ordinary B r d)
    (last : ∀ i, Ordinary B r i → i ≤ d) (idle : ¬Visits us d) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have below := h.idle_bottom nt d ord idle
  have e : d.val+1 = r := by
    have lo := ord.1
    by_cases lt : d.val+1 < r
    · let i : Fin n := ⟨d.val+1,by omega⟩
      have ne : ¬B i := fun hi => by have := below i hi; simp [i,Fin.lt_def] at this; omega
      have bad := last i ⟨lt,ne⟩
      simp [i,Fin.le_def] at bad; omega
    · omega
  have moved := ((visits_append ..).mp (h.all d)).resolve_left idle
  have ge := h.highA
  have v := ((visits_cons ..).mp moved).resolve_left (fun eq => by omega)
  obtain ⟨ls,D,rs,eq,fix⟩ := first_disk_move d vs v
  refine h.observe proof t nt (k := d.val) (by omega) (by omega) below ls (d,D) rs eq
    (Nat.le_refl _) (.inl ?_)
  have fixed : ∀ m ∈ us++a::ls, m.1 ≠ d := by
    intro m hm ed
    rcases List.mem_append.mp hm with u | u
    · exact idle ⟨m,u,ed⟩
    · rcases List.mem_cons.mp u with rfl | m
      · omega
      · exact fix _ m ed
  exact (run_stationary c d _ fixed).trans (h.tower d ord.1 ord.2)

end Stage

end Hanoi.Replay
