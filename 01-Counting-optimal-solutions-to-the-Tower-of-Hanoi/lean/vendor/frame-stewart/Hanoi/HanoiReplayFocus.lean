module

public import HanoiReplayRecover

@[expose] public section

/-! Focusing on selected ranks, including a distinguished observation
just before a selected move. -/
namespace Hanoi.Replay
open Essential

variable {n p k : Nat} {c : Board n p} {xs ys : List (Move n p)}
  {f : Fin k → Fin n} {S : Fin n → Prop}

theorem work_split {A B : Fin n → Prop}
    (apart : ∀ i, A i → B i → False) (all : ∀ i, Visits xs i → A i ∨ B i) :
    work A xs + work B xs = xs.length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (fun i v => all i ((visits_cons ..).mpr (.inr v)))
    have some := all a.1 ⟨a,List.mem_cons_self,rfl⟩
    have no := apart a.1
    by_cases u : A a.1 <;> by_cases v : B a.1 <;>
      simp [work,List.countP_cons,u,v] at h no some ⊢ <;> omega

theorem count_focus {A B : Fin n → Prop} (inside : ∀ i, B i → A i) :
    count (B ∘ (ranks A).get) = count B := by
  classical
  have map : (List.finRange (ranks A).length).map (ranks A).get = ranks A := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  have eq : ((ranks A).filter (fun i => decide (B i))) = ranks B := by
    unfold ranks
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases b : B i
    · simp [b,inside _ b]
    · simp [b]
  have e := congrArg List.length eq
  rw [← map,List.filter_map,List.length_map] at e
  simpa [count,ranks,Function.comp_def] using! e

theorem members (A : Fin n → Prop) (i : Fin n) :
    A i ↔ ∃ j, (ranks A).get j = i := mem_ranks.symm.trans List.mem_iff_get

theorem firstHigh (r : Nat) (xs : List (Move n p)) (hit : ∃ i : Fin n, r ≤ i.val ∧ Visits xs i) :
    ∃ us a vs, xs = us++a::vs ∧ r ≤ a.1.val ∧
      ∀ i : Fin n, r ≤ i.val → ¬Visits us i := by
  induction xs with
  | nil => simp [Visits] at hit
  | cons a xs ih =>
    by_cases hi : r ≤ a.1.val
    · exact ⟨[],a,xs,rfl,hi,by simp [Visits]⟩
    obtain ⟨i,ge,vi⟩ := hit
    have v := ((visits_cons ..).mp vi).resolve_left (fun eq => hi (eq.symm ▸ ge))
    obtain ⟨us,b,vs,eq,gb,off⟩ := ih ⟨_,ge,v⟩
    refine ⟨a::us,b,vs,by simp [eq],gb,?_⟩
    intro j hj see
    have e := ((visits_cons ..).mp see).resolve_right (off j hj)
    exact hi (e.symm ▸ hj)

theorem high_nil {r : Nat} (none : high r c xs = []) (i : Fin n) (ge : r ≤ i.val) :
    ¬Visits xs i := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    simp only [high] at none
    split at none
    · intro v
      have eq := ((visits_cons ..).mp v).resolve_right (ih none)
      omega
    · contradiction

structure Focus (S : Fin n → Prop) (f : Fin k → Fin n) (c : Board n p)
    (xs : List (Move n p)) (zs : List (Move k p)) : Prop where
  legal : LegalPath (c ∘ f) zs
  last : run (c ∘ f) zs = run c xs ∘ f
  letters : (word (c ∘ f) zs).Sublist (word c xs)
  hit : ∀ i, Visits xs (f i) → Visits zs i
  obs : ∀ i A, AtPeg c xs (f i) A ↔ AtPeg (c ∘ f) zs i A
  len : zs.length = work S xs
  upper : ∀ r s, (∀ i : Fin k, s ≤ i.val → r ≤ (f i).val) →
        (high s (c ∘ f) zs).Sublist (high r c xs)

theorem focus (ord : ∀ i j, i < j → f i < f j) (mem : ∀ i, S i ↔ ∃ j, f j = i)
    (leg : LegalPath c xs) : ∃ zs, Focus S f c xs zs := by
  obtain ⟨zs,lz,last,w,v,_,obs,pay,hi⟩ := select_full f ord c xs leg
  exact ⟨zs,lz,last,w,v,obs,pay S mem,hi⟩

theorem focusRanks (S : Fin n → Prop) (leg : LegalPath c xs) :
    ∃ zs, Focus S (ranks S).get c xs zs :=
  focus (order_get _ (ranks_sorted S)) (members S) leg

variable {us vs : List (Move k p)}

theorem Focus.append (u : Focus S f c xs us) (v : Focus S f (run c xs) ys vs) :
    Focus S f c (xs++ys) (us++vs) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (legalPath_append ..).mpr ⟨u.legal,by rw [u.last]; exact v.legal⟩
  · rw [run_append,run_append,u.last,v.last]
  · rw [word_append,word_append,u.last]
    exact u.letters.append v.letters
  · intro i seen
    rw [visits_append] at seen ⊢
    exact seen.imp (u.hit _) (v.hit _)
  · intro i A
    constructor
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mp a).front _
      · apply AtPeg.suffix
        rw [u.last]; exact (v.obs i A).mp b
    · intro seen
      rcases seen.split with a | b
      · exact ((u.obs i A).mpr a).front _
      · rw [u.last] at b
        exact ((v.obs i A).mpr b).suffix
  · rw [List.length_append,work_append,u.len,v.len]
  · intro r s h
    rw [high_append,high_append,u.last]
    exact (u.upper r s h).append (v.upper r s h)

theorem focus_step {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c [a]) (keep : S a.1) :
    ∃ b, f b.1 = a.1 ∧ Focus S f c [a] [b] := by
  classical
  obtain ⟨bs,h⟩ := focus ord mem leg
  have len := h.len
  simp [work,List.countP_cons,keep] at len
  obtain ⟨i,hi⟩ := (mem _).mp keep
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp len
  have hit := h.hit i ⟨a,List.mem_cons_self,hi.symm⟩
  have eq : b.1 = i := by simpa [Visits] using hit
  exact ⟨b,by rw [eq,hi],h⟩

theorem focusAt {a : Move n p} (ord : ∀ i j, i < j → f i < f j)
    (mem : ∀ i, S i ↔ ∃ j, f j = i) (leg : LegalPath c (xs++a::ys)) (keep : S a.1) :
    ∃ us b vs, f b.1 = a.1 ∧ Focus S f c xs us ∧
      Focus S f c (xs++a::ys) (us++b::vs) := by
  have ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  obtain ⟨us,u⟩ := focus ord mem lx
  obtain ⟨b,eq,step⟩ := focus_step (a := a) (c := run c xs) ord mem ⟨lr.1,trivial⟩ keep
  obtain ⟨vs,v⟩ := focus ord mem lr.2
  exact ⟨us,b,vs,eq,u,u.append (step.append v)⟩

theorem rankCut (S : Fin n → Prop) (r : Nat)
    (ex : ∃ i : Fin n, S i ∧ r ≤ i.val) :
    ∃ s, s < (ranks S).length ∧ ∀ i : Fin (ranks S).length,
      s ≤ i.val ↔ r ≤ ((ranks S).get i).val := by
  obtain ⟨j,hj,ge⟩ := ex
  obtain ⟨k,rfl⟩ := (members S j).mp hj
  have pos : ∃ t, ∃ i : Fin (ranks S).length, t = i.val ∧ r ≤ ((ranks S).get i).val :=
    ⟨_,k,rfl,ge⟩
  obtain ⟨_,⟨i,rfl,h⟩,least⟩ := least_witness pos
  refine ⟨_,i.isLt,fun a => ⟨?_,fun ha => least _ ⟨a,rfl,ha⟩⟩⟩
  intro le
  by_cases same : i = a
  · subst a; exact h
  have e := order_get _ (ranks_sorted S) i a (by omega)
  omega

end Hanoi.Replay
