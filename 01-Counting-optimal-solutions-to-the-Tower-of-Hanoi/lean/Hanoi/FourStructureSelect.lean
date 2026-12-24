module
public import Hanoi.FourStructureLevels

/-! Select a pile within an interval of ranks. The selection bounds
the weights of that pile and permits a replay on three pegs. -/
@[expose] public section
namespace Hanoi.FourStructure

open Grosu IntervalBound Essential

variable {n k : Nat} {P Q Y : Fin 4}

theorem pile_succ (c : Board n 4) (l : Nat) (P : Fin 4) (i : Fin n) :
    pile l c P (i.val+1) = pile l c P i.val + if c i=P then weight l i.val else 0 := by
  simp only [pile,rankSum,pegTerm,dite_eq_left i.isLt]

theorem pile_mono (c : Board n 4) (l : Nat) (P : Fin 4) {i j : Nat} (h : i ≤ j) :
    pile l c P i ≤ pile l c P j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem selection (c : Board n 4) (P : Fin 4) (t r : Nat) (le : t ≤ r) (hi : r ≤ n) :
    ∃ (k : Nat) (f : Fin k → Fin n),
      (∀ i j, i < j → f i < f j) ∧
      (∀ i, t ≤ (f i).val ∧ (f i).val < r ∧ c (f i)=P) ∧
      (∀ l, pile l c P r ≤ pile l c P t + k*2^l) ∧
      (∀ l, tri l ≤ t → ∀ (e : Board n 4) (R : Fin 4), (∀ i, e (f i)=R) →
        pile l e R t + k*2^l ≤ pile l e R r) := by
  induction le with
  | refl =>
    refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,?_⟩ <;> simp
  | @step r ltr ih =>
    let j : Fin n := ⟨r,by omega⟩
    obtain ⟨k,f,ord,src,up,lo⟩ := ih (by omega)
    by_cases hit : c j=P
    · let g : Fin (k+1) → Fin n := Fin.lastCases j f
      have atLast : g (Fin.last k)=j := by simp [g]
      have prev (i : Fin k) : g i.castSucc=f i := by simp [g]
      refine ⟨k+1,g,?_,?_,?_,?_⟩
      · intro i u h
        induction u using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact False.elim (Fin.lt_irrefl _ h)
          | cast i => rw [prev,atLast]; exact (src i).2.1
        | cast u =>
          induction i using Fin.lastCases with
          | last => change k < u.val at h; omega
          | cast i => rw [prev,prev]; exact ord i u h
      · intro i
        induction i using Fin.lastCases with
        | last => rw [atLast]; exact ⟨by dsimp [j]; omega,by dsimp [j]; omega,hit⟩
        | cast i => rw [prev]; exact ⟨(src i).1,Nat.lt_succ_of_lt (src i).2.1,(src i).2.2⟩
      · intro l
        change pile l c P (j.val+1) ≤ _
        rw [pile_succ,ite_eq_left hit,Nat.succ_mul]
        have := up l
        have w : weight l j.val ≤ 2^l := Nat.min_le_left ..
        change pile l c P j.val ≤ _ at this
        omega
      · intro l low e R all
        change _ ≤ pile l e R (j.val+1)
        have := lo l low e R (fun i => by simpa only [prev] using all i.castSucc)
        change _ ≤ pile l e R j.val at this
        rw [pile_succ,ite_eq_left (by simpa only [atLast] using all (Fin.last k)),
            cap_weight l (show tri l ≤ j.val from Nat.le_trans low ltr),Nat.succ_mul]
        omega
    · refine ⟨k,f,ord,fun i =>
        ⟨(src i).1,Nat.lt_succ_of_lt (src i).2.1,(src i).2.2⟩,?_,?_⟩
      · intro l
        change pile l c P (j.val+1) ≤ _
        rw [pile_succ,ite_eq_right hit,Nat.add_zero]
        exact up l
      · intro l low e R all
        exact Nat.le_trans (lo l low e R all) (pile_mono _ _ _ (Nat.le_succ _))

theorem last_visitor (N : Fin n) (c : Board n 4) (P Y : Fin 4) (ms : List (Move n 4)) :
    ∃ t, t ≤ N.val ∧
      (∀ i : Fin n, t ≤ i.val → i < N → c i=P → (i,Y) ∉ ms) ∧
      (t=0 ∨ ∃ T : Fin n, t=T.val+1 ∧ c T=P ∧ (T,Y) ∈ ms) := by
  suffices ∀ r : Nat, r ≤ n → ∃ t, t ≤ r ∧
      (∀ i : Fin n, t ≤ i.val → i.val < r → c i=P → (i,Y) ∉ ms) ∧
      (t=0 ∨ ∃ T : Fin n, t=T.val+1 ∧ c T=P ∧ (T,Y) ∈ ms) from
    this N.val (by omega)
  intro r hr
  induction r with
  | zero => exact ⟨0,by omega,by intro i; omega,.inl rfl⟩
  | succ r ih =>
    let i : Fin n := ⟨r,by omega⟩
    by_cases yes : c i=P ∧ (i,Y) ∈ ms
    · exact ⟨r+1,by omega,by intro j; omega,.inr ⟨i,rfl,yes⟩⟩
    obtain ⟨t,le,no,h⟩ := ih (by omega)
    refine ⟨t,by omega,?_,h⟩
    intro j low hi src mem
    by_cases eq : j=i
    · exact yes (eq ▸ And.intro src mem)
    exact no j low (by have : j.val ≠ r := fun h => eq (Fin.ext h); omega) src mem

theorem away (f : Fin k → Fin n) (c : Board n 4) (ms : List (Move n 4))
    (first : ∀ i, c (f i) ≠ Y) (no : ∀ i, (f i,Y) ∉ ms) :
    Throughout (fun v => ∀ i, v (f i) ≠ Y) c ms := by
  induction ms generalizing c with
  | nil => exact first
  | cons m ms ih =>
    obtain ⟨j,u⟩ := m
    refine ⟨first, ih _ ?_ (fun i mem => no i (List.mem_cons_of_mem _ mem))⟩
    intro i
    by_cases e : f i=j
    · have uy : u ≠ Y := by
        intro h
        exact no i (by simp [e,h])
      simpa [place,e] using uy
    · simpa [place,e] using first i

theorem transfer_cost (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (charge : Fin n → Bool) (sel : ∀ i, charge (f i) = true)
    (pq : P ≠ Q) (py : P ≠ Y) (qy : Q ≠ Y) {c : Board n 4} {xs : List (Move n 4)}
    (leg : LegalPath c xs) (first : ∀ i, c (f i)=P) (last : ∀ i, run c xs (f i)=Q)
    (no : ∀ i, (f i,Y) ∉ xs) :
    2^k ≤ xs.countP (fun m => charge m.1) + 1 := by
  obtain ⟨us,lu,eu,nu,ou⟩ := project_selected_throughout f ord charge sel c xs leg
    (fun v => ∀ i, v i ≠ Y) (away f c xs (fun i => (first i).symm ▸ py) no)
  obtain ⟨vs,lv,ev,nv,_⟩ := Essential.replay (id : Fin k → Fin k) (fun _ _ h => h)
    (· ≠ Y) (omitPeg Y) (fun _ _ => omit_inj) _ us lu ou
  have start : omitPeg Y ∘ (c ∘ f) ∘ id = (fun _ => omitPeg Y P) :=
    funext fun i => congrArg _ (first i)
  have stop : omitPeg Y ∘ (run c xs ∘ f) ∘ id = (fun _ => omitPeg Y Q) :=
    funext fun i => congrArg _ (last i)
  rw [eu,start,stop] at ev
  rw [start] at lv
  have lb := (frame_stewart_exact 3 k (by decide) _ _
    (fun e => pq (omit_inj py qy e))).2 vs lv ev
  rw [frameStewart_recurrence.1] at lb
  omega

end Hanoi.FourStructure
end
