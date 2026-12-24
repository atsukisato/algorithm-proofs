module

public import HanoiGrosuCut

@[expose] public section

/-! Edge words of legal Hanoi paths. A replay can reverse individual edges
and change disk ranks, but it must keep the order of the selected letters. -/
namespace Hanoi.Replay
open Essential

variable {n p r m j : Nat}

abbrev Edge (p : Nat) := Fin p × Fin p
abbrev Word (p : Nat) := List (Edge p)

def edge (a b : Fin p) : Edge p := if a < b then (a,b) else (b,a)

theorem edge_symm (a b : Fin p) : edge a b = edge b a := by
  unfold edge
  split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem edge_clear {a b s t x : Fin p} (e : edge a b = edge s t)
    (h : x ≠ a ∧ x ≠ b) : x ≠ s ∧ x ≠ t := by
  unfold edge at e
  split at e <;> split at e <;> simp only [Prod.mk.injEq] at e <;> omega

def word (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs => edge (c a.1) a.2 :: word (place c a.1 a.2) xs

/-- Letters used by disks of rank at least r, with sources read from the
original trajectory. -/
def high (r : Nat) (c : Board n p) : List (Move n p) → Word p
  | [] => []
  | a::xs =>
    let w := high r (place c a.1 a.2) xs
    if a.1.val < r then w else edge (c a.1) a.2 :: w

def Avoids (u : Fin p) (w : Word p) : Prop :=
  ∀ e ∈ w, e.1 ≠ u ∧ e.2 ≠ u

def Plays (j : Nat) (w : Word p) : Prop :=
  ∃ (c : Board j p) (xs : List (Move j p)), LegalPath c xs ∧
    (∀ i, Visits xs i) ∧ word c xs = w

@[simp] theorem length_word (c : Board n p) (xs : List (Move n p)) :
    (word c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,ih]

theorem word_append (c : Board n p) (xs ys : List (Move n p)) :
    word c (xs++ys) = word c xs ++ word (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp [word,run,ih]

theorem visits_cons (x : Move n p) (xs : List (Move n p)) (i : Fin n) :
    Visits (x::xs) i ↔ x.1 = i ∨ Visits xs i := by
  simp [Visits]

theorem visits_append (xs ys : List (Move n p)) (i : Fin n) :
    Visits (xs++ys) i ↔ Visits xs i ∨ Visits ys i := by
  simp only [Visits, List.mem_append, or_and_right, exists_or]

theorem undo (c : Board n p) (a : Move n p) (step : Legal c a) :
    Legal (place c a.1 a.2) (a.1, c a.1) ∧
    place (place c a.1 a.2) a.1 (c a.1) = c := by
  obtain ⟨i,dst⟩ := a
  refine ⟨⟨by simpa [place] using Ne.symm step.1, ?_⟩, ?_⟩
  · intro k hk
    change k < i at hk
    simpa [place,Fin.ne_of_lt hk] using (step.2 k hk).symm
  · funext k
    by_cases h : k=i <;> simp [place,h]

theorem backwards (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∃ ys, LegalPath (run c xs) ys ∧ run (run c xs) ys = c ∧
      word (run c xs) ys = (word c xs).reverse ∧ ∀ i, Visits ys i ↔ Visits xs i := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,rfl,fun _ => Iff.rfl⟩
  | cons a xs ih =>
    obtain ⟨ys,ly,last,letters,seen⟩ := ih _ leg.2
    obtain ⟨back,restore⟩ := undo c a leg.1
    refine ⟨ys ++ [(a.1,c a.1)],(legalPath_append ..).mpr ⟨ly,?_⟩,?_,?_,?_⟩
    · rw [show run c (a::xs) = run (place c a.1 a.2) xs from rfl,last]
      exact ⟨back,trivial⟩
    · simpa only [run_append, run, last] using restore
    · simp only [word_append,run,word,letters,last,List.reverse_cons]
      simp [place,edge_symm (c a.1) a.2]
    · intro i
      rw [visits_append,seen, visits_cons]
      simp [Visits, or_comm]

theorem Plays.reverse {w : Word p} (h : Plays j w) : Plays j w.reverse := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨ys,hy,_,e,v⟩ := backwards c xs hx
  exact ⟨_,ys,hy,fun i => (v i).mpr (all i),e⟩

/-- During a path a stationary small disk locks its peg against every
move of rank at least r. -/
theorem locked (s : Fin n) (lt : s.val ≤ r) (c : Board n p)
    (xs : List (Move n p)) (leg : LegalPath c xs) (fix : ¬ Visits xs s) :
    Avoids (c s) (high r c xs) := by
  induction xs generalizing c with
  | nil => simp [Avoids,high]
  | cons a xs ih =>
    rw [visits_cons] at fix
    have ne : s ≠ a.1 := fun h => fix (.inl h.symm)
    have tail := ih _ leg.2 (fun h => fix (.inr h))
    rw [show place c a.1 a.2 s = c s by simp [place,ne]] at tail
    simp only [high]
    split
    · exact tail
    · intro e he
      rcases List.mem_cons.mp he with rfl | h
      · have ok : c s ≠ c a.1 ∧ c s ≠ a.2 := leg.1.2 s (show s < a.1 by omega)
        unfold edge
        split <;> simp only <;> omega
      · exact tail e h

def stack (c : Board r p) (v : Board m p) : Board (r+m) p :=
  fun i => Fin.addCases (motive := fun _ => Fin p) c v i

@[simp] theorem stack_left (c : Board r p) (v : Board m p) (i : Fin r) :
    stack c v (i.castAdd m) = c i := Fin.addCases_left (motive := fun _ => Fin p) i

@[simp] theorem stack_right (c : Board r p) (v : Board m p) (i : Fin m) :
    stack c v (Fin.natAdd r i) = v i := Fin.addCases_right (motive := fun _ => Fin p) i

def lower (c : Board (r+m) p) : Board r p := fun i => c (i.castAdd m)
def upper (c : Board (r+m) p) : Board m p := fun i => c (Fin.natAdd r i)

theorem stack_lower_upper (c : Board (r+m) p) : stack (lower c) (upper c) = c := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [lower]
  | right i => simp [upper]

theorem place_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    place (stack c v) (i.castAdd m) b = stack (place c i b) v := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    have eq : k.castAdd m = i.castAdd m ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | right k =>
    have ne : Fin.natAdd r k ≠ i.castAdd m := by simp [Fin.ext_iff]; omega
    simp [place,ne]

theorem place_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    place (stack c v) (Fin.natAdd r i) b = stack c (place v i b) := by
  funext k
  induction k using Fin.addCases with
  | right k =>
    have eq : Fin.natAdd r k = Fin.natAdd r i ↔ k = i := by simp [Fin.ext_iff]
    simp [place,eq]
  | left k =>
    have ne : k.castAdd m ≠ Fin.natAdd r i := by simp [Fin.ext_iff]; omega
    simp [place,ne]

theorem legal_left (c : Board r p) (v : Board m p) (i : Fin r) (b : Fin p) :
    Legal (stack c v) (i.castAdd m,b) ↔ Legal c (i,b) := by
  simp only [Legal,stack_left]
  constructor
  · rintro ⟨ne,h⟩
    exact ⟨ne,fun t ht => by simpa using h (t.castAdd m) ht⟩
  · rintro ⟨ne,h⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => simpa [Fin.lt_def] using (h t)
    | right t => simp [Fin.lt_def]; omega

theorem legal_right (c : Board r p) (v : Board m p) (i : Fin m) (b : Fin p) :
    Legal (stack c v) (Fin.natAdd r i,b) ↔
      Legal v (i,b) ∧ ∀ t, c t ≠ v i ∧ c t ≠ b := by
  simp only [Legal,stack_right]
  constructor
  · rintro ⟨ne,h⟩
    refine ⟨⟨ne,fun t ht => ?_⟩,fun t => ?_⟩
    · simpa using h (Fin.natAdd r t) (by simpa [Fin.lt_def] using ht)
    · simpa using h (t.castAdd m) (by simp [Fin.lt_def]; omega)
  · rintro ⟨⟨ne,h⟩,clear⟩
    refine ⟨ne,?_⟩
    intro t
    induction t using Fin.addCases with
    | left t => intro _; simpa using clear t
    | right t => simpa [Fin.lt_def] using h t

theorem project (c : Board r p) (d : Board m p)
    (xs : List (Move (r+m) p)) (leg : LegalPath (stack c d) xs) :
    ∃ ys : List (Move m p), LegalPath d ys ∧ word d ys = high r (stack c d) xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  induction xs generalizing c d with
  | nil => exact ⟨[],trivial,rfl,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨ys,hy,by simp [high,place_left,e],?_⟩
      intro t vi
      rcases (visits_cons ..).mp vi with bad | v
      · simp [Fin.ext_iff] at bad; omega
      · exact h t v
    | right i =>
      rw [place_right,legal_right] at leg
      obtain ⟨ys,hy,e,h⟩ := ih _ _ leg.2
      refine ⟨(i,b)::ys,⟨leg.1.1,hy⟩,by simp [word,high,place_right,e, Nat.not_lt_of_le (Nat.le_add_right r i.val)],?_⟩
      intro t vi
      rw [visits_cons] at vi ⊢
      exact vi.imp (by simp [Fin.ext_iff]) (h t)

/-- Substitute an independent replay for an ordered selection of the large
letters, keeping every low move. The two visit implications make the result
usable on partial paths too. -/
theorem substitute (c : Board r p) (d : Board m p) (xs : List (Move (r+m) p))
    (v : Board j p) (ys : List (Move j p))
    (leg : LegalPath (stack c d) xs) (ly : LegalPath v ys)
    (sub : (word v ys).Sublist (high r (stack c d) xs)) :
    ∃ zs : List (Move (r+j) p), LegalPath (stack c v) zs ∧
      (word (stack c v) zs).Sublist (word (stack c d) xs) ∧
      zs.length + (high r (stack c d) xs).length = xs.length + ys.length ∧
      (∀ i : Fin r, Visits xs (i.castAdd m) → Visits zs (i.castAdd j)) ∧
      (∀ i : Fin j, Visits ys i → Visits zs (Fin.natAdd r i)) := by
  induction xs generalizing c d v ys with
  | nil =>
    have len := sub.length_le
    simp [high] at len
    subst ys
    exact ⟨[],trivial,.refl _,rfl,fun _ h => by simp [Visits] at h,fun _ h => by simp [Visits] at h⟩
  | cons a xs ih =>
    obtain ⟨i,b⟩ := a
    simp only [LegalPath] at leg
    induction i using Fin.addCases with
    | left i =>
      rw [place_left,legal_left] at leg
      simp [high,place_left] at sub
      obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly sub
      refine ⟨(i.castAdd j,b)::zs,?_,?_,?_,?_,?_⟩
      · simpa only [LegalPath,legal_left,place_left] using And.intro leg.1 hz
      · simp only [word,stack_left,place_left]
        exact .cons₂ _ w
      · simp [high,place_left]; omega
      · intro t h
        rw [visits_cons] at h ⊢
        exact h.imp (by simp [Fin.ext_iff]) (lo t)
      · intro t h
        exact (visits_cons ..).mpr (.inr (hi t h))
    | right i =>
      rw [place_right,legal_right] at leg
      have no : ¬ (Fin.natAdd r i).val < r := by simp
      simp only [high,no,if_false,place_right,stack_right] at sub
      have skip (t : Fin r) (h : Visits ((Fin.natAdd r i,b)::xs) (t.castAdd m)) :
          Visits xs (t.castAdd m) := by
        rcases (visits_cons ..).mp h with bad | h
        · simp [Fin.ext_iff] at bad; omega
        · exact h
      rcases List.sublist_cons_iff.mp sub with tail | ⟨rest,eq,tail⟩
      · obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly tail
        refine ⟨zs,hz,?_,?_,fun t h => lo t (skip t h),hi⟩
        · simp only [word,stack_right,place_right]
          exact .cons _ w
        · simp only [high,no,if_false,place_right,List.length_cons]; omega
      · cases ys with
        | nil => simp [word] at eq
        | cons a ys =>
          obtain ⟨k,toPeg⟩ := a
          simp only [word,List.cons.injEq] at eq
          rw [← eq.2] at tail
          obtain ⟨zs,hz,w,len,lo,hi⟩ := ih _ _ _ _ leg.2 ly.2 tail
          refine ⟨(Fin.natAdd r k,toPeg)::zs,?_,?_,?_,?_,?_⟩
          · simp only [LegalPath,legal_right,place_right]
            exact ⟨⟨ly.1,fun t => edge_clear eq.1.symm (leg.1.2 t)⟩,hz⟩
          · simp only [word,stack_right,place_right,eq.1]
            exact .cons₂ _ w
          · simp only [high,no,if_false,place_right,List.length_cons]; omega
          · intro t h
            exact (visits_cons ..).mpr (.inr (lo t (skip t h)))
          · intro t h
            rw [visits_cons] at h ⊢
            exact h.imp (fun e => congrArg (Fin.natAdd r) e) (hi t)


theorem projectUpper (r : Nat) (c : Board (r+m) p)
    (xs : List (Move (r+m) p)) (leg : LegalPath c xs) :
    ∃ ys : List (Move m p), LegalPath (upper c) ys ∧ word (upper c) ys = high r c xs ∧
      ∀ i, Visits xs (Fin.natAdd r i) → Visits ys i := by
  have a := project (lower c) (upper c) xs (by rwa [stack_lower_upper])
  rwa [stack_lower_upper] at a

theorem reinsert (r : Nat) (c : Board (r+m) p) (xs : List (Move (r+m) p))
    (leg : LegalPath c xs) (cover : GrosuCut.Covers r xs)
    {V : Word p} (sub : V.Sublist (high r c xs)) (play : Plays j V) :
    ∃ W : Word p, Plays (r+j) W ∧ W.Sublist (word c xs) ∧
      W.length + (high r c xs).length = xs.length + V.length := by
  obtain ⟨v,ys,ly,all,rfl⟩ := play
  have a := substitute (lower c) (upper c) xs v ys (by rwa [stack_lower_upper]) ly
    (by rwa [stack_lower_upper])
  rw [stack_lower_upper] at a
  obtain ⟨zs,hz,w,len,lo,hi⟩ := a
  refine ⟨_,⟨_,zs,hz,?_,rfl⟩,w,by simpa⟩
  intro i
  induction i using Fin.addCases with
  | left i => exact lo i (cover _ i.isLt)
  | right i => exact hi i (all i)

end Hanoi.Replay
