module
public import Hanoi.MergeDomain

/-! Enumerating physically labelled optimal transfers. Distinct paths
can give identical observations, so the list of observed timelines
must retain all multiplicities. -/

@[expose] public section
namespace Hanoi.Merge

variable {n p : Nat}

private theorem reindex {α β γ : Type} [Inhabited α] (xs : List β) (nd : xs.Nodup)
    (f : β → γ) (P : α → Prop) (e : α → β) (g : α → γ)
    (onto : ∀ y, y ∈ xs ↔ ∃ x, P x ∧ e x = y)
    (inj : ∀ x, P x → ∀ y, P y → e x = e y → x = y)
    (value : ∀ x, P x → f (e x) = g x) :
    Lists (xs.map f) P g := by
  classical
  let pick := fun y => if h : y ∈ xs then ((onto y).mp h).choose else default
  have got (y : β) (hy : y ∈ xs) : P (pick y) ∧ e (pick y) = y := by
    simp only [pick,dite_eq_left hy]
    exact ((onto y).mp hy).choose_spec
  have source : Lists (xs.map f) (fun y => y ∈ xs) f :=
    ⟨xs,nd,fun _ => Iff.rfl,List.Perm.refl _⟩
  apply source.image pick
  · intro x
    constructor
    · intro hx
      have mem := (onto _).mpr ⟨x,hx,rfl⟩
      exact ⟨e x,mem,inj _ (got _ mem).1 x hx (got _ mem).2⟩
    · rintro ⟨y,hy,rfl⟩
      exact (got _ hy).1
  · intro a ha b hb eq
    exact (got _ ha).2.symm.trans ((congrArg e eq).trans (got _ hb).2)
  · intro y hy
    simpa only [(got _ hy).2] using value _ (got _ hy).1

private theorem trace_inj (c : Board n p) {xs ys : List (Move n p)}
    (leg : LegalPath c xs) (eq : boardTrace c xs = boardTrace c ys) : xs = ys := by
  induction xs generalizing c ys with
  | nil =>
    cases ys with | nil => rfl | cons _ _ => cases eq
  | cons m xs ih =>
    cases ys with
    | nil => cases eq
    | cons a ys =>
      obtain ⟨i,t⟩ := m
      obtain ⟨j,u⟩ := a
      simp only [boardTrace,List.cons.injEq] at eq
      have hit : place c i t i = place c j u i := Fin.ext (congrFun eq.1 i)
      by_cases same : i = j
      · subst j
        have dest : t = u := by simpa [place] using hit
        subst u
        exact congrArg (List.cons _) (ih _ leg.2 eq.2)
      · exact False.elim (leg.1.1 (by simpa [place,same] using hit.symm))

private def lab (s d : Fin 4) (x : Fin 4) : Fin 4 :=
  ⟨labelPeg s d x,by
    have test : ∀ a b i : Fin 4, labelPeg a b i < 4 := by decide +kernel
    exact test s d x⟩

private theorem lab_inj (s d : Fin 4) (sd : s ≠ d) (i j : Fin 4)
    (eq : lab s d i = lab s d j) : i = j := by
  have test : ∀ a b : Fin 4, a ≠ b → ∀ i j : Fin 4,
      lab a b i = lab a b j → i = j := by decide +kernel
  exact test s d sd i j eq

private def relabel (f : Fin p → Fin p) (m : Move n p) : Move n p := (m.1, f m.2)

private theorem renamed (f : Fin p → Fin p) (inj : ∀ i j, f i = f j → i = j)
    {c : Board n p} {xs : List (Move n p)} (h : LegalPath c xs) :
    LegalPath (f ∘ c) (xs.map (relabel f)) ∧
      run (f ∘ c) (xs.map (relabel f)) = f ∘ run c xs := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl⟩
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    have step : Legal (f ∘ c) (i,f t) :=
      ⟨fun e => h.1.1 (inj _ _ e), fun j hj =>
        ⟨fun e => (h.1.2 j hj).1 (inj _ _ e),fun e => (h.1.2 j hj).2 (inj _ _ e)⟩⟩
    have placeEq : place (f ∘ c) i (f t) = f ∘ place c i t := by
      funext j
      by_cases eq : j = i <;> simp [place,eq]
    obtain ⟨leg,fin⟩ := ih h.2
    rw [← placeEq] at leg fin
    exact ⟨⟨step,leg⟩,fin⟩

private theorem renamed_optimal (f : Fin p → Fin p) (inj : ∀ i j, f i = f j → i = j)
    {s d : Fin p} {xs : List (Move n p)} (h : OptimalTransfer s d xs) :
    OptimalTransfer (f s) (f d) (xs.map (relabel f)) := by
  obtain ⟨leg,fin⟩ := renamed f inj h.1
  rw [h.2.1] at fin
  exact ⟨leg,fin,(List.length_map ..).trans h.2.2⟩

private theorem relabel_time (s d : Fin 4) (c : Board n 4) (xs : List (Move n 4)) :
    time (lab s d ∘ c) (xs.map (relabel (lab s d))) =
      boardRow s d (boardState c) :: (boardTrace c xs).map (boardRow s d) := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    have placeEq : place (lab s d ∘ c) i (lab s d t) = lab s d ∘ place c i t := by
      funext j
      by_cases eq : j = i <;> simp [place,eq]
    rw [List.map_cons,time]
    simp only [relabel,placeEq,ih]
    rfl

theorem trace_lists (hn : 0 < n) (s d : Fin 4) (sd : s ≠ d) :
    Lists (traces n s d) (OptimalTransfer (n := n) s d) (view s) := by
  let obs := fun xs : List (State n) => hasPeg s :: xs.map (boardRow s d)
  let c : Board n 4 := fun _ => 0
  have init : boardRow s d (boardState c) = hasPeg s := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [boardRow,decide_eq_true_eq]
    exact ⟨fun h => h ⟨0,hn⟩,fun h _ => h⟩
  have common : Lists (traces n s d) (OptimalTransfer (n := n) 0 (1 : Fin 4))
      (fun xs => view s (xs.map (relabel (lab s d)))) := by
    apply reindex _ (nodup_paths 4 (FourTable.steps n) (boardState c)) obs _ (boardTrace c)
    · intro ys
      rw [mem_paths,FourTable.steps_spec,finishes_iff_trace c (1 : Fin 4) rfl]
      constructor
      · rintro ⟨len,xs,leg,fin,rfl⟩
        rw [boardTrace_length] at len
        exact ⟨xs,⟨leg,fin,len⟩,rfl⟩
      · rintro ⟨xs,h,rfl⟩
        exact ⟨(boardTrace_length ..).trans h.2.2,xs,h.1,h.2.1,rfl⟩
    · exact fun _ h _ _ => trace_inj c h.1
    · intro xs _
      have eq := relabel_time s d c xs
      rw [init] at eq
      exact eq.symm
  have inj := lab_inj s d sd
  have onto : ∀ i, ∃ j, lab s d j = i := by
    have test : ∀ a b : Fin 4, a ≠ b → ∀ i, ∃ j, lab a b j = i := by decide +kernel
    exact test s d sd
  let inv := fun i => (onto i).choose
  have right (i : Fin 4) : lab s d (inv i) = i := (onto i).choose_spec
  have left (i : Fin 4) : inv (lab s d i) = i := inj _ _ (right _)
  have back (xs : List (Move n 4)) : (xs.map (relabel (lab s d))).map (relabel inv) = xs := by
    rw [List.map_map]
    have eq : relabel (n := n) inv ∘ relabel (lab s d) = id := by
      funext m; simp [relabel,left]
    rw [eq,List.map_id]
  apply common.image (fun xs => xs.map (relabel (lab s d)))
  · intro ys
    constructor
    · intro hy
      have invInj : ∀ i j, inv i = inv j → i = j :=
        fun i j e => (right i).symm.trans ((congrArg (lab s d) e).trans (right j))
      have mapped := renamed_optimal inv invInj hy
      have src : inv s = 0 := left 0
      have dst : inv d = 1 := left 1
      rw [src,dst] at mapped
      refine ⟨_,mapped,?_⟩
      rw [List.map_map]
      have eq : relabel (n := n) (lab s d) ∘ relabel inv = id := by
        funext m; simp [relabel,right]
      rw [eq,List.map_id]
    · rintro ⟨xs,h,rfl⟩
      exact renamed_optimal (lab s d) inj h
  · intro xs _ ys _ eq
    exact (back xs).symm.trans ((congrArg (List.map (relabel inv)) eq).trans (back ys))
  · exact fun _ _ => rfl

end Hanoi.Merge
end
