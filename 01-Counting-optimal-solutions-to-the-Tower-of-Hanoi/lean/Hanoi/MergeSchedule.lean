module
public import Hanoi.MergeDomain

/-! A schedule can be read from the left. At the current time one either
takes a small move or places the first allowed large move. -/
@[expose] public section
namespace Hanoi.Merge

private theorem distribute {α β : Type} (xs : List α) (f g : α → List β) :
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    apply (ih.append_left _).trans
    rw [← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _

private theorem schedule_split (r : MarkRow) (t : Timeline) (w : MarkWord) :
    ∃ rem : List Timeline, (∀ x ∈ rem, x = [r]) ∧
      (schedules (r::t) w).Perm ((schedules t w).map (r :: ·) ++ rem) ∧
      (∀ a : MarkLetter, w.head? = some a →
        rem = if r a then (schedules (r :: t) w.tail).map (fun _ => [r]) else []) := by
  induction w with
  | nil => exact ⟨[],by simp,by simp [schedules],by simp⟩
  | cons a w ih =>
    obtain ⟨rem,eq,p,_⟩ := ih
    let f := fun x : Timeline => (atMark a x.tail).map (r :: ·)
    let g := fun _ : Timeline => if r a then [[r]] else []
    let ts := schedules (r :: t) w
    have all (x) (h : x ∈ ts) : (atMark a x).Perm (f x ++ g x) := by
      rcases List.mem_append.mp (p.mem_iff.mp h) with h|h
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact List.perm_append_comm
      · rw [eq x h]
        exact List.perm_append_comm
    have lift (l : List Timeline) (h : ∀ x ∈ l, (atMark a x).Perm (f x ++ g x)) :
        (l.flatMap (atMark a)).Perm (l.flatMap fun x => f x ++ g x) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        rw [List.flatMap_cons,List.flatMap_cons]
        exact (h _ List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    have left : (ts.flatMap f).Perm ((schedules t (a::w)).map (r :: ·)) := by
      apply (p.flatMap_right f).trans
      have e : rem.flatMap f = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hy
        rw [eq x hx] at hy
        simp [f,atMark] at hy
      rw [List.flatMap_append,e,List.append_nil,List.flatMap_map,schedules,List.map_flatMap]
      exact List.Perm.refl _
    have right : ts.flatMap g = if r a then ts.map (fun _ => [r]) else [] := by
      have map (l : List Timeline) :
          l.flatMap (fun _ => [[r]]) = l.map (fun _ => [r]) := by
        induction l <;> simp [*]
      cases h : r a <;> simp [g,h,map]
    refine ⟨ts.flatMap g,?_,?_,?_⟩
    · rw [right]
      split <;> simp
    · exact (lift ts all).trans ((distribute ts f g).trans (left.append_right _))
    · intro b h
      obtain rfl : a = b := by simpa using h
      exact right

theorem schedules_head (r : MarkRow) (t : Timeline) (a : MarkLetter) (w : MarkWord) :
    (schedules (r::t) (a::w)).Perm
      ((schedules t (a::w)).map (r :: ·) ++
        if r a then (schedules (r :: t) w).map (fun _ => [r]) else []) := by
  obtain ⟨rem,_,p,h⟩ := schedule_split r t (a::w)
  rw [h a rfl] at p
  exact p

theorem schedules_empty (a : MarkLetter) (w : MarkWord) : schedules [] (a :: w) = [] := by
  induction w generalizing a with
  | nil => simp [schedules,atMark]
  | cons b w ih => rw [schedules,ih]; rfl

end Hanoi.Merge
end
