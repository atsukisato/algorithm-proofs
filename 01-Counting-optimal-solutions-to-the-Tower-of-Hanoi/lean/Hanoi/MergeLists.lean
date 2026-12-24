module
public import Hanoi.MergeBranch

/-! The weak insertions enumerate precisely the legal merges, once for
each move list, retaining the correct observation up to the first insertion. -/
@[expose] public section
namespace Hanoi.Merge

variable {n : Nat}

private theorem time_head {b : Nat} (c : Board b 4) (u : List (Move b 4)) :
    row c :: (time c u).tail = time c u := by cases u <;> rfl

private theorem word_cons {b : Nat} (y : Fin 4) (c : Board b 3)
    (m : Move b 3) (v : List (Move b 3)) :
    word y c (m::v) =
      letter y (insertPeg y (thirdPeg (c m.1) m.2)) :: word y (place c m.1 m.2) v := by
  cases m; rfl

theorem merge_lists {b : Fin n} {y : Fin 4} (c : Board n 4) (u : List (Move b.val 4))
    (v : List (Move (n-b.val) 3)) (ok : avoid b y c)
    (hu : LegalPath (belowBoard b c) u) (hv : LegalPath (largeBoard b y c) v) :
    Lists (schedules (time (belowBoard b c) u) (word y (largeBoard b y c) v))
      (Merges b y c u v) (retained b c) := by
  have left :
      Lists ((schedules (time (belowBoard b c) u).tail (word y (largeBoard b y c) v)).map
        (row (belowBoard b c) :: ·))
        (fun xs => Merges b y c u v xs ∧ first b xs = true) (retained b c) := by
    cases eu : u with
    | nil =>
      cases v with
      | nil =>
        refine ⟨[[]], by simp, ?_, List.Perm.refl _⟩
        intro xs
        constructor
        · rintro h
          obtain rfl : xs = [] := List.mem_singleton.mp h
          exact ⟨⟨trivial,ok,rfl,rfl⟩,rfl⟩
        · rintro ⟨h,e⟩
          exact List.mem_singleton.mpr (small_nil xs h e).1
      | cons m v =>
        rw [word_cons]
        change Lists ((schedules [] (_::_)).map _) _ _
        rw [schedules_empty,List.map_nil]
        refine ⟨[],by simp,?_,List.Perm.refl _⟩
        intro xs
        constructor
        · simp
        · rintro ⟨h,e⟩
          exact False.elim (List.cons_ne_nil _ _ (small_nil xs h e).2)
    | cons m u =>
      rw [eu] at hu
      obtain ⟨leg,o,l,r⟩ := small_step ok m hu.1
      have h := merge_lists (after c (small b m)) u v o
        (by rw [l]; exact hu.2) (by rw [r]; exact hv)
      rw [l,r] at h
      rw [time,List.tail_cons]
      refine (h.map (row (belowBoard b c) :: ·)).image (small b m :: ·)
        (take_small ok m leg) ?_ ?_
      · exact fun _ _ _ _ e => (List.cons.inj e).2
      · intro xs _
        have lt : (small b m).1 < b := m.1.isLt
        rw [retained,ite_eq_left lt]
  cases ev : v with
  | nil =>
    rw [ev] at left
    apply left.congr
    · change (schedules _ []).Perm ((schedules _ []).map _)
      simp only [schedules,List.map_cons,List.map_nil,time_head,List.Perm.refl]
    · intro xs
      refine ⟨And.left, fun h => ⟨h,?_⟩⟩
      cases e : first b xs with
      | true => rfl
      | false => exact False.elim (big_nil xs h e)
    · exact fun _ _ => rfl
  | cons m v =>
    rw [ev] at left hv
    let a := atLarge b y c m
    let w := word y (place (largeBoard b y c) m.1 m.2) v
    let t := time (belowBoard b c) u
    let r := row (belowBoard b c)
    have right : Lists (if r a then (schedules t w).map (fun _ => [r]) else [])
        (fun xs => Merges b y c u (m::v) xs ∧ first b xs = false) (retained b c) := by
      obtain ⟨leg,o,l,r'⟩ := big_step ok m hv.1
      split
      · rename_i allow
        have h := merge_lists (after c (big b y m)) u v o
          (by rw [l]; exact hu) (by rw [r']; exact hv.2)
        rw [l,r'] at h
        refine (h.map (fun _ => [r])).image (big b y m :: ·) ?_ ?_ ?_
        · intro xs
          rw [take_big ok m,(and_iff_right (leg.mpr allow))]
        · exact fun _ _ _ _ e => (List.cons.inj e).2
        · intro xs _
          have ge : ¬ (big b y m).1 < b := by simp [big,up,Fin.lt_def]
          rw [retained,ite_eq_right ge]
      · rename_i deny
        refine ⟨[],by simp,?_,List.Perm.refl _⟩
        intro xs
        dsimp only
        rw [take_big ok m]
        exact ⟨fun h => False.elim (List.not_mem_nil h),fun h => False.elim (deny (leg.mp h.1))⟩
    have all := left.append right (fun _ a b => Bool.noConfusion (a.2.symm.trans b.2))
    apply all.congr
    · have p := schedules_head r t.tail a w
      have e : r :: t.tail = t := time_head _ _
      rw [e] at p
      rw [word_cons]
      exact p
    · intro xs
      cases first b xs <;> simp
    · exact fun _ _ => rfl
termination_by u.length + v.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

end Hanoi.Merge
end
