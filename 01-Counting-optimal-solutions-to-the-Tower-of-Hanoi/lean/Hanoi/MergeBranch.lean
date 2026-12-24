module
public import Hanoi.MergeRules

/-! Classify a merge by the first move. The empty merge belongs to the
left class, so a schedule with no remaining letters is counted once. -/
@[expose] public section
namespace Hanoi.Merge

variable {n : Nat}

def Merges (b : Fin n) (y : Fin 4) (c : Board n 4) (u : List (Move b.val 4))
    (v : List (Move (n-b.val) 3)) (xs : List (Move n 4)) :=
  LegalPath c xs ∧ Throughout (avoid b y) c xs ∧
  belowMoves b xs = u ∧ largeMoves b y xs = v

def first (b : Fin n) : List (Move n 4) → Bool
  | [] => true
  | m :: _ => decide (m.1 < b)

def retained (b : Fin n) (c : Board n 4) : List (Move n 4) → Timeline
  | [] => [row (belowBoard b c)]
  | m :: xs => row (belowBoard b c) ::
    if m.1 < b then retained b (after c m) xs else []

variable {b : Fin n} {y : Fin 4} {c : Board n 4}
    {u : List (Move b.val 4)} {v : List (Move (n-b.val) 3)}

theorem take_small (ok : avoid b y c) (m : Move b.val 4)
    (leg : Legal c (small b m)) (xs : List (Move n 4)) :
    (Merges b y c (m::u) v xs ∧ first b xs = true) ↔
      ∃ t, Merges b y (after c (small b m)) u v t ∧ small b m :: t = xs := by
  constructor
  · rintro ⟨⟨l,o,a,d⟩,f⟩
    cases xs with
    | nil => contradiction
    | cons h t =>
      obtain ⟨i,p⟩ := h
      have lt : i.val < b.val := of_decide_eq_true f
      rw [belowMoves,dite_eq_left lt,List.cons.injEq] at a
      rw [largeMoves,dite_eq_left lt] at d
      obtain ⟨rfl,a⟩ := a
      exact ⟨t,⟨l.2,o.2,a,d⟩,rfl⟩
  · rintro ⟨t,⟨l,o,a,d⟩,rfl⟩
    obtain ⟨i,p⟩ := m
    have lt : (belowIndex b i).val < b.val := i.isLt
    refine ⟨⟨⟨leg,l⟩,⟨ok,o⟩,?_,?_⟩,decide_eq_true lt⟩
    · rw [small,belowMoves,dite_eq_left lt,a]; rfl
    · rw [small,largeMoves,dite_eq_left lt,d]

theorem small_nil (xs : List (Move n 4)) (h : Merges b y c [] v xs) (e : first b xs = true) :
    xs = [] ∧ v = [] := by
  cases xs with
  | nil => exact ⟨rfl,h.2.2.2.symm⟩
  | cons m t =>
    obtain ⟨i,p⟩ := m
    have lt : i.val < b.val := of_decide_eq_true e
    have a := h.2.2.1
    rw [belowMoves,dite_eq_left lt] at a
    contradiction

theorem take_big (ok : avoid b y c) (m : Move (n-b.val) 3)
    (xs : List (Move n 4)) :
    (Merges b y c u (m::v) xs ∧ first b xs = false) ↔
      Legal c (big b y m) ∧
      ∃ t, Merges b y (after c (big b y m)) u v t ∧ big b y m :: t = xs := by
  constructor
  · rintro ⟨⟨l,o,a,d⟩,f⟩
    cases xs with
    | nil => contradiction
    | cons h t =>
      obtain ⟨i,p⟩ := h
      have ge : ¬ i.val < b.val := of_decide_eq_false f
      rw [belowMoves,dite_eq_right ge] at a
      rw [largeMoves,dite_eq_right ge,List.cons.injEq] at d
      obtain ⟨rfl,d⟩ := d
      have off : avoid b y (place c i p) := by
        cases t with
        | nil => exact o.2
        | cons _ _ => exact o.2.1
      have ne : p ≠ y := by simpa [place] using off i (Nat.le_of_not_lt ge)
      have eq : big b y (⟨i.val-b.val,by omega⟩,omitPeg y p) = (i,p) := by
        simp only [big,insert_omit _ _ ne,Prod.mk.injEq,and_true]
        exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt ge))
      rw [eq]
      exact ⟨l.1,t,⟨l.2,o.2,a,d⟩,rfl⟩
  · rintro ⟨leg,t,⟨l,o,a,d⟩,rfl⟩
    obtain ⟨i,p⟩ := m
    have ge : ¬ (up b i).val < b.val := by simp [up]
    refine ⟨⟨⟨leg,l⟩,⟨ok,o⟩,?_,?_⟩,decide_eq_false ge⟩
    · rw [big,belowMoves,dite_eq_right ge,a]
    · rw [big,largeMoves,dite_eq_right ge,d,(insert_spec ..).2]
      simp [up]

theorem big_nil (xs : List (Move n 4)) (h : Merges b y c u [] xs)
    (e : first b xs = false) : False := by
  cases xs with
  | nil => contradiction
  | cons m t =>
    obtain ⟨i,p⟩ := m
    have ge : ¬ i.val < b.val := of_decide_eq_false e
    have a := h.2.2.2
    rw [largeMoves,dite_eq_right ge] at a
    contradiction

private theorem current_row (s : Fin 4) (uniform : ∀ j, b ≤ j → c j = s) :
    requirePeg s (row (belowBoard b c)) = row c := by
  funext a
  rw [Bool.eq_iff_iff,requirePeg,Bool.and_eq_true,row,row,
    decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨hs,h⟩ j
    by_cases lt : j.val < b.val
    · exact h ⟨j.val,lt⟩
    · rw [uniform j (Nat.le_of_not_lt lt)]; exact hs
  · intro h
    exact ⟨by rw [← uniform b (Fin.le_refl _)]; exact h _,fun _ => h _⟩

theorem retained_view (b : Fin n) (s : Fin 4) (xs : List (Move n 4)) :
    (retained b (fun _ => s) xs).map (requirePeg s) = halfView b s xs := by
  suffices ∀ c : Board n 4, (∀ j, b ≤ j → c j = s) →
      (retained b c xs).map (requirePeg s) =
        time c (xs.takeWhile fun m => decide (m.1 < b)) from this _ (fun _ _ => rfl)
  induction xs with
  | nil => intro c h; simp [time,retained,current_row s h]
  | cons m ms ih =>
    intro c h
    by_cases lt : m.1 < b
    · have h' : ∀ j, b ≤ j → after c m j = s := by
        intro j hj
        have ne : j ≠ m.1 := by omega
        simp [after,place,ne,h _ hj]
      simp [retained,lt,current_row s h,time]
      exact ih _ h'
    · simp [retained,lt,current_row s h,time]

end Hanoi.Merge
end
