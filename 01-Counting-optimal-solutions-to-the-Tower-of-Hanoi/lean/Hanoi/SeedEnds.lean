module
public import Hanoi.SeedWalk

/-! Equality of successive totals forces endpoint clipping timeline by
timeline because adding one more endpoint mark never decreases a count. -/

@[expose] public section
namespace Hanoi.SeedProof

private theorem final_board {n : Nat} {x : State n} {ys : List (State n)}
    (h : finishes 4 x ys) : ys = [] ∧ (∀ i, x i = 1) ∨
      ∃ zs, ys = zs ++ [fun _ => 1] := by
  induction ys generalizing x with
  | nil => exact .inl ⟨rfl,h⟩
  | cons y ys ih =>
    rw [finishes] at h
    right
    rcases ih h.2 with ⟨e,t⟩|⟨zs,e⟩
    · subst ys
      have eq : y = fun _ => 1 := funext t
      exact ⟨[], by rw [eq]; rfl⟩
    · exact ⟨y::zs, by rw [e];rfl⟩

theorem trace_ends {n : Nat} (hn : 0 < n) (s d : Nat) {T : Timeline}
    (h : T ∈ traces n s d) : ∃ L, T = hasPeg s :: (L ++ [hasPeg d]) := by
  obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp h
  rcases final_board (mem_paths.mp hy).2 with ⟨_,e⟩|⟨zs,e⟩
  · have bad : 0 = 1 := e ⟨0,hn⟩
    contradiction
  subst ys
  exact ⟨zs.map (boardRow s d),by rw [List.map_append,List.map_singleton,boardRow_const hn];rfl⟩

private theorem add_letter (s i j k c : Nat) :
    ∃ a, cyc s i j k (c+1) = cyc s i j k c ++ [a] ∧ hasPeg s a = true := by
  induction c generalizing i j k with
  | zero =>
    refine ⟨letter s i,rfl,?_⟩
    by_cases h : s ≤ i <;> simp [hasPeg,letter,Nat.min_def,Nat.max_def,h]
  | succ c ih =>
    obtain ⟨a,h,e⟩ := ih j k i
    exact ⟨a, by rw [cyc,h];rfl,e⟩

private theorem right_extend (s i j k c : Nat) (L : Timeline) :
    marks (L ++ [hasPeg s]) (cyc s i j k (c+1)) =
      marks L (cyc s i j k (c+1)) + marks (L ++ [hasPeg s]) (cyc s i j k c) := by
  obtain ⟨a,h,e⟩ := add_letter s i j k c
  rw [h, ← marks_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_append,List.reverse_singleton,List.singleton_append,marks_cons,ite_eq_left e]
  have one := marks_reverse L (cyc s i j k c ++ [a])
  have two := marks_reverse (L ++ [hasPeg s]) (cyc s i j k c)
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at one two
  rw [one,two]

private theorem left_extend (s i j k c : Nat) (L : Timeline) :
    marks (hasPeg s :: L) (cyc s i j k (c+1)).reverse =
      marks L (cyc s i j k (c+1)).reverse + marks (hasPeg s :: L) (cyc s i j k c).reverse := by
  obtain ⟨a,h,e⟩ := add_letter s i j k c
  rw [h,List.reverse_append,List.reverse_singleton,List.singleton_append,marks_cons,ite_eq_left e]

private theorem equal_each {α} {xs : List α} {f g : α → Nat}
    (mono : ∀ x ∈ xs, f x ≤ g x) (eq : total xs f = total xs g) :
    ∀ x ∈ xs, f x = g x := by
  have le (ys : List α) (m : ∀ x ∈ ys, f x ≤ g x) : total ys f ≤ total ys g := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      exact Nat.add_le_add (m y List.mem_cons_self)
        (ih (fun x h => m x (List.mem_cons_of_mem _ h)))
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have tail : ∀ x ∈ ys, f x ≤ g x := fun x h => mono x (List.mem_cons_of_mem _ h)
    have head := mono y List.mem_cons_self
    have t := le _ tail
    rw [total_cons,total_cons] at eq
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · exact ih tail (by omega) x hm

theorem right_zero {n s d a b c : Nat} (hn : 0 < n)
    (eq : observed n s d (cyc d a b s c) = observed n s d (cyc d a b s (c+1)))
    {L : Timeline} (hL : hasPeg s :: (L ++ [hasPeg d]) ∈ traces n s d) :
    marks (hasPeg s :: L) (cyc d a b s (c+1)) = 0 := by
  unfold observed at eq
  have same := equal_each (xs := traces n s d) (by
    intro T hT
    obtain ⟨ys,rfl⟩ := trace_ends hn s d hT
    have step := right_extend d a b s c (hasPeg s :: ys)
    rw [List.cons_append] at step
    rw [step]
    exact Nat.le_add_left _ _) eq _ hL
  have step := right_extend d a b s c (hasPeg s :: L)
  rw [List.cons_append] at step
  omega

theorem left_zero {n s d i j k c : Nat} (hn : 0 < n)
    (eq : observed n s d (cyc s i j k c).reverse = observed n s d (cyc s i j k (c+1)).reverse)
    {L : Timeline} (hL : hasPeg s :: (L ++ [hasPeg d]) ∈ traces n s d) :
    marks (L ++ [hasPeg d]) (cyc s i j k (c+1)).reverse = 0 := by
  unfold observed at eq
  have same := equal_each (xs := traces n s d) (by
    intro T hT
    obtain ⟨ys,rfl⟩ := trace_ends hn s d hT
    rw [left_extend]
    exact Nat.le_add_left _ _) eq _ hL
  have step := left_extend s i j k c (L ++ [hasPeg d])
  omega

end Hanoi.SeedProof
end

