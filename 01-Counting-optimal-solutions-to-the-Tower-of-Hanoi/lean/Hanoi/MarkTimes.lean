module

/-!
# Weakly ordered marks on a sequence of configurations

Every instant, including the initial one, contributes a row of allowed
letters. Reading the word from the right, choose a matching instant and
retain the prefix *including* that instant. The list of retained prefixes
has multiplicities, one entry per choice of all times.
-/

@[expose] public section
namespace Hanoi

abbrev MarkLetter := Nat × Nat
abbrev MarkWord := List MarkLetter
abbrev MarkRow := MarkLetter → Bool
abbrev Timeline := List MarkRow

def hasPeg (p : Nat) (a : MarkLetter) : Bool := a.1 == p || a.2 == p

/-- One nonempty prefix for each possible time for a single mark. -/
def atMark (a : MarkLetter) : Timeline → List Timeline
  | [] => []
  | x :: xs => (if x a then [[x]] else []) ++ (atMark a xs).map (x :: ·)

/-- The first insertion is at the end of the retained prefix.
For no insertions keep the entire timeline. -/
def schedules (L : Timeline) : MarkWord → List Timeline
  | [] => [L]
  | a :: w => (schedules L w).flatMap (atMark a)

def marks (L : Timeline) (w : MarkWord) := (schedules L w).length

def splitsOf : MarkWord → List (MarkWord × MarkWord)
  | [] => [([],[])]
  | a :: w => ([],a::w) :: (splitsOf w).map (fun p => (a::p.1,p.2))

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem total_nil {α} (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons {α} (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f = f x + total xs f := rfl

theorem total_congr {α} (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g := by rw [funext h]

theorem total_append {α} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total]

theorem total_map {α β} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by simp [total, Function.comp_def]

theorem total_bind {α β} (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, total_append, ih, total_cons]

theorem total_add {α} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp only [total_cons, total_nil, *] <;> omega

@[simp] theorem total_zero {α} (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem total_comm {α β} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [total_nil, total_zero]
  | cons a xs ih => simp only [total_cons, ih, total_add]

theorem total_mul {α} (xs : List α) (f : α → Nat) (n : Nat) :
    total xs (fun x => f x * n) = total xs f * n := by
  induction xs <;> simp_all [Nat.add_mul]

theorem mul_total {α} (xs : List α) (f : α → Nat) (n : Nat) :
    total xs (fun x => n * f x) = n * total xs f := by
  induction xs <;> simp_all [Nat.mul_add]

theorem total_perm {α} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons, ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem from_end {α} {P : List α → Prop} (base : P [])
    (step : ∀ l a, P l → P (l ++ [a])) (w : List α) : P w := by
  suffices ∀ l : List α, P l.reverse from by simpa using this w.reverse
  intro l
  induction l with
  | nil => exact base
  | cons a l ih => rw [List.reverse_cons]; exact step _ _ ih

theorem schedules_append (L : Timeline) (u v : MarkWord) :
    schedules L (u ++ v) = (schedules L v).flatMap (fun t => schedules t u) := by
  induction u with
  | nil => simp [schedules]
  | cons a u ih => rw [List.cons_append, schedules, ih, List.flatMap_assoc]; rfl

theorem marks_append_word (L : Timeline) (u v : MarkWord) :
    marks L (u ++ v) = total (schedules L v) (fun t => marks t u) := by
  simp only [marks, schedules_append, List.length_flatMap, total]

@[simp] theorem marks_empty (L : Timeline) : marks L [] = 1 := rfl

theorem marks_last (L : Timeline) (w : MarkWord) (a : MarkLetter) :
    marks L (w ++ [a]) = total (atMark a L) (fun t => marks t w) := by
  simp [marks_append_word, schedules]

private theorem atMark_append (a : MarkLetter) (L R : Timeline) :
    atMark a (L ++ R) = atMark a L ++ (atMark a R).map (L ++ ·) := by
  induction L with
  | nil => simp [atMark]
  | cons x xs ih =>
    simp [atMark, ih, List.map_append, Function.comp_def]

private theorem splits_snoc (w : MarkWord) (a : MarkLetter) :
    splitsOf (w ++ [a]) =
      (splitsOf w).map (fun p => (p.1,p.2 ++ [a])) ++ [(w ++ [a],[])] := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [splitsOf, ih, Function.comp_def]

/-- A weak sequence has a unique cut between two disjoint time intervals. -/
theorem marks_append (L R : Timeline) (w : MarkWord) :
    marks (L ++ R) w = total (splitsOf w) (fun p => marks L p.1 * marks R p.2) := by
  induction w using from_end generalizing R with
  | base => simp [splitsOf]
  | step w a ih =>
    rw [marks_last, atMark_append, total_append, total_map, splits_snoc, total_append,
      total_map, total_cons, total_nil, marks_empty, Nat.mul_one, Nat.add_zero, marks_last,
      Nat.add_comm]
    apply congrArg (· + _)
    simp only [ih, marks_last]
    rw [total_comm]
    apply total_congr
    intro p
    rw [mul_total]

private theorem marks_single (x : MarkRow) (w : MarkWord) :
    marks [x] w = if w.all x then 1 else 0 := by
  induction w using from_end with
  | base => rfl
  | step u a ih =>
    rw [marks_last, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
    cases h : x a <;> simp [atMark, h, ih] <;> rw [Bool.and_true]

private theorem reverse_cuts (w : MarkWord) :
    splitsOf w.reverse = ((splitsOf w).map (fun p => (p.2.reverse,p.1.reverse))).reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, splits_snoc, ih]
    simp [splitsOf, List.map_reverse, Function.comp_def]

theorem marks_reverse (L : Timeline) (w : MarkWord) :
    marks L.reverse w.reverse = marks L w := by
  induction L generalizing w with
  | nil =>
    have h (u : MarkWord) : marks [] u = if u = [] then 1 else 0 := by
      induction u using from_end with
      | base => rfl
      | step u a _ => simp [marks_last, atMark]
    simp [h]
  | cons x L ih =>
    rw [List.reverse_cons, marks_append, reverse_cuts,
        show x::L = [x] ++ L from rfl, marks_append]
    simp only [total, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def,
      ih, marks_single, List.all_reverse, Nat.mul_comm]

def requirePeg (s : Nat) (x : MarkRow) : MarkRow := fun a => hasPeg s a && x a

theorem split_join {w : MarkWord} {p : MarkWord × MarkWord} (hp : p ∈ splitsOf w) :
    p.1 ++ p.2 = w := by
  induction w generalizing p with
  | nil => simp [splitsOf] at hp; simp [hp]
  | cons a w ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · rfl
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hm
    simp [ih hp']

theorem marks_require (L : Timeline) (s : Nat) (w : MarkWord) :
    marks (L.map (requirePeg s)) w = if w.all (hasPeg s) then marks L w else 0 := by
  induction L generalizing w with
  | nil =>
    induction w using from_end with
    | base => rfl
    | step u a _ => simp [marks_last, atMark]
  | cons x L ih =>
    rw [show x::L = [x] ++ L from rfl, List.map_append, marks_append, marks_append]
    have mask (u : MarkWord) : u.all (requirePeg s x) = (u.all (hasPeg s) && u.all x) := by
      induction u with
      | nil => rfl
      | cons a u h => simp only [List.all_cons, h, requirePeg]; grind
    split
    · rename_i ok
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [← split_join hp, List.all_append, Bool.and_eq_true] at ok
      simp only [List.map_cons, List.map_nil, marks_single, mask, ih, ok.1, ok.2,
        Bool.true_and, ↓reduceIte]
    · rename_i bad
      rw [← total_zero (splitsOf w)]
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [← split_join hp, List.all_append, Bool.and_eq_true] at bad
      simp only [List.map_cons, List.map_nil, marks_single, mask, ih]
      split <;> split <;> grind

theorem marks_gap (L R : Timeline) (t : Nat) (w : MarkWord) :
    marks (L ++ (List.replicate t (fun _ => false) ++ R)) w = marks (L ++ R) w := by
  have gap (u : MarkWord) :
      marks (List.replicate t (fun _ => false) ++ R) u = marks R u := by
    induction u using from_end generalizing R with
    | base => rfl
    | step v a ih =>
      rw [marks_last, atMark_append, marks_last]
      have empty : atMark a (List.replicate t (fun _ => false)) = [] := by
        clear ih; induction t <;> simp [List.replicate_succ, atMark, *]
      rw [empty, List.nil_append, total_map]
      apply total_congr
      intro T
      -- induction on the word allows an arbitrary final prefix
      exact ih T
  rw [marks_append, marks_append L R]
  simp only [gap]

end Hanoi
end
