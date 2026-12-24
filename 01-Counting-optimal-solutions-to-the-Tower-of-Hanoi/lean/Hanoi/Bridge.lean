module
public import Hanoi.Model

/-! Exact correspondence between the counting recurrence and legal configuration paths. -/

@[expose] public section
namespace Hanoi

/-- Direct description of a step between boards. Exactly one disk changes peg,
the new peg is in range, and smaller disks avoid both pegs before the move. -/
def step (p : Nat) {n : Nat} (s t : State n) : Prop :=
  ∃ i, s i ≠ t i ∧ t i < p ∧ (∀ j, j ≠ i → s j = t j) ∧
    ∀ j, j < i → s j ≠ s i ∧ s j ≠ t i

theorem step_iff {p n : Nat} {s t : State n} :
    step p s t ↔ ∃ (i : Fin n) (b : Fin p), legal s i b ∧ move s i b = t := by
  constructor
  · rintro ⟨i, hne, hlt, hsame, hsmall⟩
    refine ⟨i, ⟨t i, hlt⟩, ⟨hne, hsmall⟩, ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      simp [move]
    · simpa [move, h] using hsame j h
  · rintro ⟨i, b, h, rfl⟩
    refine ⟨i, ?_, ?_, ?_, ?_⟩
    · simpa [move] using h.1
    · simp [move]
    · intro j hj
      simp [move, hj]
    · simpa [move] using h.2

/-- One legal transition determines its moved disk and destination uniquely. -/
theorem move_unique {n p : Nat} {s : State n} {i j : Fin n} {b c : Fin p}
    (hi : legal s i b) (h : move s i b = move s j c) : i = j ∧ b = c := by
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, Fin.ext (by simpa [move] using he)⟩
  · exact False.elim (hi.1 (by simpa [move, hij] using he.symm))

/-- The list records consecutive boards *after* each move. The starting board
is supplied separately. The last board must be the tower on peg 1. -/
def finishes (p : Nat) {n : Nat} : State n → List (State n) → Prop
  | s, [] => ∀ i, s i = 1
  | s, t :: ts => step p s t ∧ finishes p t ts

/-- Enumerate every completion in exactly k steps, preserving the intermediate boards. -/
def paths (p : Nat) {n : Nat} : Nat → State n → List (List (State n))
  | 0, s => if ∀ i, s i = 1 then [[]] else []
  | k + 1, s =>
    (List.finRange n).flatMap fun i =>
      (List.finRange p).flatMap fun b =>
        if legal s i b then
          (paths p k (move s i b)).map (List.cons (move s i b))
        else []

private theorem mem_paths_succ {p n k : Nat} {s : State n} {xs : List (State n)} :
    xs ∈ paths p (k+1) s ↔
      ∃ t ts, step p s t ∧ ts ∈ paths p k t ∧ t :: ts = xs := by
  rw [paths]
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hi
    by_cases hl : legal s i b
    · rw [ite_eq_left hl] at hb
      obtain ⟨ts, ht, he⟩ := List.mem_map.mp hb
      exact ⟨_, ts, step_iff.mpr ⟨i,b,hl,rfl⟩, ht, he⟩
    · simp [hl] at hb
  · rintro ⟨t, ts, h, ht, rfl⟩
    obtain ⟨i,b,hl,rfl⟩ := step_iff.mp h
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange _, List.mem_flatMap.mpr ⟨b, List.mem_finRange _, ?_⟩⟩
    rw [ite_eq_left hl]
    exact List.mem_map.mpr ⟨ts, ht, rfl⟩

/-- Soundness and completeness for the direct legal-path predicate. -/
theorem mem_paths {p n k : Nat} {s : State n} {xs : List (State n)} :
    xs ∈ paths p k s ↔ xs.length = k ∧ finishes p s xs := by
  induction k generalizing s xs with
  | zero =>
    cases xs with
    | nil => simp [paths, finishes]
    | cons t ts =>
      rw [paths]
      split <;> simp
  | succ k ih =>
    cases xs with
    | nil => simp [mem_paths_succ]
    | cons t ts =>
      rw [mem_paths_succ, finishes, List.length_cons, Nat.succ.injEq]
      constructor
      · rintro ⟨u, us, hu, hm, he⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact ⟨(ih.mp hm).1, hu, (ih.mp hm).2⟩
      · rintro ⟨hlen, hs, hf⟩
        exact ⟨t, ts, hs, ih.mpr ⟨hlen, hf⟩, rfl⟩

private theorem length_flatMap_fin {m : Nat} {α : Type} (f : Fin m → List α) :
    ((List.finRange m).flatMap f).length = (List.ofFn fun i => (f i).length).sum := by
  rw [List.length_flatMap, List.finRange, List.map_ofFn]
  rfl

/-- The recurrence counts precisely the members of the enumeration. -/
theorem length_paths {n : Nat} (p k : Nat) (s : State n) :
    (paths p k s).length = ways p k s := by
  induction k generalizing s with
  | zero =>
    rw [paths, ways]
    split <;> rfl
  | succ k ih =>
    rw [paths, ways, length_flatMap_fin]
    apply congrArg (fun f => (List.ofFn f).sum)
    funext i
    rw [length_flatMap_fin]
    apply congrArg (fun f => (List.ofFn f).sum)
    funext b
    by_cases h : legal s i b <;> simp [h, ih]

private theorem nodup_map_cons {α : Type} (x : α) {ys : List (List α)} (h : ys.Nodup) :
    (ys.map (List.cons x)).Nodup := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨hnot, hd⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd⟩
    intro hmem
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hmem
    exact hnot ((List.cons.inj he).2 ▸ hb)

private theorem nodup_flatMap {α β : Type} {xs : List α} {f : α → List β}
    (hx : xs.Nodup) (hf : ∀ a, (f a).Nodup)
    (hd : ∀ a b z, z ∈ f a → z ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a, ih ht, ?_⟩
    intro x hxa y hy he
    subst y
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hy
    exact hn ((hd a b x hxa hxb).symm ▸ hb)

private theorem branch_unique {n p k : Nat} {s : State n} {i j : Fin n} {b c : Fin p}
    {xs : List (State n)}
    (hi : xs ∈ (if legal s i b then (paths p k (move s i b)).map (List.cons (move s i b)) else []))
    (hj : xs ∈ (if legal s j c then (paths p k (move s j c)).map (List.cons (move s j c)) else [])) :
    i = j ∧ b = c := by
  split at hi
  · next h =>
    split at hj
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hi
      obtain ⟨_, _, hf⟩ := List.mem_map.mp hj
      exact move_unique h (List.cons.inj (he.trans hf.symm)).1
    · contradiction
  · contradiction

/-- No path occurs twice, even when two legal moves have the same number of completions. -/
theorem nodup_paths {n : Nat} (p k : Nat) (s : State n) : (paths p k s).Nodup := by
  induction k generalizing s with
  | zero =>
    rw [paths]
    split <;> simp
  | succ k ih =>
    rw [paths]
    apply nodup_flatMap (List.nodup_finRange n)
    · intro i
      apply nodup_flatMap (List.nodup_finRange p)
      · intro b
        split
        · exact nodup_map_cons _ (ih _)
        · simp
      · intro b c xs hb hc
        exact (branch_unique hb hc).2
    · intro i j xs hi hj
      obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hi
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hj
      exact (branch_unique hb hc).1

/-- At a shortest transfer length, this list enumerates exactly the optimal
solutions between the specified towers, and P is its cardinality. -/
theorem optimal_enumeration {p n k : Nat} (hk : shortest p n k) :
    ∃ L : List (List (State n)), L.Nodup ∧ L.length = P p n ∧
       ∀ xs, xs ∈ L ↔ xs.length = k ∧ finishes p (fun _ => 0) xs := by
  refine ⟨paths p k (fun _ => 0), nodup_paths _ _ _, ?_, fun _ => mem_paths⟩
  rw [length_paths, P_eq_countAt hk]
  rfl

/-- A positive count is equivalent to an actual legal board path. -/
theorem countAt_pos_iff_finishes (p n k : Nat) :
    0 < countAt p n k ↔
      ∃ xs : List (State n), xs.length = k ∧ finishes p (fun _ => 0) xs := by
  let start : State n := fun _ => 0
  change 0 < ways p k start ↔ _
  rw [← length_paths, List.length_pos_iff]
  constructor
  · intro h
    obtain ⟨xs, hm⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨xs, mem_paths.mp hm⟩
  · rintro ⟨xs, hx⟩ he
    have h : xs ∈ paths p k start := mem_paths.mpr hx
    rw [he] at h
    contradiction

/-- The count-based definition of optimal length agrees with the minimum over
all legal transfers, without assuming that every solution has a recursive split. -/
theorem shortest_iff_minimum (p n k : Nat) :
    shortest p n k ↔
      (∃ xs : List (State n), xs.length = k ∧ finishes p (fun _ => 0) xs) ∧
      (∀ ys : List (State n), finishes p (fun _ => 0) ys → k ≤ ys.length) := by
  unfold shortest
  rw [countAt_pos_iff_finishes]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    intro ys hy
    have h := (countAt_pos_iff_finishes p n ys.length).mpr ⟨ys, rfl, hy⟩
    exact Nat.le_of_not_lt fun hlt => Nat.ne_of_gt h (hmin ys.length hlt)
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    intro j hj
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨ys, rfl, hy⟩ := (countAt_pos_iff_finishes p n j).mp hpos
    exact Nat.not_lt_of_ge (hmin ys hy) hj

end Hanoi
end
