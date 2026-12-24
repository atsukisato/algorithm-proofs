module

/-!
# Counting optimal solutions to the Tower of Hanoi

This module uses only Lean core. The definitions are collected at the start
and the eight public comparison theorems at the end. The middle section gives
their proofs using private lemmas. The modular Solution builds separately.

The first four theorems concern legal paths. The others propagate explicit
hypotheses on four-peg counts. The structural decomposition, the stage-42
bit calculation and the general asymptotic theorem are outside this comparison.
-/

@[expose] public section
namespace Hanoi

/-- Disk 0 is the smallest. A peg's stack order is forced by disk sizes. -/
abbrev State (n : Nat) := Fin n → Nat

/-- Move disk i to a different peg b. No smaller disk may obstruct either peg. -/
def legal {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Prop :=
  s i ≠ b.val ∧ ∀ j : Fin n, j < i → s j ≠ s i ∧ s j ≠ b.val

instance {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Decidable (legal s i b) := by
  unfold legal
  infer_instance

/-- Change only the selected disk. The caller checks legality. -/
def move {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : State n :=
  fun j => if j = i then b.val else s j

/-- Number of legal sequences of exactly k moves from s to the tower on peg 1.
Each valid pair (disk, destination) determines exactly one possible first move. -/
def ways (p : Nat) {n : Nat} : Nat → State n → Nat
  | 0, s => if ∀ i, s i = 1 then 1 else 0
  | k + 1, s =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then ways p k (move s i b) else 0).sum).sum

/-- Source peg 0 and target peg 1 are distinct in the intended range p ≥ 4. -/
def countAt (p n k : Nat) : Nat := ways p k (n := n) (fun _ => 0)

/-- A completion exists at length k and none exists at a smaller length. -/
def shortest (p n k : Nat) : Prop :=
  0 < countAt p n k ∧ ∀ j, j < k → countAt p n j = 0

/-- Count at the least feasible length, or zero if no such length exists. -/
noncomputable def P (p n : Nat) : Nat := by
  classical
  exact if h : ∃ k, shortest p n k then countAt p n h.choose else 0

/-- Direct description of a step between boards. Exactly one disk changes peg,
the new peg is in range, and smaller disks avoid both pegs before the move. -/
def step (p : Nat) {n : Nat} (s t : State n) : Prop :=
  ∃ i, s i ≠ t i ∧ t i < p ∧ (∀ j, j ≠ i → s j = t j) ∧
    ∀ j, j < i → s j ≠ s i ∧ s j ≠ t i

/-- The list records consecutive boards *after* each move. The starting board
is supplied separately. The last board must be the tower on peg 1. -/
def finishes (p : Nat) {n : Nat} : State n → List (State n) → Prop
  | s, [] => ∀ i, s i = 1
  | s, t :: ts => step p s t ∧ finishes p t ts

/-- Number of legal move sequences of exactly k steps from s to a specified t.
This generalizes `ways`, whose destination is always the full tower on peg 1. -/
def segment (p : Nat) {n : Nat} : Nat → State n → State n → Nat
  | 0, s, t => if ∀ i, s i = t i then 1 else 0
  | k + 1, s, t =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then segment p k (move s i b) t else 0).sum).sum

/-- Number of sequences using one of the listed checkpoints at step k.
Repeated checkpoints introduce multiplicity, so the theorems assume Nodup. -/
def viaSum {n : Nat} (p k l : Nat) (s : State n) (us : List (State n)) : Nat :=
  (us.map fun u => segment p k s u * ways p l u).sum

/-- Numerator of the tail allowance at stage j, with denominator 2^j. -/
def stageTail (j : Nat) : Nat := 4 * (j^3 + 6*j^2 + 18*j + 26)

/-- The first disk count of stage j is the triangular number j(j+1)/2. -/
def triangle (j : Nat) : Nat := j * (j + 1) / 2

/-- The paper uses all j+2 offsets from zero through j+1, including both endpoints. -/
noncomputable def fourCount (j r : Nat) : Nat := P 4 (triangle j + r)

/-- The left endpoint of stage j, at the triangular number of disks. -/
noncomputable def fourLeft (j : Nat) : Nat := fourCount j 0

/-- Maximum on the closed interval of offsets 0 through r. -/
def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r+1 => max (maxThrough f r) (f (r+1))

/-- Largest path count on the closed stage, including both endpoints. -/
noncomputable def fourMax (j : Nat) : Nat := maxThrough (fourCount j) (j+1)

/-- One step of the four-peg counting estimate.
Each available predecessor contributes its square as a lower bound.
One predecessor suffices for the upper bound with interleaving overhead. -/
def FourStep (j : Nat) : Prop :=
  ∀ r, r ≤ j+2 →
    (∀ q, q ≤ j+1 → (r = q ∨ r = q+1) → fourCount j q ^ 2 ≤ fourCount (j+1) r) ∧
    (∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧
      fourCount (j+1) r ≤ 2^(4 * (j+1)^3) * fourCount j q ^ 2)

/-- The reported peak bit length is reached at offset 22, with an upper
bound on every offset. This does not require a unique maximizer. -/
def FourBits (dA dC : Nat) : Prop :=
  (2^(dA-1) ≤ fourCount 42 0 ∧ fourCount 42 0 < 2^dA) ∧
  2^(dC-1) ≤ fourCount 42 22 ∧ (∀ r, r ≤ 43 → fourCount 42 r < 2^dC)

/-- Exact integer form of lo/scale ≤ log₂(x)/2^k < hi/scale for a positive count and scale. -/
def StageEnclosure (scale lo hi k x : Nat) : Prop :=
  2^(lo * 2^k) ≤ x^scale ∧ x^scale < 2^(hi * 2^k)

/-- T is zero for the empty tower and bounded by every plan that parks u disks,
uses three pegs to move b further disks, and restores the parked tower. -/
def ParkBound (T : Nat → Nat) : Prop :=
  T 0 = 0 ∧ ∀ u b, 0 < b → T (u+b) + 1 ≤ 2 * T u + 2^b

/-- In the four-peg specialization of the split formula the smaller tower
ranges between consecutive triangular numbers. The other tower has k or k+1 disks. -/
def FourSplit (k n m : Nat) : Prop :=
  triangle (k-1) ≤ m ∧ m ≤ triangle k ∧ (n = m+k ∨ n = m+(k+1))

/-- Remaining counting inputs for one stage k. The lower bound uses
concatenation for every split. The upper bound uses the largest of the
interleaving bounds, expressed by an attaining split. -/
def FourSplitBounds (T : Nat → Nat) (k : Nat) : Prop :=
  ∀ n, triangle k ≤ n → n ≤ triangle (k+1) →
    (∀ m, FourSplit k n m → P 4 m ^ 2 * P 3 (n-m) ≤ P 4 n) ∧
    (∃ m, FourSplit k n m ∧ P 4 n ≤ 4 * (P 4 m * (T m+1)^m)^2)

/-! ## Existence of a transfer and its shortest length -/

private theorem shortest_unique {p n k l : Nat} (hk : shortest p n k) (hl : shortest p n l) :
    k = l := by
  rcases Nat.lt_trichotomy k l with h | h | h
  · exact False.elim ((Nat.ne_of_gt hk.1) (hl.2 k h))
  · exact h
  · exact False.elim ((Nat.ne_of_gt hl.1) (hk.2 l h))

private theorem P_eq_countAt {p n k : Nat} (hk : shortest p n k) :
    P p n = countAt p n k := by
  have h : ∃ l, shortest p n l := ⟨k, hk⟩
  unfold P
  rw [dite_eq_left h, shortest_unique h.choose_spec hk]

private theorem shortest_exists_of_solution {p n k : Nat} (hk : 0 < countAt p n k) :
    ∃ l, shortest p n l := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ 0 < countAt p n j
    · obtain ⟨j, hj, hsol⟩ := h
      exact ih j hj hsol
    · refine ⟨k, hk, ?_⟩
      intro j hj
      exact Nat.eq_zero_of_not_pos (fun hsol => h ⟨j, hj, hsol⟩)

private theorem P_pos_iff (p n : Nat) : 0 < P p n ↔ ∃ k, 0 < countAt p n k := by
  constructor
  · intro h
    unfold P at h
    split at h
    · exact ⟨_, h⟩
    · omega
  · rintro ⟨k,hk⟩
    obtain ⟨l,hl⟩ := shortest_exists_of_solution hk
    rw [P_eq_countAt hl]
    exact hl.1

private theorem sum_positive {xs : List Nat} {x : Nat} (hx : x ∈ xs) (h : 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with he | hm
    · omega
    · have := ih hm
      omega

private theorem sum_ofFn_positive {m : Nat} {f : Fin m → Nat} (i : Fin m) (h : 0 < f i) :
    0 < (List.ofFn f).sum := sum_positive (List.mem_ofFn.mpr ⟨i,rfl⟩) h

/-- Prepend a chosen legal move to any nonempty collection of completions. -/
private theorem ways_pos_of_move {n p k : Nat} {s : State n} {i : Fin n} {b : Fin p}
    (h : legal s i b) (ht : 0 < ways p k (move s i b)) :
    0 < ways p (k+1) s := by
  rw [ways]
  apply sum_ofFn_positive i
  apply sum_ofFn_positive b
  simpa only [ite_eq_left h] using ht

/-- Place the m smallest disks on one peg, keeping the larger ones fixed. -/
private def stack {n p : Nat} (s : State n) (m : Nat) (a : Fin p) : State n :=
  fun j => if j.val < m then a.val else s j

private theorem stack_same {n p : Nat} (s : State n) (m : Nat) (a : Fin p) :
    stack (stack s (m+1) a) m a = stack s (m+1) a := by
  funext j
  by_cases h : j.val < m
  · simp [stack, h, Nat.lt_succ_of_lt h]
  · simp [stack, h]

private theorem transfer {n p : Nat} (s : State n) (m : Nat) (hm : m ≤ n)
    (a b c : Fin p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (k : Nat) (ht : 0 < ways p k (stack s m b)) :
    0 < ways p (k + (2^m - 1)) (stack s m a) := by
  induction m generalizing s a b c k with
  | zero =>
    have empty (d : Fin p) : stack s 0 d = s := by
      funext j
      simp [stack]
    simpa [empty] using ht
  | succ m ih =>
    have hmn : m < n := hm
    let i : Fin n := ⟨m, hmn⟩
    have hbefore : legal (stack (stack s (m+1) a) m c) i b := by
      have h1 : a.val ≠ b.val := fun e => hab (Fin.ext e)
      have h2 : c.val ≠ a.val := fun e => hac (Fin.ext e.symm)
      have h3 : c.val ≠ b.val := fun e => hbc (Fin.ext e.symm)
      constructor
      · simpa [stack, i] using h1
      · intro j hj
        have h : j.val < m := hj
        simpa [stack, i, h] using And.intro h2 h3
    have hafter : move (stack (stack s (m+1) a) m c) i b =
        stack (stack s (m+1) b) m c := by
      funext j
      by_cases h : j = i
      · subst j
        simp [move, stack, i]
      · by_cases hlt : j.val < m
        · simp [move, stack, h, hlt]
        · have hne : j.val ≠ m := fun e => h (Fin.ext e)
          have hge : ¬ j.val < m + 1 := by omega
          simp [move, stack, h, hlt, hge]
    have hfinish := ih (stack s (m+1) b) (Nat.le_of_lt hmn) c b a
      (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab) k (by rw [stack_same]; exact ht)
    have hmiddle := ways_pos_of_move hbefore (by rw [hafter]; exact hfinish)
    have hstart := ih (stack s (m+1) a) (Nat.le_of_lt hmn) a c b
      hac hab (Ne.symm hbc) _ hmiddle
    rw [stack_same] at hstart
    rw [Nat.pow_succ]
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    rw [show k + (2^m * 2 - 1) = k + (2^m - 1) + 1 + (2^m - 1) by omega]
    exact hstart

private theorem countAt_three_peg_length_pos (p n : Nat) (hp : 3 ≤ p) :
    0 < countAt p n (2^n - 1) := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨1, by omega⟩
  let c : Fin p := ⟨2, by omega⟩
  let s : State n := fun _ => 0
  have h := transfer s n (Nat.le_refl n) a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
    0 (by simp [ways, stack, b])
  have hsource : stack s n a = s := by
    funext j
    simp [stack, a, s]
  simpa [countAt, hsource, s] using h

/-! ## Correspondence between move counts and legal paths -/

private theorem step_iff {p n : Nat} {s t : State n} :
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
private theorem move_unique {n p : Nat} {s : State n} {i j : Fin n} {b c : Fin p}
    (hi : legal s i b) (h : move s i b = move s j c) : i = j ∧ b = c := by
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, Fin.ext (by simpa [move] using he)⟩
  · exact False.elim (hi.1 (by simpa [move, hij] using he.symm))

/-- Enumerate every completion in exactly k steps, preserving the intermediate boards. -/
private def paths (p : Nat) {n : Nat} : Nat → State n → List (List (State n))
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
private theorem mem_paths {p n k : Nat} {s : State n} {xs : List (State n)} :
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
private theorem length_paths {n : Nat} (p k : Nat) (s : State n) :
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
private theorem nodup_paths {n : Nat} (p k : Nat) (s : State n) : (paths p k s).Nodup := by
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
private theorem optimal_enumeration {p n k : Nat} (hk : shortest p n k) :
    ∃ L : List (List (State n)), L.Nodup ∧ L.length = P p n ∧
       ∀ xs, xs ∈ L ↔ xs.length = k ∧ finishes p (fun _ => 0) xs := by
  refine ⟨paths p k (fun _ => 0), nodup_paths _ _ _, ?_, fun _ => mem_paths⟩
  rw [length_paths, P_eq_countAt hk]
  rfl

/-- A positive count is equivalent to an actual legal board path. -/
private theorem countAt_pos_iff_finishes (p n k : Nat) :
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
private theorem shortest_iff_minimum (p n k : Nat) :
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

/-! ## Segments and intermediate boards -/

private theorem segment_to_target {n : Nat} (p k : Nat) (s : State n) :
    segment p k s (fun _ => 1) = ways p k s := by
  induction k generalizing s with
  | zero => rw [segment, ways]
  | succ k ih => simp only [segment, ways, ih]

private theorem sum_mul_le_sum {m c : Nat} {f g : Fin m → Nat}
    (h : ∀ i, f i * c ≤ g i) :
    (List.ofFn f).sum * c ≤ (List.ofFn g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := g), List.sum_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

/-- Every pair of compatible paths concatenates to a path through u at time k.
The cut is fixed, so distinct pairs remain distinct. Other paths may avoid u. -/
private theorem segment_mul_le {n : Nat} (p k l : Nat) (s u t : State n) :
    segment p k s u * segment p l u t ≤ segment p (k + l) s t := by
  induction k generalizing s with
  | zero =>
    rw [segment, Nat.zero_add]
    split
    · next h =>
      rw [funext h, Nat.one_mul]
      exact Nat.le_refl _
    · simp
  | succ k ih =>
    rw [Nat.succ_add, segment, segment]
    apply sum_mul_le_sum
    intro i
    apply sum_mul_le_sum
    intro b
    by_cases h : legal s i b
    · simpa only [h, ↓reduceIte] using ih (move s i b)
    · simp [h]

private theorem ways_through {n : Nat} (p k l : Nat) (s u : State n) :
    segment p k s u * ways p l u ≤ ways p (k + l) s := by
  simpa only [segment_to_target] using segment_mul_le p k l s u (fun _ => 1)

/-- When k+l is optimal, the pairs counted through u are all optimal solutions. -/
private theorem P_ge_through {p n k l : Nat} (h : shortest p n (k + l)) (u : State n) :
    segment p k (fun _ => 0) u * ways p l u ≤ P p n := by
  rw [P_eq_countAt h]
  exact ways_through p k l (fun _ => 0) u

private theorem sum_map_add {α : Type} (us : List α) (f g : α → Nat) :
    (us.map fun u => f u + g u).sum = (us.map f).sum + (us.map g).sum := by
  induction us with
  | nil => simp
  | cons a us ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_comm_mul {α : Type} {m : Nat} (us : List α) (f : Fin m → α → Nat)
    (g : α → Nat) :
    (us.map fun u => (List.ofFn fun i => f i u).sum * g u).sum =
      (List.ofFn fun i => (us.map fun u => f i u * g u).sum).sum := by
  induction m with
  | zero => induction us <;> simp_all
  | succ m ih =>
    simp only [List.ofFn_succ, List.sum_cons, Nat.add_mul]
    rw [sum_map_add us (fun u => f 0 u * g u)
       (fun u => (List.ofFn fun i : Fin m => f i.succ u).sum * g u), ih]

private theorem viaSum_succ {n : Nat} (p k l : Nat) (s : State n) (us : List (State n)) :
    viaSum p (k+1) l s us = (List.ofFn fun i : Fin n =>
      (List.ofFn fun b : Fin p =>
        if legal s i b then viaSum p k l (move s i b) us else 0).sum).sum := by
  unfold viaSum
  simp only [segment]
  rw [sum_comm_mul us (fun i u => (List.ofFn fun b : Fin p =>
        if legal s i b then segment p k (move s i b) u else 0).sum) (ways p l)]
  apply congrArg (fun f => (List.ofFn f).sum)
  funext i
  rw [sum_comm_mul us (fun b : Fin p => fun u =>
        if legal s i b then segment p k (move s i b) u else 0) (ways p l)]
  apply congrArg (fun f => (List.ofFn f).sum)
  funext b
  by_cases h : legal s i b
  · simp [h]
  · simp [h]
    induction us <;> simp_all

private theorem viaSum_zero_of_absent {n : Nat} (p l : Nat) (s : State n) (us : List (State n))
    (h : s ∉ us) : viaSum p 0 l s us = 0 := by
  induction us with
  | nil => simp [viaSum]
  | cons a us ih =>
    simp at h
    have hne : ¬ ∀ i, s i = a i := fun e => h.1 (funext e)
    change segment p 0 s a * ways p l a + viaSum p 0 l s us = 0
    simp [segment, hne, ih h.2]

private theorem viaSum_zero_of_present {n : Nat} (p l : Nat) (s : State n) (us : List (State n))
    (hd : us.Nodup) (h : s ∈ us) : viaSum p 0 l s us = ways p l s := by
  induction us with
  | nil => contradiction
  | cons a us ih =>
    have hd' := List.nodup_cons.mp hd
    change segment p 0 s a * ways p l a + viaSum p 0 l s us = ways p l s
    rcases List.mem_cons.mp h with e | hm
    · subst a
      simp [segment, viaSum_zero_of_absent p l s us hd'.1]
    · have hne : ¬ ∀ i, s i = a i := by
        intro e
        exact hd'.1 ((funext e) ▸ hm)
      simp [segment, hne, ih hd'.2 hm]

/-- Summing over all configurations gives the exact count at any fixed cut. -/
private theorem viaSum_eq {n : Nat} (p k l : Nat) (s : State n) (us : List (State n))
    (hd : us.Nodup) (hs : ∀ i, s i < p)
    (hall : ∀ t : State n, (∀ i, t i < p) → t ∈ us) :
    viaSum p k l s us = ways p (k+l) s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add]
    exact viaSum_zero_of_present p l s us hd (hall s hs)
  | succ k ih =>
    rw [viaSum_succ, Nat.succ_add, ways]
    apply congrArg (fun f => (List.ofFn f).sum)
    funext i
    apply congrArg (fun f => (List.ofFn f).sum)
    funext b
    have hm : ∀ j, move s i b j < p := by
      intro j
      unfold move
      split
      · exact b.isLt
      · exact hs j
    rw [ih _ hm]

/-! ## Propagation through stages -/

/-- The numerator of the paper's tail bound with denominator 2^42. -/
private def tailNumerator42 : Nat := 4 * (42^3 + 6 * 42^2 + 18 * 42 + 26)

private theorem tailNumerator42_eq : tailNumerator42 = 341816 := by decide

/-- Outward rounding to nine decimal places for the reported left endpoint bit length. -/
private theorem stage42_A_endpoints :
    948107586 * 2^42 ≤ (4169821264014 - 1) * 10^9 ∧
    (4169821264014 + tailNumerator42) * 10^9 ≤ 948107665 * 2^42 := by
  decide

/-- Outward rounding to nine decimal places for the reported maximum bit length. -/
private theorem stage42_C_endpoints :
    2301503339 * 2^42 ≤ (10122118733640 - 1) * 10^9 ∧
    (10122118733640 + tailNumerator42) * 10^9 ≤ 2301503418 * 2^42 := by
  decide

/-- Doubling the allowance pays for one step and leaves the next allowance. -/
private theorem stageTail_step (i : Nat) :
    stageTail (i + 1) + 4 * (i + 1)^3 = 2 * stageTail i := by
  unfold stageTail
  grind

/-- Folding the allowance into each count removes the overhead in the upper bound. -/
private theorem stageTail_absorb {i x y : Nat} (h : y ≤ 2^(4 * (i + 1)^3) * x^2) :
    y * 2^stageTail (i + 1) ≤ (x * 2^stageTail i)^2 := by
  calc
    y * 2^stageTail (i + 1)
        ≤ (2^(4 * (i + 1)^3) * x^2) * 2^stageTail (i + 1) :=
            Nat.mul_le_mul_right _ h
    _ = x^2 * (2^stageTail (i + 1) * 2^(4 * (i + 1)^3)) := by
      rw [Nat.mul_comm _ (x^2), Nat.mul_assoc, Nat.mul_comm (2^(4 * (i + 1)^3))]
    _ = (x * 2^stageTail i)^2 := by
      rw [← Nat.pow_add, stageTail_step, Nat.mul_comm 2 (stageTail i),
          Nat.pow_mul, Nat.mul_pow]

private theorem exponent_step (c : Nat) {J i : Nat} (hi : J ≤ i) :
    2^(c * 2^(i+1-J)) = (2^(c * 2^(i-J)))^2 := by
  rw [Nat.succ_sub hi, Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_mul]

/-- At stage k the upper bound still includes the unspent allowance for every
later step. The lower bound uses only repeated squaring. -/
private theorem stage_bounds_strong (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧
    f k * 2^stageTail k < 2^((d + stageTail J) * 2^(k-J)) := by
  induction hk with
  | refl =>
    rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one, Nat.pow_add]
    exact ⟨bits.1, Nat.mul_lt_mul_of_pos_right bits.2 (Nat.pow_pos (by decide))⟩
  | @step i hi ih =>
    rw [exponent_step (d-1) hi, exponent_step (d + stageTail J) hi]
    obtain ⟨hl, hu⟩ := step i hi
    exact ⟨Nat.le_trans (Nat.pow_le_pow_left ih.1 2) hl,
      Nat.lt_of_le_of_lt (stageTail_absorb hu) (Nat.pow_lt_pow_left ih.2 (by decide))⟩

private theorem le_maxThrough (f : Nat → Nat) {r m : Nat} (h : r ≤ m) :
    f r ≤ maxThrough f m := by
  induction h with
  | refl =>
    cases r with
    | zero => exact Nat.le_refl _
    | succ r => exact Nat.le_max_right _ _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

private theorem maxThrough_attained (f : Nat → Nat) (m : Nat) :
    ∃ r, r ≤ m ∧ maxThrough f m = f r := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ m ih =>
    rw [maxThrough]
    rcases Nat.le_total (maxThrough f m) (f (m+1)) with h | h
    · exact ⟨m+1, Nat.le_refl _, Nat.max_eq_right h⟩
    · obtain ⟨r,hr,he⟩ := ih
      exact ⟨r, Nat.le_succ_of_le hr, (Nat.max_eq_left h).trans he⟩

private theorem fourCount_le_max (j r : Nat) (hr : r ≤ j+1) : fourCount j r ≤ fourMax j :=
  le_maxThrough _ hr

private theorem fourMax_attained (j : Nat) : ∃ r, r ≤ j+1 ∧ fourMax j = fourCount j r :=
  maxThrough_attained _ _

private theorem fourLeft_step (j : Nat) (h : FourStep j) :
    fourLeft j ^ 2 ≤ fourLeft (j+1) ∧
    fourLeft (j+1) ≤ 2^(4 * (j+1)^3) * fourLeft j ^ 2 := by
  obtain ⟨hl, q, _, hq, hu⟩ := h 0 (Nat.zero_le _)
  have he : q = 0 := by omega
  subst q
  exact ⟨hl 0 (Nat.zero_le _) (Or.inl rfl), hu⟩

private theorem fourMax_step (j : Nat) (h : FourStep j) :
    fourMax j ^ 2 ≤ fourMax (j+1) ∧
    fourMax (j+1) ≤ 2^(4 * (j+1)^3) * fourMax j ^ 2 := by
  constructor
  · obtain ⟨r, hr, he⟩ := fourMax_attained j
    rw [he]
    have hr' := Nat.le_succ_of_le hr
    exact Nat.le_trans ((h r hr').1 r hr (Or.inl rfl)) (fourCount_le_max _ _ hr')
  · obtain ⟨r, hr, he⟩ := fourMax_attained (j+1)
    obtain ⟨q, hq, _, hu⟩ := (h r hr).2
    rw [he]
    exact Nat.le_trans hu
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fourCount_le_max _ _ hq) 2))

private theorem stage_bound_impl (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧ f k < 2^((d + stageTail J) * 2^(k-J)) := by
  obtain ⟨hl, hu⟩ := stage_bounds_strong f J d step bits k hk
  exact ⟨hl, Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hu⟩

private theorem four_stage_bounds {dA dC : Nat} (step : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits dA dC) (k : Nat) (hk : 42 ≤ k) :
    (2^((dA-1) * 2^(k-42)) ≤ fourLeft k ∧
      fourLeft k < 2^((dA + stageTail 42) * 2^(k-42))) ∧
    (2^((dC-1) * 2^(k-42)) ≤ fourMax k ∧
      fourMax k < 2^((dC + stageTail 42) * 2^(k-42))) := by
  have hm : 2^(dC-1) ≤ fourMax 42 ∧ fourMax 42 < 2^dC := by
    refine ⟨Nat.le_trans bits.2.1 (fourCount_le_max 42 22 (by decide)), ?_⟩
    obtain ⟨r,hr,he⟩ := fourMax_attained 42
    rw [he]
    exact bits.2.2 r hr
  exact ⟨stage_bound_impl fourLeft 42 dA (fun j hj => fourLeft_step j (step j hj)) bits.1 k hk,
    stage_bound_impl fourMax 42 dC (fun j hj => fourMax_step j (step j hj)) hm k hk⟩

private theorem decimal_stage {scale lo hi d k x : Nat} (hs : scale ≠ 0) (hk : 42 ≤ k)
    (ends : lo * 2^42 ≤ (d-1) * scale ∧ (d + tailNumerator42) * scale ≤ hi * 2^42)
    (h : 2^((d-1) * 2^(k-42)) ≤ x ∧ x < 2^((d + stageTail 42) * 2^(k-42))) :
    StageEnclosure scale lo hi k x := by
  have splitPower (a : Nat) : a * 2^k = a * 2^42 * 2^(k-42) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
  constructor
  · calc
      2^(lo * 2^k) = 2^(lo * 2^42 * 2^(k-42)) := by rw [splitPower]
      _ ≤ 2^((d-1) * scale * 2^(k-42)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends.1)
      _ = (2^((d-1) * 2^(k-42)))^scale := by
        rw [Nat.mul_right_comm (d-1), Nat.pow_mul 2 _ scale]
      _ ≤ x^scale := Nat.pow_le_pow_left h.1 scale
  · calc
      x^scale < (2^((d + stageTail 42) * 2^(k-42)))^scale :=
        Nat.pow_lt_pow_left h.2 hs
      _ = 2^((d + tailNumerator42) * scale * 2^(k-42)) := by
        rw [← Nat.pow_mul, Nat.mul_right_comm (d + stageTail 42)]
        rfl
      _ ≤ 2^(hi * 2^42 * 2^(k-42)) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends.2)
      _ = 2^(hi * 2^k) := by rw [splitPower hi]

/-- In each step an offset can stay fixed or increase by one. Every reachable
offset inherits at least the square of its predecessor's count. -/
private theorem fourCount_propagates (step : ∀ m, 42 ≤ m → FourStep m)
    {j k i r : Nat} (hj : 42 ≤ j) (hjk : j ≤ k) (hi : i ≤ j+1)
    (hl : i ≤ r) (hr : r ≤ i + k - j) :
    fourCount j i ^ (2^(k-j)) ≤ fourCount k r := by
  induction hjk generalizing r with
  | refl =>
    have he : r = i := by omega
    rw [he, Nat.sub_self, Nat.pow_zero, Nat.pow_one]
    exact Nat.le_refl _
  | @step m hjm ih =>
    have pred : ∃ q, i ≤ q ∧ q ≤ i + m - j ∧ (r = q ∨ r = q+1) := by
      by_cases he : r = i
      · exact ⟨i, Nat.le_refl _, Nat.le_sub_of_add_le (Nat.add_le_add_left hjm i), Or.inl he⟩
      · exact ⟨r-1, by omega, by omega, Or.inr (by omega)⟩
    obtain ⟨q, hq, hq', he⟩ := pred
    have sq := (step m (Nat.le_trans hj hjm) r (by omega)).1 q (by omega) he
    rw [Nat.succ_sub hjm, Nat.pow_succ, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (ih hq hq') 2) sq

private theorem scaled_lower {x k d lo scale : Nat} (hk : 42 ≤ k)
    (lower : (2^(d-1))^(2^(k-42)) ≤ x)
    (ends : lo * 2^42 ≤ (d-1) * scale) :
    2^(lo * 2^k) ≤ x^scale := by
  calc
    2^(lo * 2^k) = 2^(lo * 2^42 * 2^(k-42)) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hk]
    _ ≤ 2^((d-1) * scale * 2^(k-42)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ends)
    _ = ((2^(d-1))^(2^(k-42)))^scale := by
      rw [Nat.mul_right_comm (d-1), Nat.pow_mul 2 _ scale, Nat.pow_mul]
    _ ≤ x^scale := Nat.pow_le_pow_left lower scale

/-! ## Conversion from disk splits to stage offsets -/

private theorem triangle_succ (j : Nat) : triangle (j+1) = triangle j + (j+1) := by
  unfold triangle
  rw [show (j+1) * (j+1+1) = j * (j+1) + 2 * (j+1) by grind]
  omega

/-- A feasible split already suffices. This bound does not require a lower bound
on the optimal move count or the classification of all minimizing splits. -/
private theorem parkBound_length {T : Nat → Nat} (h : ParkBound T) {k : Nat} (hk : 1 ≤ k)
    {m : Nat} (hm : m ≤ triangle k) : T m + 1 ≤ k * 2^k := by
  induction hk generalizing m with
  | refl =>
    have hm1 : m ≤ 1 := hm
    rcases Nat.le_or_eq_of_le_succ hm1 with h0 | h1
    · rw [show m = 0 by omega, h.1]
      decide
    · rw [h1]
      simpa [h.1] using h.2 0 1 (by decide)
  | @step i hi ih =>
    rw [triangle_succ] at hm
    by_cases hmi : m ≤ triangle i
    · exact Nat.le_trans (ih hmi)
        (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
    · let b := m - triangle i
      have hb : 0 < b := Nat.sub_pos_of_lt (Nat.lt_of_not_ge hmi)
      have hb' : b ≤ i+1 := by unfold b; omega
      have ht := h.2 (triangle i) b hb
      rw [show triangle i + b = m by unfold b; omega] at ht
      have hu : T (triangle i) ≤ i * 2^i := Nat.le_trans (Nat.le_succ _) (ih (Nat.le_refl _))
      calc
        T m + 1 ≤ 2 * T (triangle i) + 2^b := ht
        _ ≤ 2 * (i * 2^i) + 2^(i+1) := Nat.add_le_add (Nat.mul_le_mul_left _ hu)
          (Nat.pow_le_pow_right (by decide) hb')
        _ = (i+1) * 2^(i+1) := by rw [Nat.pow_succ]; grind

/-- The exponent 2+4km fits in 4k³ over the full range of split sizes. -/
private theorem interleaving_exponent {k m : Nat} (hk : 4 ≤ k) (hm : m ≤ triangle k) :
    2 + 4*k*m ≤ 4*k^3 := by
  have hm2 : 2*m ≤ k * (k+1) := by unfold triangle at hm; omega
  have hmul := Nat.mul_le_mul_left (2*k) hm2
  have hpoly : 4*k*m ≤ 2*k^3 + 2*k^2 := by
    calc
      4*k*m = (2*k) * (2*m) := by grind
      _ ≤ (2*k) * (k*(k+1)) := hmul
      _ = 2*k^3 + 2*k^2 := by grind
  have hk2 : 16 ≤ k^2 := by simpa [Nat.pow_succ] using Nat.mul_le_mul hk hk
  have hk3 : 4*k^2 ≤ k^3 := by
    rw [Nat.pow_succ k 2, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ hk
  omega

private theorem stage_two_pow (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    omega

/-- Four choices of split and parking peg, with two independent insertion
records of length m, contribute at most 4k³ bits. -/
private theorem interleaving_overhead {k m t : Nat} (hk : 4 ≤ k) (hm : m ≤ triangle k)
    (ht : t + 1 ≤ k * 2^k) (x : Nat) :
    4 * (x * (t+1)^m)^2 ≤ 2^(4*k^3) * x^2 := by
  have h : t+1 ≤ 2^(2*k) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.le_trans ht (Nat.mul_le_mul_right _ (stage_two_pow k))
  calc
    4 * (x * (t+1)^m)^2 ≤ 4 * (x * (2^(2*k))^m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h m)) 2)
    _ = 2^(2 + 4*k*m) * x^2 := by
      rw [Nat.mul_pow, ← Nat.pow_mul 2 (2*k) m, ← Nat.pow_mul 2 (2*k*m) 2,
          Nat.pow_add 2 2, show 2^2 = 4 by decide, show 2*k*m*2 = 4*k*m by grind,
          Nat.mul_comm (x^2), ← Nat.mul_assoc]
    _ ≤ 2^(4*k^3) * x^2 := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (interleaving_exponent hk hm))

/-- The admissible offsets in one stage and the admissible disk counts in
the previous stage describe the same splits, including both endpoints. -/
private theorem fourSplit_iff (j r m : Nat) :
    FourSplit (j+1) (triangle (j+1) + r) m ↔
      ∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧ m = triangle j + q := by
  unfold FourSplit
  rw [Nat.add_sub_cancel, triangle_succ]
  constructor
  · intro h
    exact ⟨m - triangle j, by omega, by omega, by omega⟩
  · rintro ⟨q,hq,hr,hm⟩
    omega

private theorem fourStep_of_splitBounds {T : Nat → Nat} (ht : ParkBound T) {j : Nat}
    (hj : 4 ≤ j+1) (hs : FourSplitBounds T (j+1)) : FourStep j := by
  intro r hr
  have hstage : triangle (j+1) + r ≤ triangle (j+1+1) := by
    rw [triangle_succ (j+1)]
    omega
  obtain ⟨hl, m, hsplit, hu⟩ := hs _ (Nat.le_add_right _ _) hstage
  constructor
  · intro q hq hqr
    have ha := hl (triangle j + q) ((fourSplit_iff j r _).mpr ⟨q,hq,hqr,rfl⟩)
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ ((P_pos_iff 3 _).mpr ⟨_, countAt_three_peg_length_pos 3 _ (by decide)⟩)) ha
  · obtain ⟨q,hq,hqr,he⟩ := (fourSplit_iff j r m).mp hsplit
    have hm := hsplit.2.1
    have hlen := parkBound_length ht (k := j+1) (by omega) hm
    refine ⟨q,hq,hqr,?_⟩
    have bound := Nat.le_trans hu (interleaving_overhead hj hm hlen (P 4 m))
    rw [he] at bound
    exact bound

/-! ## Comparison theorems -/

/-- There is a duplicate-free list of length P containing every shortest legal path. -/
theorem P_counts_all_optimal_paths (p n : Nat) (hp : 3 ≤ p) :
    ∃ L : List (List (State n)), L.Nodup ∧ L.length = P p n ∧
      ∀ xs, xs ∈ L ↔ finishes p (fun _ => 0) xs ∧
        ∀ ys : List (State n), finishes p (fun _ => 0) ys → xs.length ≤ ys.length := by
  obtain ⟨k, hk⟩ := shortest_exists_of_solution (countAt_three_peg_length_pos p n hp)
  obtain ⟨L, hd, hlen, enum⟩ := optimal_enumeration hk
  obtain ⟨⟨zs, hz, hfinish⟩, hmin⟩ := (shortest_iff_minimum p n k).mp hk
  refine ⟨L, hd, hlen, ?_⟩
  intro xs
  rw [enum]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨h, fun ys hy => he.symm ▸ hmin ys hy⟩
  · rintro ⟨h, hm⟩
    exact ⟨Nat.le_antisymm (hz ▸ hm zs hfinish) (hmin xs h), h⟩

/-- The minimum exists and is attained even for the empty tower. -/
theorem P_pos (p n : Nat) (hp : 3 ≤ p) : 0 < P p n :=
  (P_pos_iff p n).mpr ⟨_, countAt_three_peg_length_pos p n hp⟩

/-- At an optimal total length, summing over each possible intermediate board once gives P. -/
theorem optimal_count_by_cut {p n k l : Nat} (hp : 3 ≤ p)
    (h : shortest p n (k + l)) (us : List (State n)) (hd : us.Nodup)
    (hall : ∀ t : State n, (∀ i, t i < p) → t ∈ us) :
    P p n = viaSum p k l (fun _ => 0) us := by
  rw [P_eq_countAt h]
  exact (viaSum_eq p k l (fun _ => 0) us hd (fun _ => by omega) hall).symm

/-- Given an optimal total length, constraining two boards can only decrease the count. -/
theorem P_ge_three_segments {p n i j k : Nat} (h : shortest p n (i + j + k))
    (u v : State n) :
    segment p i (fun _ => 0) u * segment p j u v * ways p k v ≤ P p n := by
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (segment_mul_le p i j (fun _ => 0) u v))
    (P_ge_through h v)

/-- Propagate a bit length when successive counts lie between the stated multiples of the square. -/
theorem stage_bounds (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧ f k < 2^((d + stageTail J) * 2^(k-J)) :=
  stage_bound_impl f J d step bits k hk

/-- Given the four-peg step estimates and stage-42 bit lengths, enclose the normalized left and peak counts at all later stages. -/
theorem four_stage_enclosures (step : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits 4169821264014 10122118733640) (k : Nat) (hk : 42 ≤ k) :
    StageEnclosure (10^9) 948107586 948107665 k (fourLeft k) ∧
    StageEnclosure (10^9) 2301503339 2301503418 k (fourMax k) := by
  obtain ⟨ha, hc⟩ := four_stage_bounds step bits k hk
  exact ⟨decimal_stage (by decide) hk stage42_A_endpoints ha,
    decimal_stage (by decide) hk stage42_C_endpoints hc⟩

/-- Under those same assumptions, propagate the witness at offset 22 to the interior of every later stage. -/
theorem four_interior_enclosure (step : ∀ m, 42 ≤ m → FourStep m)
    (bits : FourBits 4169821264014 10122118733640)
    {k r : Nat} (hl : 22 ≤ r) (hr : 21 ≤ k+1-r) :
    StageEnclosure (10^9) 2301503339 2301503418 k (fourCount k r) := by
  have hk : 42 ≤ k := by omega
  have hrk : r ≤ k+1 := by omega
  have prop := fourCount_propagates step (Nat.le_refl 42) hk (by decide : 22 ≤ 42+1)
    hl (by omega)
  have lower := Nat.le_trans (Nat.pow_le_pow_left bits.2.1 _) prop
  have upper := (four_stage_enclosures step bits k hk).2.2
  have first := scaled_lower hk lower stage42_C_endpoints.1
  have second := Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (fourCount_le_max k r hrk) (10^9)) upper
  exact ⟨first, second⟩

/-- The same numerical bounds follow from the parking inequality and the
two bounds on the number of transfers for admissible disk splits. -/
theorem four_stage_enclosures_of_splits {T : Nat → Nat} (ht : ParkBound T)
    (hs : ∀ k, 43 ≤ k → FourSplitBounds T k)
    (bits : FourBits 4169821264014 10122118733640) (k : Nat) (hk : 42 ≤ k) :
    StageEnclosure (10^9) 948107586 948107665 k (fourLeft k) ∧
    StageEnclosure (10^9) 2301503339 2301503418 k (fourMax k) :=
  four_stage_enclosures
    (fun j hj => fourStep_of_splitBounds ht (by omega) (hs (j+1) (by omega))) bits k hk

end Hanoi
end
