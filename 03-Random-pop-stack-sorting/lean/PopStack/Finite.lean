module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Sort

/-!
# A pass, its stopping time, and the deterministic bound

The stack is stored top first. We prove the height inequality directly for the
scan of a list, including the cut where one run ends and the next begins.
A traveling lower bound then yields sorting by time `n - 1` for every input.
-/
@[expose] public section
namespace PopStack

/-- Read the remaining input with nonempty stack `a :: z`. The next value is
pushed exactly when it continues the decreasing run. Otherwise the entire
stack is emitted before starting the next run. -/
def scan (a : ℕ) (z : List ℕ) : List ℕ → List ℕ
  | [] => a :: z
  | b :: xs =>
    if b < a then scan b (a :: z) xs else (a :: z) ++ scan b [] xs

/-- Reverse every maximal contiguous strictly decreasing run simultaneously. -/
def pop : List ℕ → List ℕ
  | [] => []
  | a :: xs => scan a [] xs

/-- Row after `t` passes, starting with the supplied list at time zero. -/
def row (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | t + 1 => pop (row xs t)

private theorem scan_perm (a : ℕ) (z xs : List ℕ) :
    (scan a z xs).Perm (z.reverse ++ a :: xs) := by
  induction xs generalizing a z with
  | nil => simpa [scan] using (List.reverse_perm (a :: z)).symm
  | cons b xs ih =>
    rw [scan]
    split
    · simpa using ih b (a :: z)
    · have h := ((List.reverse_perm (a :: z)).symm.append (ih b []))
      simpa using h

theorem pop_perm (xs : List ℕ) : (pop xs).Perm xs := by
  cases xs with
  | nil => exact List.Perm.refl []
  | cons a xs => simpa [pop] using scan_perm a [] xs

theorem row_perm (xs : List ℕ) (t : ℕ) : (row xs t).Perm xs := by
  induction t with
  | zero => exact List.Perm.refl _
  | succ t ih => exact (pop_perm _).trans ih

/-- Number of entries at most `q` among the first `i` entries.
The function saturates at the right boundary. -/
def height (xs : List ℕ) (q i : ℕ) : ℕ :=
  (xs.take i).countP (fun x => decide (x ≤ q))

private theorem height_append (u v : List ℕ) (q i : ℕ) :
    height (u ++ v) q i = height u q i + height v q (i - u.length) := by
  simp only [height, List.take_append, List.countP_append]

private theorem height_append_ge (u v : List ℕ) (q i : ℕ) (h : u.length ≤ i) :
    height (u ++ v) q i = u.countP (fun x => decide (x ≤ q)) +
      height v q (i - u.length) := by
  rw [height_append, height, List.take_of_length_le h]

private theorem height_append_le (u v : List ℕ) (q i : ℕ) (h : i ≤ u.length) :
    height (u ++ v) q i = height u q i := by
  simp only [height, List.take_append_of_le_length h]

private theorem height_sorted (xs : List ℕ) (q i : ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    height xs q i = min i (xs.countP (fun x => decide (x ≤ q))) := by
  induction xs generalizing i with
  | nil => simp [height]
  | cons a xs ih =>
    obtain ⟨h, hxs⟩ := List.pairwise_cons.mp hs
    cases i with
    | zero => simp [height]
    | succ i =>
      have hi := ih i hxs
      unfold height at *
      by_cases ha : a ≤ q
      · simp only [List.take_succ_cons, List.countP_cons, decide_eq_true_eq, ite_eq_left ha]
        omega
      · have hx : xs.countP (fun x => decide (x ≤ q)) = 0 :=
          List.countP_eq_zero.mpr fun x hx => by
            simp only [decide_eq_true_eq]
            exact fun hl => ha ((h x hx).trans hl)
        simp only [List.take_succ_cons, List.countP_cons, decide_eq_true_eq, ite_eq_right ha]
        omega

private theorem height_upper (xs : List ℕ) (q i : ℕ) : height xs q i ≤ i := by
  exact List.countP_le_length.trans (by simp)

private theorem height_scan (a : ℕ) (z xs : List ℕ) (q i : ℕ)
    (hs : (a :: z).Pairwise (· ≤ ·)) :
    min (height (z.reverse ++ a :: xs) q i + 1)
        (height (z.reverse ++ a :: xs) q (i + 2))
      ≤ height (scan a z xs) q (i + 1) := by
  induction xs generalizing a z i with
  | nil =>
    rw [scan, height_sorted _ _ _ hs]
    have h := height_upper (z.reverse ++ [a]) q i
    have h' := (List.take_sublist (i + 2) (z.reverse ++ [a])).countP_le
      (p := fun x => decide (x ≤ q))
    rw [List.countP_append, List.countP_reverse] at h'
    unfold height at *
    simp only [List.countP_cons, List.countP_nil] at *
    omega
  | cons b xs ih =>
    rw [scan]
    split
    next h =>
      have hs' : (b :: a :: z).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨?_, hs⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hz
        · exact h.le
        · exact h.le.trans ((List.pairwise_cons.mp hs).1 _ hz)
      simpa using ih b (a :: z) i hs'
    next h =>
      rcases lt_trichotomy i z.length with hi | hi | hi
      · -- The cut lies strictly inside the run.
        rw [height_append_le (a :: z) _ _ _ (by simp; omega), height_sorted _ _ _ hs]
        have hu := height_upper (z.reverse ++ a :: b :: xs) q i
        have hv : height (z.reverse ++ a :: b :: xs) q (i + 2) ≤
            (a :: z).countP (fun x => decide (x ≤ q)) := by
          rw [show z.reverse ++ a :: b :: xs = (a :: z).reverse ++ b :: xs by simp,
              height_append_le _ _ _ _ (by simp; omega)]
          exact ((List.take_sublist _ _).countP_le).trans_eq List.countP_reverse
        omega
      · -- At the boundary a high-to-low transition is impossible.
        subst i
        rw [height_append_le _ _ _ _ (by simp), height, List.take_of_length_le (by simp)]
        by_cases ha : a ≤ q
        · apply le_trans (min_le_left _ _)
          rw [height_append_le _ _ _ _ (by simp)]
          simp [height, ha]
        · apply le_trans (min_le_right _ _)
          have hb : ¬ b ≤ q := by omega
          rw [height_append_ge _ _ _ _ (by simp)]
          simp [height, ha, hb]
      · -- All three input cuts are in or at the beginning of the suffix.
        rw [height_append_ge _ _ _ _ (by simp; omega),
            height_append_ge _ _ _ _ (by simp; omega),
            height_append_ge _ _ _ _ (by simp; omega)]
        let j := i - (z.length + 1)
        have hx := ih b [] j (by simp)
        simp only [List.reverse_nil, List.nil_append] at hx
        simp only [List.length_reverse, List.length_cons, List.countP_reverse,
          List.countP_cons]
        rw [show i - z.length = j + 1 by dsimp [j]; omega,
            show i + 2 - z.length = j + 3 by dsimp [j]; omega,
            show i + 1 - (z.length + 1) = j + 1 by dsimp [j]; omega]
        simp only [height, List.take_succ_cons, List.countP_cons] at hx ⊢
        omega

/-- The one-pass comparison with the parallel binary adjacent-swap process. -/
theorem height_pop (xs : List ℕ) (q i : ℕ) :
    min (height xs q i + 1) (height xs q (i+2)) ≤ height (pop xs) q (i+1) := by
  cases xs with
  | nil => simp [height, pop]
  | cons a xs => simpa [pop] using height_scan a [] xs q i (by simp)


/-- Either the prefix is saturated, or its deficit obeys this linear bound.
This formulation avoids division and keeps the two moving fronts integral. -/
theorem height_from (xs : List ℕ) (q t i w : ℕ)
    (h₀ : ∀ j, min j (xs.countP (fun x => decide (x ≤ q))) ≤ height xs q j ∨
      j + xs.countP (fun x => decide (x ≤ q)) ≤ w + 2 * height xs q j) :
    let k := xs.countP (fun x => decide (x ≤ q))
    let h := height (row xs t) q i
    min i k ≤ h ∨ i + k + t ≤ w + 2 * h := by
  dsimp only
  induction t generalizing i with
  | zero =>
    rw [row]
    exact h₀ i
  | succ t ih =>
    cases i with
    | zero => left; simp
    | succ i =>
      rw [row]
      have hl := ih i
      have hr := ih (i + 2)
      have hp := height_pop (row xs t) q i
      omega

/-- With no information on the initial order, take the entire length as width. -/
theorem height_progress (xs : List ℕ) (q t i : ℕ) :
    let k := xs.countP (fun x => decide (x ≤ q))
    let h := height (row xs t) q i
    min i k ≤ h ∨ i + k + t ≤ xs.length + 2 * h := by
  dsimp only
  apply height_from
  intro j
  by_cases hi : xs.length ≤ j
  · left
    rw [height, List.take_of_length_le hi]
    exact min_le_right _ _
  · right
    have hk : (xs.take j).countP (fun x => decide (x ≤ q)) +
          (xs.drop j).countP (fun x => decide (x ≤ q)) =
          xs.countP (fun x => decide (x ≤ q)) := by
      rw [← List.countP_append, List.take_append_drop]
    have hdrop := List.countP_le_length
      (l := xs.drop j) (p := fun x => decide (x ≤ q))
    rw [List.length_drop] at hdrop
    unfold height
    omega

theorem sorted_of_height (xs : List ℕ)
    (h : ∀ q i, min i (xs.countP (fun x => decide (x ≤ q))) ≤ height xs q i) :
    xs.Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro b hb
      have hp : 0 < xs.countP (fun x => decide (x ≤ b)) :=
        List.countP_pos_iff.mpr ⟨b, hb, by simp⟩
      have h1 := h b 1
      by_contra hlt
      simp only [height, List.take_succ_cons, List.take_zero, List.countP_cons,
        List.countP_nil, decide_eq_true_eq, ite_eq_right hlt] at h1
      omega
    · apply ih
      intro q i
      have h1 := h q (i + 1)
      unfold height at *
      simp only [List.take_succ_cons, List.countP_cons] at h1
      split at h1 <;> omega

/-- Ungar's deterministic upper bound, also for lists with repeated entries. -/
theorem sorted_by (xs : List ℕ) (t : ℕ) (ht : xs.length - 1 ≤ t) :
    (row xs t).Pairwise (· ≤ ·) := by
  apply sorted_of_height
  intro q i
  rw [(row_perm xs t).countP_eq]
  have h := height_progress xs q t i
  dsimp only at h
  omega

/-- The one-line notation of a permutation, with ranks starting at zero. -/
def input {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (π i).val

@[simp] theorem input_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (input π).length = n := by
  simp [input]

theorem input_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (input π).Perm (List.range n) := by
  have hinj : (input π).Nodup := by
    change List.Pairwise (· ≠ ·) (List.ofFn fun i => (π i).val)
    rw [List.pairwise_ofFn]
    intro i j hij h
    exact hij.ne (π.injective (Fin.ext h))
  apply (List.perm_ext_iff_of_nodup hinj List.nodup_range).mpr
  intro i
  rw [input, List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact (π j).isLt
  · intro hi
    exact ⟨π.symm ⟨i, hi⟩, by simp⟩

theorem sorted_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : n - 1 ≤ t) :
    row (input π) t = List.range n := by
  apply List.Perm.eq_of_pairwise' (sorted_by (input π) t (by simpa using ht))
    (List.pairwise_lt_range.imp (fun h => h.le))
  exact (row_perm _ _).trans (input_perm π)

theorem terminates {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ t, row (input π) t = List.range n :=
  ⟨n - 1, sorted_perm π _ le_rfl⟩

/-- The first time the permutation becomes the identity. -/
noncomputable def passes {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {t : ℕ | row (input π) t = List.range n}

theorem passes_spec {n : ℕ} (π : Equiv.Perm (Fin n)) :
    row (input π) (passes π) = List.range n :=
  Nat.sInf_mem (s := {t : ℕ | row (input π) t = List.range n}) (terminates π)

theorem passes_min {n : ℕ} (π : Equiv.Perm (Fin n)) {t : ℕ}
    (h : row (input π) t = List.range n) : passes π ≤ t :=
  Nat.sInf_le (s := {u : ℕ | row (input π) u = List.range n}) h

theorem passes_le {n : ℕ} (π : Equiv.Perm (Fin n)) : passes π ≤ n - 1 :=
  passes_min π (sorted_perm π _ le_rfl)

theorem row_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    (row (input π) t).Nodup :=
  ((row_perm _ _).trans (input_perm π)).symm.nodup List.nodup_range

@[simp] theorem row_length {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) :
    (row (input π) t).length = n :=
  (row_perm _ _).length_eq.trans (input_length π)

theorem pop_of_sorted (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) : pop xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      obtain ⟨ha, hb⟩ := List.pairwise_cons.mp h
      have hab : ¬b < a := not_lt.mpr (ha b (by simp))
      change scan a [] (b :: xs) = _
      rw [scan, ite_eq_right hab]
      exact congrArg (a :: ·) (ih hb)

theorem row_eq_range {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : passes π ≤ t) :
    row (input π) t = List.range n := by
  induction t, ht using Nat.le_induction with
  | base => exact passes_spec π
  | succ t ht ih =>
    rw [row, ih]
    exact pop_of_sorted _ (List.pairwise_lt_range.imp fun h => h.le)

end PopStack
end
