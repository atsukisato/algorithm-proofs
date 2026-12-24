module

public import Std

@[expose] public section

/-! Legal moves and shortest evacuations. Disk numbers increase with size.
The proofs use arbitrary numbers of disks and pegs, including five pegs. -/
namespace Hanoi

abbrev Board (n p : Nat) := Fin n → Fin p
abbrev Move (n p : Nat) := Fin n × Fin p

variable {n p : Nat}

def place (c : Board n p) (d : Fin n) (peg : Fin p) : Board n p :=
  fun i => if i = d then peg else c i

def Legal (c : Board n p) (m : Move n p) : Prop :=
  c m.1 ≠ m.2 ∧
    ∀ i, i < m.1 → c i ≠ c m.1 ∧ c i ≠ m.2

def run (c : Board n p) : List (Move n p) → Board n p
  | [] => c
  | (d, peg) :: ms => run (place c d peg) ms

def LegalPath (c : Board n p) : List (Move n p) → Prop
  | [] => True
  | (d, peg) :: ms => Legal c (d, peg) ∧ LegalPath (place c d peg) ms

/-- Includes both the starting board and the final board. -/
def Throughout (P : Board n p → Prop) (c : Board n p) : List (Move n p) → Prop
  | [] => P c
  | (d, peg) :: ms => P c ∧ Throughout P (place c d peg) ms

theorem throughout_of_prefixes {A : Board n p → Prop} (c : Board n p) (ms : List (Move n p))
    (h : ∀ xs ys, ms = xs ++ ys → A (run c xs)) : Throughout A c ms := by
  induction ms generalizing c with
  | nil => exact h [] [] rfl
  | cons m ms ih =>
    exact ⟨h [] (m::ms) rfl, ih _ (fun xs ys eq => h (m::xs) ys (by simp [eq]))⟩

theorem Throughout.mono {A B : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) (step : ∀ u, A u → B u) : Throughout B c ms := by
  induction ms generalizing c with
  | nil => exact step c h
  | cons _ _ ih => exact ⟨step c h.1,ih h.2⟩

def Evacuated (allowed : Fin p → Prop) (c : Board n p) : Prop :=
  ∀ i, allowed (c i)

structure Shortest (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length

/-- Minimizing among subsequences also preserves any original per-disk move caps. -/
structure Pruned (allowed : Fin p → Prop) (c : Board n p) (ms : List (Move n p)) : Prop where
  legal : LegalPath c ms
  evacuated : Evacuated allowed (run c ms)
  minimal : ∀ ks, ks.Sublist ms → LegalPath c ks → Evacuated allowed (run c ks) → ms.length ≤ ks.length

theorem Shortest.pruned {B : Fin p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Shortest B c ms) : Pruned B c ms := ⟨h.legal,h.evacuated,fun ks _ => h.minimal ks⟩

theorem run_append (c : Board n p) (xs ys : List (Move n p)) :
    run c (xs ++ ys) = run (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih => exact ih _

theorem legalPath_append (c : Board n p) (xs ys : List (Move n p)) :
    LegalPath c (xs ++ ys) ↔ LegalPath c xs ∧ LegalPath (run c xs) ys := by
  induction xs generalizing c with
  | nil => simp [LegalPath, run]
  | cons m xs ih => simp [LegalPath, run, ih, and_assoc]

theorem shortest_suffix {allowed : Fin p → Prop} {c : Board n p} {xs ys : List (Move n p)}
    (h : Shortest allowed c (xs ++ ys)) : Shortest allowed (run c xs) ys := by
  obtain ⟨hx, hy⟩ := (legalPath_append ..).mp h.legal
  refine ⟨hy, by simpa [run_append] using h.evacuated, ?_⟩
  intro ks hk he
  have hlen := h.minimal (xs ++ ks) ((legalPath_append ..).mpr ⟨hx, hk⟩)
    (by simpa [run_append] using he)
  simpa using hlen

def LargerAvoid (s : Fin n) (peg : Fin p) (c : Board n p) : Prop :=
  ∀ d, s < d → c d ≠ peg

def omitDisk (s : Fin n) (ms : List (Move n p)) : List (Move n p) :=
  ms.filter (fun m => m.1 != s)

private theorem place_same (c : Board n p) (s : Fin n) (a b : Fin p) :
    place (place c s a) s b = place c s b := by
  funext i
  by_cases hi : i = s <;> simp [place, hi]

private theorem place_comm (c : Board n p) {d s : Fin n} (h : d ≠ s) (a b : Fin p) :
    place (place c s a) d b = place (place c d b) s a := by
  funext i
  by_cases hi : i = s
  · subst i; simp [place, Ne.symm h]
  · simp [place, hi]

private theorem legal_pinned_step {c : Board n p} {s d : Fin n} {peg dst : Fin p}
    (hd : d ≠ s) (hm : Legal c (d, dst))
    (before : LargerAvoid s peg c) (after : LargerAvoid s peg (place c d dst)) :
    Legal (place c s peg) (d, dst) := by
  have hsrc : place c s peg d = c d := by simp [place, hd]
  refine ⟨by simpa [hsrc] using hm.1, ?_⟩
  intro i hi
  by_cases his : i = s
  · subst i
    have hdst := after d hi
    simp [place] at hdst
    simpa [place, hd] using And.intro (Ne.symm (before d hi)) (Ne.symm hdst)
  · simpa [place, his, hd] using hm.2 i hi

/-- Freeze disk s on peg, deleting just its moves. Every remaining move is legal,
and every other disk reaches its original endpoint. -/
theorem replay_pinned {c : Board n p} {s : Fin n} {peg : Fin p} {ms : List (Move n p)}
    (legal : LegalPath c ms) (avoids : Throughout (LargerAvoid s peg) c ms) :
    LegalPath (place c s peg) (omitDisk s ms) ∧
    run (place c s peg) (omitDisk s ms) = place (run c ms) s peg := by
  induction ms generalizing c with
  | nil => exact ⟨True.intro, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨hstep, htail⟩ := legal
    obtain ⟨hbefore, hrest⟩ := avoids
    obtain ⟨hl, he⟩ := ih htail hrest
    by_cases hd : d = s
    · subst d
      simpa [omitDisk, run, place_same] using And.intro hl he
    · have hafter : LargerAvoid s peg (place c d dst) := by
        cases ms with
        | nil => exact hrest
        | cons _ _ => exact hrest.1
      have hmove := legal_pinned_step hd hstep hbefore hafter
      simpa [omitDisk, LegalPath, run, hd, place_comm c hd] using
        And.intro (And.intro hmove hl) he

private theorem omit_shorter {s : Fin n} {ms : List (Move n p)}
    (hm : ∃ m ∈ ms, m.1 = s) : (omitDisk s ms).length < ms.length := by
  induction ms with
  | nil => simp at hm
  | cons m ms ih =>
    by_cases hd : m.1 = s
    · simpa [omitDisk, hd] using Nat.lt_succ_of_le
        (List.length_filter_le (fun a : Move n p => a.1 != s) ms)
    · have htail : ∃ a ∈ ms, a.1 = s := by
        obtain ⟨a, ha, has⟩ := hm
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (hd (h ▸ has))
        · exact ⟨a, h, has⟩
      simpa [omitDisk, hd] using Nat.succ_lt_succ (ih htail)

theorem throughout_suffix (P : Board n p → Prop) (c : Board n p) (xs ys : List (Move n p))
    (h : Throughout P c (xs ++ ys)) : Throughout P (run c xs) ys := by
  induction xs generalizing c with
  | nil => exact h
  | cons m xs ih => exact ih _ h.2

/-- At any visit to an allowed peg by its largest visitor, that disk has no
further moves on a shortest evacuation. The prefix can be empty. -/
theorem Pruned.largest_stays {allowed : Fin p → Prop} {c : Board n p}
    {xs ys : List (Move n p)} {s : Fin n} {peg : Fin p}
    (h : Pruned allowed c (xs ++ ys)) (hp : allowed peg)
    (visit : run c xs s = peg) (largest : Throughout (LargerAvoid s peg) c (xs ++ ys)) :
    ∀ m ∈ ys, m.1 ≠ s := by
  obtain ⟨first,tail⟩ := (legalPath_append ..).mp h.legal
  have evacuated : Evacuated allowed (run (run c xs) ys) := by simpa [run_append] using h.evacuated
  obtain ⟨hl, he⟩ := replay_pinned tail (throughout_suffix _ _ _ _ largest)
  have start : place (run c xs) s peg = run c xs := by
    funext i
    by_cases hi : i = s
    · simpa [place, hi] using visit.symm
    · simp [place, hi]
  rw [start] at hl he
  have goal : Evacuated allowed (run (run c xs) (omitDisk s ys)) := by
    rw [he]
    intro i
    by_cases hi : i = s
    · simpa [place, hi] using hp
    · simpa [place, hi] using evacuated i
  have size := h.minimal (xs++omitDisk s ys) (List.filter_sublist.append_left xs)
    ((legalPath_append ..).mpr ⟨first,hl⟩) (by simpa [run_append] using goal)
  have hlen : ys.length ≤ (omitDisk s ys).length := by simpa using size
  intro m hm hd
  exact (Nat.not_lt_of_ge hlen) (omit_shorter ⟨m, hm, hd⟩)

theorem largest_visitor_stays {allowed : Fin p → Prop} {c : Board n p}
    {xs ys : List (Move n p)} {s : Fin n} {peg : Fin p}
    (h : Shortest allowed c (xs ++ ys)) (hp : allowed peg)
    (visit : run c xs s = peg) (largest : Throughout (LargerAvoid s peg) c (xs ++ ys)) :
    ∀ m ∈ ys, m.1 ≠ s := h.pruned.largest_stays hp visit largest

/-- A disk absent from a move list stays on its initial peg. -/
theorem run_stationary (c : Board n p) (i : Fin n) (ms : List (Move n p))
    (fixed : ∀ m ∈ ms, m.1 ≠ i) : run c ms i = c i := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have ht := ih (place c d dst) (fun m hm => fixed m (List.mem_cons_of_mem _ hm))
    simpa [run, place, Ne.symm hd] using ht

/-- It suffices to inspect the final board to identify a forbidden peg for
all disks larger than the final bottom. Descending through the disk sizes
turns a putative visit into a visit by a disk forced to stay there. -/
theorem Pruned.larger_avoid {allowed : Fin p → Prop} {c : Board n p}
    {ms : List (Move n p)} {b : Fin n} {peg : Fin p} (h : Pruned allowed c ms)
    (usable : allowed peg) (bottom : LargerAvoid b peg (run c ms)) :
    Throughout (LargerAvoid b peg) c ms := by
  have avoid : ∀ k (s : Fin n), n-s.val = k → b < s →
      ∀ xs ys, ms = xs ++ ys → run c xs s ≠ peg := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hk bs xs ys eq visit
      have larger : Throughout (LargerAvoid s peg) c ms := by
        apply throughout_of_prefixes
        intro pre post split d sd
        have smallerRank : n-d.val < k := by have := d.isLt; change s.val < d.val at sd; omega
        exact ih (n-d.val) smallerRank d rfl (Fin.lt_trans bs sd) pre post split
      have stay := Pruned.largest_stays (eq ▸ h) usable visit (eq ▸ larger)
      apply bottom s bs
      rwa [eq,run_append,run_stationary _ s ys stay]
  exact throughout_of_prefixes _ _ (fun xs ys eq s bs => avoid _ s rfl bs xs ys eq)

theorem larger_avoid_of_final_bottom {allowed : Fin p → Prop} {c : Board n p}
    {ms : List (Move n p)} {b : Fin n} {peg : Fin p} (h : Shortest allowed c ms)
    (usable : allowed peg) (bottom : LargerAvoid b peg (run c ms)) :
    Throughout (LargerAvoid b peg) c ms := h.pruned.larger_avoid usable bottom

/-- A larger disk initially off the peg of a stationary smaller disk cannot
end up on that peg. Disk numbers need not be consecutive. -/
theorem blocked_larger_stays_off (c : Board n p) {i j : Fin n} (hij : i < j)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ∀ m ∈ ms, m.1 ≠ i)
    (apart : c j ≠ c i) : run c ms j ≠ c i := by
  induction ms generalizing c with
  | nil => exact apart
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have hd := fixed (d, dst) List.mem_cons_self
    have hi : place c d dst i = c i := by simp [place, Ne.symm hd]
    have hnext : place c d dst j ≠ place c d dst i := by
      rw [hi]
      by_cases hj : j = d
      · subst d
        simpa [place] using Ne.symm ((legal.1.2 i hij).2)
      · simpa [place, hj] using apart
    have ht := ih (place c d dst) legal.2 (fun m hm => fixed m (List.mem_cons_of_mem _ hm)) hnext
    simpa [run, hi] using ht

theorem larger_wait_for_departure (c : Board n p) (b : Fin n) (src : Fin p)
    (xs : List (Move n p)) (hstack : ∀ d, b ≤ d → c d = src)
    (legal : LegalPath c xs) (fixed : ∀ m ∈ xs, m.1 ≠ b) :
    ∀ d, b ≤ d → run c xs d = src := by
  induction xs generalizing c with
  | nil => exact hstack
  | cons m xs ih =>
    obtain ⟨j, dst⟩ := m
    apply ih (place c j dst) _ legal.2 (fun m hm => fixed m (List.mem_cons_of_mem _ hm))
    intro d hbd
    have hdj : d ≠ j := by
      intro he
      subst j
      have hdb : d ≠ b := fixed (d, dst) List.mem_cons_self
      have hlt : b < d := by omega
      exact (legal.1.2 b hlt).1 ((hstack b (Fin.le_refl _)).trans (hstack d hbd).symm)
    simpa [place, hdj] using hstack d hbd

/-- Cut a legal evacuation from a complete tower at the first move of disk b.
If every occupied terminal peg has a bottom disk at least as large as b, then
every smaller disk moves in the strict suffix. This holds even for nonshortest
paths and counts no move in the prefix or at the cut. -/
theorem all_smaller_move_after_first_departure (src dst : Fin p) (b : Fin n)
    (xs ys : List (Move n p))
    (firstMove : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs ++ (b, dst) :: ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs ++ (b, dst) :: ys) d =
      run (fun _ => src) (xs ++ (b, dst) :: ys) i) :
    ∀ i, i < b → ∃ m ∈ ys, m.1 = i := by
  let before := run (fun _ => src) xs
  let after := place before b dst
  obtain ⟨hpre, hrest⟩ := (legalPath_append ..).mp legal
  have hmove : Legal before (b, dst) := hrest.1
  have htail : LegalPath after ys := hrest.2
  have hstack : ∀ d, b ≤ d → before d = src :=
    larger_wait_for_departure _ _ _ xs (by intros; rfl) hpre firstMove
  intro i hib
  classical
  apply Classical.byContradiction
  intro missing
  have fixed : ∀ m ∈ ys, m.1 ≠ i := fun m hm hi => missing ⟨m, hm, hi⟩
  have hib' : i ≠ b := by omega
  have hi : after i = before i := by simp [after, place, hib']
  obtain ⟨d, hbd, hsame⟩ := bottom i
  have hfinal : run after ys d = run after ys i := by simpa [run_append, run, after, before] using hsame
  have apart : after d ≠ after i := by
    rw [hi]
    by_cases he : d = b
    · subst d
      simpa [after, place] using Ne.symm ((hmove.2 i hib).2)
    · have hsrc : before i ≠ src := by simpa [hstack b (Fin.le_refl _)] using (hmove.2 i hib).1
      simpa [after, place, he, hstack d hbd] using Ne.symm hsrc
  exact blocked_larger_stays_off after (i := i) (j := d) (by omega) ys htail fixed apart
    (hfinal.trans (run_stationary after i ys fixed))

/-! Projection onto the disks strictly smaller than b. -/

def belowIndex (b : Fin n) (i : Fin b.val) : Fin n :=
  ⟨i.val, Nat.lt_trans i.isLt b.isLt⟩

def belowBoard (b : Fin n) (c : Board n p) : Board b.val p := fun i => c (belowIndex b i)

def belowMoves (b : Fin n) : List (Move n p) → List (Move b.val p)
  | [] => []
  | (d, dst) :: ms =>
    if hd : d.val < b.val then (⟨d.val, hd⟩, dst) :: belowMoves b ms else belowMoves b ms

private theorem below_place_kept (b d : Fin n) (hd : d.val < b.val) (c : Board n p) (dst : Fin p) :
    belowBoard b (place c d dst) = place (belowBoard b c) ⟨d.val, hd⟩ dst := by
  funext i
  simp only [belowBoard, place]
  have he : belowIndex b i = d ↔ i = ⟨d.val, hd⟩ := by simp [belowIndex, Fin.ext_iff]
  simp [he]

theorem below_place_dropped (b d : Fin n) (hd : ¬ d.val < b.val) (c : Board n p)
    (dst : Fin p) : belowBoard b (place c d dst) = belowBoard b c := by
  funext i
  have he : belowIndex b i ≠ d := by
    intro h
    exact hd ((congrArg Fin.val h) ▸ i.isLt)
  simp [belowBoard, place, he]

/-- Erasing all larger moves preserves legality and commutes with the endpoint. -/
theorem project_below (b : Fin n) (c : Board n p) (ms : List (Move n p)) (h : LegalPath c ms) :
    LegalPath (belowBoard b c) (belowMoves b ms) ∧
    run (belowBoard b c) (belowMoves b ms) = belowBoard b (run c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨True.intro, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨hl, he⟩ := ih (place c d dst) h.2
    by_cases hd : d.val < b.val
    · have hmove : Legal (belowBoard b c) (⟨d.val, hd⟩, dst) :=
        ⟨h.1.1, fun i hi => h.1.2 (belowIndex b i) hi⟩
      rw [below_place_kept b d hd] at hl he
      simpa [belowMoves, hd, LegalPath, run] using And.intro (And.intro hmove hl) he
    · rw [below_place_dropped b d hd] at hl he
      simpa [belowMoves, hd, run] using And.intro hl he

theorem below_retains_visit {b : Fin n} (i : Fin b.val) {ms : List (Move n p)}
    (moved : ∃ m ∈ ms, m.1 = belowIndex b i) :
    ∃ m ∈ belowMoves b ms, m.1 = i := by
  induction ms with
  | nil => simp at moved
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨m, hm, hmoved⟩ := moved
    rcases List.mem_cons.mp hm with h | h
    · subst m
      change d = belowIndex b i at hmoved
      subst d
      simp [belowMoves, belowIndex, i.isLt]
    · obtain ⟨m', hm', hi⟩ := ih ⟨m, h, hmoved⟩
      refine ⟨m', ?_, hi⟩
      by_cases hd : d.val < b.val
      · simpa [belowMoves, hd] using Or.inr hm' (a := m' = (⟨d.val, hd⟩, dst))
      · simpa [belowMoves, hd] using hm'

theorem belowMoves_length_le (b : Fin n) (ms : List (Move n p)) :
    (belowMoves b ms).length ≤ ms.length := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    simp only [belowMoves,List.length_cons]
    split <;> (try simp only [List.length_cons]) <;> omega

/-- A lower bound for a legal path with arbitrary endpoints on which every disk moves. -/
def EssentialLowerBound (n p G : Nat) : Prop :=
  ∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
    (∀ i, ∃ m ∈ ms, m.1 = i) → G ≤ ms.length

theorem EssentialLowerBound.mono {u y G : Nat} (bound : EssentialLowerBound u p G)
    (le : u ≤ y) : EssentialLowerBound y p G := by
  induction le with
  | refl => exact bound
  | @step y _ ih =>
    intro c ms legal moved
    let b := Fin.last y
    have cost := ih (belowBoard b c) (belowMoves b ms) (project_below b c ms legal).1
      (fun i => below_retains_visit (b := b) i (moved (belowIndex b i)))
    exact Nat.le_trans cost (belowMoves_length_le b ms)

/-- Any essential-distance lower bound for the b smaller disks applies to their
own moves after the cut. No move of disk b or of a larger disk is counted. -/
theorem after_departure_lower_bound (src dst : Fin p) (b : Fin n)
    (xs ys : List (Move n p)) (G : Nat) (bound : EssentialLowerBound b.val p G)
    (firstMove : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs ++ (b, dst) :: ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs ++ (b, dst) :: ys) d =
      run (fun _ => src) (xs ++ (b, dst) :: ys) i) :
    G ≤ (belowMoves b ys).length := by
  have moved := all_smaller_move_after_first_departure src dst b xs ys firstMove legal bottom
  have tail := ((legalPath_append ..).mp legal).2.2
  apply bound _ _ (project_below b _ ys tail).1
  intro i
  exact below_retains_visit i (moved (belowIndex b i) i.isLt)

theorem Throughout.finish {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A (run c ms) := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ih h.2

end Hanoi
