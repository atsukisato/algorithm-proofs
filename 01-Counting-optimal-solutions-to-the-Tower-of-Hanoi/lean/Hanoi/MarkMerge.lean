module
public import Hanoi.Five
public import Hanoi.ThreeSchedule

/-! An equality of multisets of timelines represents the path decomposition.
Each intervening unobservable board still contributes one time step. -/
@[expose] public section
namespace Hanoi

def insertionWord (b s d y z : Nat) : MarkWord :=
  if b%2 = 0 then cyc y d z s (2^(b-1)-1) else cyc y z d s (2^(b-1)-1)

/-- Read the actual peg omitted by each move before the central move.
The labels 0, 1 and 2 of the three-peg puzzle stand for s, d and z. -/
def transferWord (b s d y z : Nat) : MarkWord :=
  let ms := threeMoves b 0 1 2
  let lab := fun i : Fin 3 => if i = 0 then s else if i = 1 then d else z
  (((omittedPegs (fun _ => 0) ms).take (ms.length / 2)).map lab).map (letter y)

private theorem cyclic_range (y i j k n : Nat) :
    (List.range n).map (fun t => letter y
      (if t%3 = 0 then i else if t%3 = 1 then j else k)) = cyc y i j k n := by
  induction n generalizing i j k with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, cyc, ← ih j k i]
    apply congrArg (List.cons (letter y i))
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    apply congrArg (letter y)
    repeat' first | rfl | split | omega

/-- The parity rule in the counting formula follows from the optimal moves. -/
theorem transferWord_eq (b s d y z : Nat) :
    transferWord b s d y z = insertionWord b s d y z := by
  unfold transferWord
  dsimp only
  rw [optimal_three_prefix (z := 2) (by decide) (by decide) (by decide)
    (three_moves_optimal b), List.map_map]
  by_cases h : b%2 = 0 <;>
    simp [insertionWord, threeUnused, h, Function.comp_def, cyclic_range]

def halves (m b s d y z : Nat) : List Timeline :=
  ((traces m s y).flatMap (fun L => schedules L (transferWord b s d y z))).map
    (fun L => L.map (requirePeg s))

def combine (n : Nat) (L R : Timeline) : Timeline :=
  L ++ (List.replicate (FourTable.steps n + 1 - (L.length + R.length))
    (fun _ => false) ++ R.reverse)

def assembled (n b s d y z : Nat) : List Timeline :=
  (halves (n-b) b s d y z).flatMap (fun L =>
    (halves (n-b) b d s y z).map (combine n L))

def bothPegs (n b s d a e : Nat) :=
  assembled n b s d a e ++ assembled n b s d e a

/-- Decompose shortest paths into merges using the physical three-peg
moves. The cyclic order is derived separately in transferWord_eq. -/
def FourDecomposition : Prop :=
  ∀ n, 10 ≤ n → ∀ s d a e, Quad s d a e →
    let k := (FourTable.cell n).1
    (traces n s d).Perm (bothPegs n k s d a e ++
      if n = triangle k then [] else bothPegs n (k+1) s d a e)

def halfCount (m b s d y z : Nat) (u : MarkWord) :=
  observed m s y (u ++ insertionWord b s d y z)

private theorem count_half (m b s d y z : Nat) (u : MarkWord) :
    total (halves m b s d y z) (fun L => marks L u) =
      if u.all (hasPeg s) then halfCount m b s d y z u else 0 := by
  rw [halves, total_map]
  simp only [marks_require, transferWord_eq]
  split
  · simp only [total_bind, halfCount, observed, marks_append_word]
  · simp only [total_zero]

def joint (s d : Nat) (F G : MarkWord → Nat) (w : MarkWord) :=
  total (splitsOf w) fun p =>
    (if p.1.all (hasPeg s) then F p.1 else 0) *
    (if p.2.all (hasPeg d) then G p.2.reverse else 0)

theorem count_assembled (n b s d y z : Nat) (w : MarkWord) :
    total (assembled n b s d y z) (fun L => marks L w) =
      joint s d (halfCount (n-b) b s d y z) (halfCount (n-b) b d s y z) w := by
  have rev (R : Timeline) (v : MarkWord) : marks R.reverse v = marks R v.reverse := by
    simpa using marks_reverse R v.reverse
  rw [assembled, total_bind]
  simp only [total_map, combine, marks_gap]
  simp only [marks_append, rev]
  have flip (L : Timeline) :=
    total_comm (halves (n-b) b d s y z) (splitsOf w)
      (fun R p => marks L p.1 * marks R p.2.reverse)
  simp only [flip]
  rw [total_comm]
  unfold joint
  apply total_congr
  intro p
  simp only [mul_total, total_mul, count_half, List.all_reverse]

def two (n b s d a e : Nat) (w : MarkWord) :=
  joint s d (halfCount (n-b) b s d a e) (halfCount (n-b) b d s a e) w +
  joint s d (halfCount (n-b) b s d e a) (halfCount (n-b) b d s e a) w

theorem observation_step (h : FourDecomposition) {n : Nat} (hn : 10 ≤ n)
    {s d a e : Nat} (q : Quad s d a e) (w : MarkWord) :
    let k := (FourTable.cell n).1
    observed n s d w = two n k s d a e w +
      if n = triangle k then 0 else two n (k+1) s d a e w := by
  dsimp
  unfold observed
  rw [total_perm (h n hn s d a e q), total_append]
  unfold bothPegs two
  split <;> simp only [total_append, count_assembled, total_nil]

end Hanoi
end
