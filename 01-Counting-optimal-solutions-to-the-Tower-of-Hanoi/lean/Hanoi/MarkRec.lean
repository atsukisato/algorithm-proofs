module
public import Hanoi.MarkTimes
public import Hanoi.Compute

/-! Weak observations of a shortest four-peg transfer. -/
@[expose] public section
namespace Hanoi

def markCap (n : Nat) := (FourTable.cell (n-1)).1 + 1

def letter (s a : Nat) : MarkLetter := (min s a, max s a)

def cyc (s i j k : Nat) : Nat → MarkWord
  | 0 => []
  | n+1 => letter s i :: cyc s j k i n

def labelPeg (s d p : Nat) : Nat :=
  if p = 0 then s else if p = 1 then d else
    (([0,1,2,3].filter (fun x => x != s && x != d)).getD (p-2) 0)

def boardRow {n : Nat} (s d : Nat) (x : State n) : MarkRow :=
  fun a => decide (∀ i, hasPeg (labelPeg s d (x i)) a = true)

def traces (n s d : Nat) : List Timeline :=
  (paths 4 (FourTable.steps n) (n := n) (fun _ => 0)).map fun xs =>
    hasPeg s :: xs.map (boardRow s d)

def observed (n s d : Nat) (w : MarkWord) : Nat :=
  total (traces n s d) (fun L => marks L w)

theorem observed_empty (n s d : Nat) : observed n s d [] = P 4 n := by
  simp only [observed, total, traces, List.map_map, Function.comp_def, marks_empty,
    List.map_const', List.sum_replicate_nat, Nat.mul_one, length_paths,
    FourTable.steps_spec, P_eq_frameStewart_count 4 n (by decide), countAt]

end Hanoi
end
