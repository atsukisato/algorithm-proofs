module
public import Hanoi.MergeEnum
public import Hanoi.Pivot

/-! A half before the largest move, with concrete physical peg labels. -/
@[expose] public section
namespace Hanoi.Merge

variable {n : Nat}

def row (c : Board n 4) : MarkRow := fun a => decide (∀ i, hasPeg (c i).val a = true)

def time (c : Board n 4) : List (Move n 4) → Timeline
  | [] => [row c]
  | m :: ms => row c :: time (place c m.1 m.2) ms

def view (s : Fin 4) (ms : List (Move n 4)) := time (fun _ => s) ms

def front (b : Nat) (s d y z : Fin 4) :=
  let ms := threeMoves b (omitPeg y s) (omitPeg y d) (omitPeg y z)
  ms.take (ms.length / 2)

def Half (cut : Fin n) (s d y z : Fin 4) (xs : List (Move n 4)) : Prop :=
  LegalPath (fun _ => s) xs ∧
  Throughout (fun c => ∀ j, cut ≤ j → c j ≠ y) (fun _ => s) xs ∧
  OptimalTransfer s y (belowMoves cut xs) ∧
  largeMoves cut y xs = front (n-cut.val) s d y z

def halfView (cut : Fin n) (s : Fin 4) (xs : List (Move n 4)) :=
  view s (xs.takeWhile fun m => decide (m.1 < cut))

end Hanoi.Merge
end
