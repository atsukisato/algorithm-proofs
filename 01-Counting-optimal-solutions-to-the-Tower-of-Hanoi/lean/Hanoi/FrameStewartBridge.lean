module
public import HanoiAllExact
public import Hanoi.Bridge

/-!
# From legal move lists to counted paths

The pinned proof uses finite peg labels and lists of moves. The count uses
successive boards with natural peg labels, omitting the initial board.
The trace preserves the length of every legal move list.
-/

@[expose] public section
namespace Hanoi
variable {n p : Nat}

def boardState (c : Board n p) : State n := fun i => (c i).val

/-- Record the board immediately after each move. -/
def boardTrace (c : Board n p) : List (Move n p) → List (State n)
  | [] => []
  | (d, a) :: ms => boardState (place c d a) :: boardTrace (place c d a) ms

theorem boardTrace_length (c : Board n p) (ms : List (Move n p)) :
    (boardTrace c ms).length = ms.length := by
  induction ms generalizing c with
  | nil => rfl
  | cons m ms ih => exact congrArg Nat.succ (ih _)

private theorem legal_boardState (c : Board n p) (d : Fin n) (a : Fin p) :
    Legal c (d,a) ↔ legal (boardState c) d a := by
  simp only [Legal, legal, boardState, Ne, Fin.val_inj]

private theorem place_boardState (c : Board n p) (d : Fin n) (a : Fin p) :
    move (boardState c) d a = boardState (place c d a) := by
  funext i
  by_cases h : i = d <;> simp [move, boardState, place, h]

/-- The initial board may be arbitrary. The counting model ends at peg 1. -/
theorem finishes_iff_trace (c : Board n p) (t : Fin p) (ht : t.val = 1)
    (xs : List (State n)) :
    finishes p (boardState c) xs ↔
      ∃ ms, LegalPath c ms ∧ run c ms = (fun _ => t) ∧ boardTrace c ms = xs := by
  induction xs generalizing c with
  | nil =>
    constructor
    · intro h
      exact ⟨[], trivial, funext fun i => Fin.ext ((h i).trans ht.symm), rfl⟩
    · rintro ⟨ms, _, hr, h⟩
      cases ms with
      | nil =>
        change c = _ at hr
        rw [hr]
        exact fun _ => ht
      | cons m ms => cases h
  | cons u xs ih =>
    rw [finishes]
    constructor
    · rintro ⟨hs,hf⟩
      obtain ⟨d,a,hd,hu⟩ := step_iff.mp hs
      rw [place_boardState] at hu
      subst u
      obtain ⟨ms,hl,hr,htrace⟩ := (ih _).mp hf
      exact ⟨(d,a) :: ms, ⟨(legal_boardState ..).mpr hd, hl⟩, hr,
        congrArg (List.cons _) htrace⟩
    · rintro ⟨ms,hl,hr,h⟩
      cases ms with
      | nil => cases h
      | cons m ms =>
        obtain ⟨d,a⟩ := m
        rw [boardTrace, List.cons.injEq] at h
        obtain ⟨rfl,htrace⟩ := h
        exact ⟨step_iff.mpr ⟨d,a,(legal_boardState ..).mp hl.1,
          place_boardState ..⟩, (ih _).mpr ⟨ms,hl.2,hr,htrace⟩⟩

/-- Attainability agrees at every length, including zero moves. -/
theorem transfer_iff (hp : 3 ≤ p) (n k : Nat) :
    0 < countAt p n k ↔
      ∃ ms : List (Move n p), LegalPath (fun _ => ⟨0,by omega⟩) ms ∧
        run (fun _ => ⟨0,by omega⟩) ms = (fun _ => ⟨1,by omega⟩) ∧ ms.length = k := by
  let s : Board n p := fun _ => ⟨0,by omega⟩
  have trace := finishes_iff_trace s ⟨1,by omega⟩ rfl
  rw [countAt_pos_iff_finishes]
  constructor
  · rintro ⟨xs,hk,hf⟩
    obtain ⟨ms,hl,hr,rfl⟩ := (trace xs).mp hf
    exact ⟨ms,hl,hr,(boardTrace_length s ms).symm.trans hk⟩
  · rintro ⟨ms,hl,hr,hk⟩
    exact ⟨boardTrace s ms,(boardTrace_length s ms).trans hk,(trace _).mpr ⟨ms,hl,hr,rfl⟩⟩

/-- The true minimum in the counting model is the Frame–Stewart number. -/
theorem frameStewart_shortest (p n : Nat) (hp : 3 ≤ p) :
    shortest p n (frameStewart p n) := by
  obtain ⟨attain,lower⟩ := frame_stewart_exact p n hp ⟨0,by omega⟩ ⟨1,by omega⟩
    (fun h => Nat.zero_ne_one (congrArg Fin.val h))
  refine ⟨(transfer_iff hp n _).mpr attain, ?_⟩
  intro k hk
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨ms,hl,hr,rfl⟩ := (transfer_iff hp n k).mp h
  exact Nat.not_lt_of_ge (lower ms hl hr) hk

theorem P_eq_frameStewart_count (p n : Nat) (hp : 3 ≤ p) :
    P p n = countAt p n (frameStewart p n) :=
  P_eq_countAt (frameStewart_shortest p n hp)

/-- A shortest transfer exists for every tower on at least three pegs. -/
theorem P_pos (p n : Nat) (hp : 3 ≤ p) : 0 < P p n := by
  rw [P_eq_frameStewart_count p n hp]
  exact (frameStewart_shortest p n hp).1

end Hanoi
end
