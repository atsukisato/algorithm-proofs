module

/-! Count shortest move sequences between fixed pegs in the labeled Tower of Hanoi. -/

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

def shortest (p n k : Nat) : Prop :=
  0 < countAt p n k ∧ ∀ j, j < k → countAt p n j = 0

/-- Count at the least feasible length, or zero if no such length exists. -/
noncomputable def P (p n : Nat) : Nat := by
  classical
  exact if h : ∃ k, shortest p n k then countAt p n h.choose else 0

theorem shortest_unique {p n k l : Nat} (hk : shortest p n k) (hl : shortest p n l) :
    k = l := by
  rcases Nat.lt_trichotomy k l with h | h | h
  · exact False.elim ((Nat.ne_of_gt hk.1) (hl.2 k h))
  · exact h
  · exact False.elim ((Nat.ne_of_gt hl.1) (hk.2 l h))

theorem P_eq_countAt {p n k : Nat} (hk : shortest p n k) :
    P p n = countAt p n k := by
  have h : ∃ l, shortest p n l := ⟨k, hk⟩
  unfold P
  rw [dite_eq_left h, shortest_unique h.choose_spec hk]

theorem P_zero (p : Nat) : P p 0 = 1 := by
  have h : countAt p 0 0 = 1 := by simp [countAt, ways]
  have hk : shortest p 0 0 := ⟨by omega, by simp⟩
  exact (P_eq_countAt hk).trans h

end Hanoi
end
