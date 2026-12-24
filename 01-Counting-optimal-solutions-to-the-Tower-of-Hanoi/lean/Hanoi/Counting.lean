module
public import Hanoi.Model

/-! Counting paths through a prescribed intermediate configuration. -/

@[expose] public section
namespace Hanoi

/-- Number of legal move sequences of exactly k steps from s to a specified t.
This generalizes `ways`, whose destination is always the full tower on peg 1. -/
def segment (p : Nat) {n : Nat} : Nat → State n → State n → Nat
  | 0, s, t => if ∀ i, s i = t i then 1 else 0
  | k + 1, s, t =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then segment p k (move s i b) t else 0).sum).sum

theorem segment_to_target {n : Nat} (p k : Nat) (s : State n) :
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
theorem segment_mul_le {n : Nat} (p k l : Nat) (s u t : State n) :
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

theorem ways_through {n : Nat} (p k l : Nat) (s u : State n) :
    segment p k s u * ways p l u ≤ ways p (k + l) s := by
  simpa only [segment_to_target] using segment_mul_le p k l s u (fun _ => 1)

/-- When k+l is optimal, the pairs counted through u are all optimal solutions. -/
theorem P_ge_through {p n k l : Nat} (h : shortest p n (k + l)) (u : State n) :
    segment p k (fun _ => 0) u * ways p l u ≤ P p n := by
  rw [P_eq_countAt h]
  exact ways_through p k l (fun _ => 0) u

/-- Three fixed phases give an optimal family even if some optimal paths do not split. -/
theorem P_ge_three_segments {p n i j k : Nat} (h : shortest p n (i + j + k))
    (u v : State n) :
    segment p i (fun _ => 0) u * segment p j u v * ways p k v ≤ P p n := by
  exact Nat.le_trans
    (Nat.mul_le_mul_right _ (segment_mul_le p i j (fun _ => 0) u v))
    (P_ge_through h v)

/-- Every nonempty product at the optimal length uses shortest paths on both sides.
A strictly shorter segment would yield a forbidden shorter tower transfer. -/
theorem shortest_parts {p n k l : Nat} (h : shortest p n (k + l)) (u : State n)
    (hk : 0 < segment p k (fun _ => 0) u) (hl : 0 < ways p l u) :
    (∀ i, i < k → segment p i (fun _ => 0) u = 0) ∧
    (∀ j, j < l → ways p j u = 0) := by
  have early (i j : Nat) (hlt : i + j < k + l) :
      segment p i (fun _ => 0) u * ways p j u ≤ 0 := by
    exact Nat.le_trans (ways_through p i j (fun _ => 0) u)
      (Nat.le_of_eq (h.2 (i + j) hlt))
  constructor
  · intro i hi
    exact Nat.eq_zero_of_not_pos (fun hpos =>
      Nat.not_lt_of_ge (early i l (by omega)) (Nat.mul_pos hpos hl))
  · intro j hj
    exact Nat.eq_zero_of_not_pos (fun hpos =>
      Nat.not_lt_of_ge (early k j (by omega)) (Nat.mul_pos hk hpos))

end Hanoi
end
