module
public import Hanoi.RecurrenceLengths

/-!
# Which disk splits can be optimal?

An affine support line of slope 2^k coincides with the minimum length
throughout stage k. Outside the stage the neighboring support lines force
a gap of at least half that slope. For a split both supports have the
same effective slope because the smaller tower moves twice.
-/

@[expose] public section
namespace Hanoi

private theorem support_line {p : Nat} (hp : 3 ≤ p) (k n : Nat) :
    frameStewart p (start p k) + n * 2^k ≤
      frameStewart p n + start p k * 2^k := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
  have base := frameStewart_cell i k 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Propagation.cost, Nat.mul_zero] at base
  rw [base, start_eq_propagation, Nat.mul_comm n, Nat.mul_comm (Propagation.start i k)]
  exact Propagation.plan_support i k (frameStewart_spec i n).1

private theorem boundary {p : Nat} (hp : 3 ≤ p) (k : Nat) :
    frameStewart p (start p (k+1)) + start p k * 2^k =
      frameStewart p (start p k) + start p (k+1) * 2^k := by
  rw [start_succ hp, (frameStewart_lengthFormula p hp).2.2 k _ (Nat.le_refl _),
    Nat.add_mul]
  omega

private theorem outside_gap {p k n : Nat} (hp : 3 ≤ p)
    (hout : n < start p k ∨ start p (k+1) < n) :
    2 * (frameStewart p (start p k) + n * 2^k) + 2^k ≤
      2 * (frameStewart p n + start p k * 2^k) := by
  rcases hout with h | h
  · cases k with
    | zero => rw [start_zero hp] at h; omega
    | succ k =>
      have prev := support_line hp k n
      have edge := boundary hp k
      have one := Nat.mul_le_mul_right (2^k) (show n+1 ≤ start p (k+1) from h)
      rw [Nat.succ_mul] at one
      rw [Nat.pow_succ, ← Nat.mul_assoc n, ← Nat.mul_assoc (start p (k+1))]
      omega
  · have next := support_line hp (k+1) n
    have edge := boundary hp k
    have one := Nat.mul_le_mul_right (2^k) (show start p (k+1)+1 ≤ n from h)
    rw [Nat.succ_mul] at one
    rw [Nat.pow_succ, ← Nat.mul_assoc n, ← Nat.mul_assoc (start p (k+1))] at next
    have := Nat.two_pow_pos k
    omega

/-- A split outside Equation (4) costs at least 2^k additional moves
when the full tower lies in stage k+1. -/
theorem frameStewart_split_gap {p k r u b : Nat} (hp : 3 ≤ p)
    (hr : r ≤ width (p+1) (k+1)) (he : u+b = start (p+1) (k+1) + r)
    (hmiss : ¬ ∃ i j, i ≤ width (p+1) k ∧ j ≤ width p (k+1) ∧ i+j = r ∧
      u = start (p+1) k + i ∧ b = start p (k+1) + j) :
    frameStewart (p+1) (u+b) + 2^k ≤
      2 * frameStewart (p+1) u + frameStewart p b := by
  have hp' : 3 ≤ p+1 := by omega
  have total := he
  rw [start_add hp] at total
  have outside : (u < start (p+1) k ∨ start (p+1) (k+1) < u) ∨
      (b < start p (k+1) ∨ start p (k+1+1) < b) := by
    apply Classical.byContradiction
    intro h
    have := start_succ hp' k
    have := start_succ hp (k+1)
    exact hmiss ⟨u - start (p+1) k, b - start p (k+1), by omega⟩
  have base := length_split frameStewart_lengthFormula hp
    (Nat.zero_le (width (p+1) k)) (Nat.zero_le (width p (k+1)))
  simp only [Nat.add_zero] at base
  rw [he, (frameStewart_lengthFormula _ hp').2.2 _ _ hr, base]
  have balance := congrArg (fun x => x * 2^k) total
  simp only [Nat.add_mul] at balance
  have l := support_line hp' k u
  have g := support_line hp (k+1) b
  rw [Nat.pow_succ, ← Nat.mul_assoc b, ← Nat.mul_assoc (start p (k+1))] at g
  rw [Nat.pow_succ, ← Nat.mul_assoc r]
  rcases outside with small | large
  · have := outside_gap hp' small
    omega
  · have := outside_gap hp large
    rw [Nat.pow_succ, ← Nat.mul_assoc b, ← Nat.mul_assoc (start p (k+1))] at this
    omega

/-- Every minimizing split has exactly the stage offsets of Equation (4). -/
theorem frameStewart_split_converse {p k r u b : Nat} (hp : 3 ≤ p)
    (hr : r ≤ width (p+1) (k+1)) (he : u+b = start (p+1) (k+1) + r)
    (hopt : frameStewart (p+1) (u+b) = 2 * frameStewart (p+1) u + frameStewart p b) :
    ∃ i j, i ≤ width (p+1) k ∧ j ≤ width p (k+1) ∧ i+j = r ∧
      u = start (p+1) k + i ∧ b = start p (k+1) + j := by
  apply Classical.byContradiction
  intro hmiss
  have := frameStewart_split_gap hp hr he hmiss
  have := Nat.two_pow_pos k
  omega

end Hanoi
end
