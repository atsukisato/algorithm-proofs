module

/-!
Pass a strict upper bound on the normalized input through an averaging
recurrence. The count of copies absorbs the finite initial contribution.
-/

@[expose] public section
namespace Hanoi

/-- If the input is eventually bounded by a/b on its natural scale, any
strictly larger c/d eventually bounds the accumulated sequence. -/
theorem upper_average {D E x y err : Nat → Nat} {a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d) (hgap : a*d < b*c)
    (hD : ∀ k, D (k+1) = D k + E (k+1))
    (hLarge : ∀ k, k+1 ≤ D k) (hE : ∀ k, 0 < E k)
    (hstep : ∀ k, x (k+1) ≤ 2 * x k + y (k+1) + err (k+1))
    (herr : ∀ t, ∃ K, ∀ k, K ≤ k → t * err k ≤ 2^k)
    (hy : ∃ K, ∀ k, K ≤ k → b * y k ≤ a * 2^k * E k) :
    ∃ K, ∀ k, K ≤ k → d * x k ≤ c * 2^k * D k := by
  let B := 2*b*d
  let n := 2*(a*d)+1
  have hB : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) hb) hd
  have gap : n+1 ≤ 2*(b*c) := by
    unfold n
    omega
  obtain ⟨Ky, ky⟩ := hy
  obtain ⟨Ke, ke⟩ := herr B
  let K := max Ky Ke
  -- One unit in the numerator covers the new error at each step.
  have input (k : Nat) (hk : K ≤ k) :
      B * (y k + err k) ≤ 2^k * (n * E k) := by
    have bound : B * y k ≤ 2^k * (2*(a*d) * E k) := by
      calc
        B * y k = (2*d) * (b * y k) := by
          unfold B
          ac_rfl
        _ ≤ (2*d) * (a * 2^k * E k) :=
          Nat.mul_le_mul_left _ (ky k (Nat.le_trans (Nat.le_max_left _ _) hk))
        _ = 2^k * (2*(a*d) * E k) := by ac_rfl
    have small : B * err k ≤ 2^k * E k :=
      Nat.le_trans (ke k (Nat.le_trans (Nat.le_max_right _ _) hk))
        (Nat.le_mul_of_pos_right _ (hE k))
    unfold n
    rw [Nat.mul_add, Nat.succ_mul, Nat.mul_add]
    exact Nat.add_le_add bound small
  let M := B * x K
  have accum (k : Nat) (hk : K ≤ k) : B * x k ≤ 2^k * (n * D k + M) := by
    induction hk with
    | refl =>
      exact Nat.le_trans (Nat.le_add_left M (n * D K))
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    | @step j hKj ih =>
      calc
        B * x (j+1) ≤ B * (2 * x j + y (j+1) + err (j+1)) :=
          Nat.mul_le_mul_left B (hstep j)
        _ = 2 * (B * x j) + B * (y (j+1) + err (j+1)) := by
          rw [Nat.add_assoc, Nat.mul_add, Nat.mul_left_comm B 2]
        _ ≤ 2 * (2^j * (n * D j + M)) + 2^(j+1) * (n * E (j+1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 ih)
            (input _ (Nat.le_succ_of_le hKj))
        _ = 2^(j+1) * (n * D (j+1) + M) := by
          rw [hD, Nat.mul_add n, Nat.add_right_comm (n * D j) (n * E (j+1)) M,
            Nat.mul_add (2^(j+1)) (n * D j + M), Nat.pow_succ,
            Nat.mul_comm (2^j) 2, Nat.mul_assoc 2 (2^j) (n * D j + M)]
  -- The remaining unit of slack absorbs the accumulated initial value.
  refine ⟨max K M, fun k hk => ?_⟩
  have hm : M ≤ D k :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hk)
      (Nat.le_trans (Nat.le_succ _) (hLarge k))
  have absorb : n * D k + M ≤ 2*(b*c) * D k := by
    calc
      n * D k + M ≤ n * D k + D k := Nat.add_le_add_left hm _
      _ = (n+1) * D k := (Nat.succ_mul _ _).symm
      _ ≤ 2*(b*c) * D k := Nat.mul_le_mul_right _ gap
  apply Nat.le_of_mul_le_mul_left _ hB
  calc
    B * (d * x k) = d * (B * x k) := Nat.mul_left_comm _ _ _
    _ ≤ d * (2^k * (n * D k + M)) :=
      Nat.mul_le_mul_left d (accum k (Nat.le_trans (Nat.le_max_left _ _) hk))
    _ ≤ d * (2^k * (2*(b*c) * D k)) :=
      Nat.mul_le_mul_left d (Nat.mul_le_mul_left _ absorb)
    _ = B * (c * 2^k * D k) := by
      unfold B
      ac_rfl

end Hanoi
end
