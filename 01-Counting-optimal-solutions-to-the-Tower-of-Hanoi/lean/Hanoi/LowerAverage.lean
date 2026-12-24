module

/-! Propagate a lower bound across an interval of offsets by weighted averaging. -/

@[expose] public section
namespace Hanoi

/-- A uniform lower bound for the added slices gives an eventual lower bound
on the full stage at every smaller rational slope. -/
theorem lower_average {D E W V : Nat → Nat} {x y : Nat → Nat → Nat} {a b c d i l : Nat}
    (hb : 0 < b) (hd : 0 < d) (hgap : a*d < b*c)
    (hD : ∀ k, D (k+1) = D k + E (k+1)) (hW : ∀ k, W (k+1) = W k + V (k+1))
    (hLarge : ∀ k, k+1 ≤ D k)
    (hwide : ∃ K, ∀ k, K ≤ k → (i+l) * D k ≤ W k)
    (hwide' : ∃ K, ∀ k, K ≤ k → (i+l) * E k ≤ V k)
    (hstep : ∀ k r s, r ≤ W k → s ≤ V (k+1) → 2 * x k r + y (k+1) s ≤ x (k+1) (r+s))
    (hy : ∃ K, ∀ k, K ≤ k → ∀ s, i * E k ≤ s → s + l * E k ≤ V k →
      c * 2^k * E k ≤ d * y k s) :
    ∃ K, ∀ k, K ≤ k → ∀ r, i * D k ≤ r → r + l * D k ≤ W k →
      a * 2^k * D k ≤ b * x k r := by
  obtain ⟨J, hw⟩ := hwide
  obtain ⟨L, hv⟩ := hwide'
  obtain ⟨M, hslice⟩ := hy
  let K := max J (max L M)
  -- Charge the entire initial stage as a deficit.
  have bound : ∀ k, K ≤ k → ∀ r, i * D k ≤ r → r + l * D k ≤ W k →
      c * 2^k * D k ≤ d * x k r + c * 2^k * D K := by
    intro k hk
    induction hk with
    | refl => exact fun _ _ _ => Nat.le_add_left _ _
    | @step k hk ih =>
      intro r hr hr'
      change max J (max L M) ≤ k at hk
      have hw' := hw k (by omega)
      have hv' := hv (k+1) (by omega)
      rw [Nat.add_mul] at hw' hv'
      rw [hD k, Nat.mul_add] at hr
      rw [hD k, Nat.mul_add, hW k] at hr'
      -- Split the offset between the two admissible intervals.
      obtain ⟨t,s,rfl,ht,ht',hs,hs'⟩ : ∃ t s, r = t+s ∧
          i * D k ≤ t ∧ t + l * D k ≤ W k ∧
          i * E (k+1) ≤ s ∧ s + l * E (k+1) ≤ V (k+1) := by
        let t := min (W k - l * D k) (r - i * E (k+1))
        exact ⟨t, r-t, by omega, by omega, by omega, by omega, by omega⟩
      have step := hstep k t s (by omega) (by omega)
      calc
        c * 2^(k+1) * D (k+1)
            = 2 * (c * 2^k * D k) + c * 2^(k+1) * E (k+1) := by
              rw [hD k, Nat.mul_add, Nat.pow_succ]
              ac_rfl
        _ ≤ 2 * (d * x k t + c * 2^k * D K) + d * y (k+1) s :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (ih t ht ht')) (hslice _ (by omega) s hs hs')
        _ = d * (2 * x k t + y (k+1) s) + c * 2^(k+1) * D K := by
              rw [Nat.mul_add, Nat.mul_add, Nat.pow_succ]
              ac_rfl
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ step) _
  -- The integer gap between the cross products absorbs the fixed deficit.
  refine ⟨max K (b*c*D K), ?_⟩
  intro k hk r hr hr'
  have size : b*c*D K ≤ D k := Nat.le_trans (by omega) (hLarge k)
  have gap : a*d*D k + b*c*D K ≤ b*c*D k := calc
    _ ≤ a*d*D k + D k := Nat.add_le_add_left size _
    _ = (a*d+1)*D k := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hgap
  apply Nat.le_of_mul_le_mul_left _ hd
  apply Nat.le_of_add_le_add_right (b := b * (c * 2^k * D K))
  calc
    _ = (a*d*D k + b*c*D K) * 2^k := by rw [Nat.add_mul]; ac_rfl
    _ ≤ b*c*D k * 2^k := Nat.mul_le_mul_right _ gap
    _ = b * (c * 2^k * D k) := by ac_rfl
    _ ≤ b * (d * x k r + c * 2^k * D K) :=
      (Nat.mul_le_mul_left_iff hb).mpr (bound k (by omega) r hr hr')
    _ = _ := by rw [Nat.mul_add]; ac_rfl

end Hanoi
end
