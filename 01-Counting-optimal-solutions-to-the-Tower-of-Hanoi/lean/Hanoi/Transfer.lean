module
public import Hanoi.Peak
public import Hanoi.PolynomialError
public import Hanoi.StageSize
public import Hanoi.LowerAverage
public import Hanoi.UpperAverage

/-!
Transfer strict rational bounds from four pegs to any fixed number of pegs.
The two endpoints of the interval in the lower bound exclude a fixed number
of offsets per four-peg copy. Their relative widths tend to zero.
-/

@[expose] public section
namespace Hanoi

/-- A threshold above a four-peg cut controls the corresponding peaks
eventually. For the lower limit it suffices to use the left endpoints. -/
theorem transfer_upper (recurrence : CountingRecurrence) {u : Bool} {p a b : Nat}
    (hp : 4 ≤ p) (hb : 0 < b) (h : ¬constantAbove (fourPeak u) a b)
    {c d : Nat} (hd : 0 < d) (gap : a*d < b*c) :
    ∃ K, ∀ k, K ≤ k → d * peak u p k ≤ c * 2^k * copies p k := by
  induction hp generalizing c d with
  | refl =>
    refine ⟨42, fun k hk => ?_⟩
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      _ = d * (b * peak u 4 k) := Nat.mul_left_comm ..
      _ ≤ d * (a * 2^k * copies 4 k) := Nat.mul_le_mul_left _ (four_peak_bound h k hk)
      _ = a*d * 2^k * copies 4 k := by ac_rfl
      _ ≤ b*c * 2^k * copies 4 k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt gap))
      _ = _ := by ac_rfl
  | @step p hp ih =>
    obtain ⟨M,s,hs⟩ := peak_step recurrence u hp
    have mid := ih (c := a+c) (d := b+d) (by omega) (by grind)
    exact upper_average (err := fun k => M*k^s) (by omega : 0 < b+d) hd
      (by grind : (a+c)*d < (b+d)*c) (copies_add hp) (copies_large hp)
      (copies_pos hp) hs (polynomial_error M s) mid

/-- Uniform lower bound on the portion of a stage reached by a witness
at offset i and distance l from the right endpoint of a four-peg stage. -/
def band (p i l c d : Nat) : Prop :=
  ∃ K, ∀ k, K ≤ k → ∀ r, i * copies p k ≤ r → r + l * copies p k ≤ width p k →
    c * 2^k * copies p k ≤ d * stageLog p k r

theorem transfer_lower (recurrence : CountingRecurrence) {p i l a b : Nat}
    (hp : 4 ≤ p) (hb : 0 < b)
    (initial : ∃ c d, 0 < d ∧ a*d < b*c ∧ band 4 i l c d) :
    ∃ c d, 0 < d ∧ a*d < b*c ∧ band p i l c d := by
  induction hp with
  | refl => exact initial
  | @step p hp ih =>
    obtain ⟨c,d,hd,hgap,h⟩ := ih
    obtain ⟨_,_,step⟩ := recurrence p hp
    refine ⟨a+c, b+d, by omega, by grind, ?_⟩
    exact lower_average (x := stageLog (p+1)) (y := stageLog p)
      (by omega : 0 < b+d) hd (by grind : (a+c)*d < (b+d)*c)
      (copies_add hp) (width_add (show 3 ≤ p from Nat.le_trans (by decide) hp)) (copies_large hp) (width_large (Nat.le_succ_of_le hp) (i+l))
      (width_large hp (i+l)) (fun k => (step k).1) h

/-- The four-peg witness at (j,i) propagates on an interval of offsets
at every sufficiently late stage for any fixed p. -/
theorem propagate_witness (recurrence : CountingRecurrence)
    (lengths : FourOptimalLengths) {p j i a b : Nat} (hp : 4 ≤ p)
    (hj : 42 ≤ j) (hi : i ≤ j+1) (hb : 0 < b)
    (h : 2^(a*2^j) < (fourCount j i)^b) :
    ∃ c d, 0 < d ∧ a*d < b*c ∧ band p i (j+1-i) c d := by
  apply transfer_lower recurrence hp hb
  obtain ⟨c,d,K,hd,hc,bound⟩ := four_margin (fourLower_of_lengths lengths) hj hi hb h
  refine ⟨c,d,hd,hc,K,fun k hk r hr hr' => ?_⟩
  rw [copies_four, Nat.mul_one] at hr
  rw [copies_four, Nat.mul_one, width_four] at hr'
  rw [copies_four, Nat.mul_one, stageLog, start_four]
  exact bound k hk r hr (by omega)

end Hanoi
end
