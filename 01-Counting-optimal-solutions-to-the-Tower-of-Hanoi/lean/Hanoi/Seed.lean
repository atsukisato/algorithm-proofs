module
public import Hanoi.MarkClip
public import Hanoi.Five

/-! The four initial rows require tests at two finite word lengths. -/
@[expose] public section
namespace Hanoi

/-- At each seed size, count only words of length c in each nonempty
block. Test length c+1 away from the corresponding endpoint on each
timeline. Here c is the cap for the current size. -/
def SeedChecks : Prop :=
  ∀ n, 6 ≤ n → n ≤ 9 →
    let c := markCap n
    P 4 n = (seed n).p ∧
    ∀ s d a b, Quad s d a b →
      observed n s d (cyc d a b s c) = (seed n).t ∧
      (∀ i j k, Quad s i j k →
        observed n s d ((cyc s i j k c).reverse ++ cyc d a b s c) =
          (seed n).entry d a i) ∧
      ∀ T ∈ traces n s d, ∃ L : Timeline,
        T = hasPeg s :: (L ++ [hasPeg d]) ∧
        marks (hasPeg s :: L) (cyc d a b s (c+1)) = 0 ∧
        ∀ i j k, Quad s i j k →
          marks (L ++ [hasPeg d]) (cyc s i j k (c+1)).reverse = 0

private theorem observed_eq {n s d : Nat} {U V : MarkWord}
    (eq : ∀ T ∈ traces n s d, marks T U = marks T V) :
    observed n s d U = observed n s d V :=
  congrArg List.sum (List.map_congr_left eq)

/-- Endpoint clipping extends the finite seed tests to arbitrarily long cycles. -/
theorem seed_good (base : SeedChecks) (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 9) :
    Good n (seed n) := by
  obtain ⟨p, tests⟩ := base n lo hi
  refine ⟨p, ?_⟩
  intro s d a b quad r hr
  obtain ⟨t, entries, check⟩ := tests s d a b quad
  constructor
  · refine Eq.trans (observed_eq ?_) t
    intro T hT
    obtain ⟨L,rfl,right,_⟩ := check T hT
    exact marks_clip_right s d a b s r _ L hr right
  · intro i j k peg u hu
    refine Eq.trans (observed_eq ?_) (entries i j k peg)
    intro T hT
    obtain ⟨L,rfl,right,left⟩ := check T hT
    exact marks_clip_cycles s d i j k a b s u r _ L hu hr (left i j k peg) right

end Hanoi
end
