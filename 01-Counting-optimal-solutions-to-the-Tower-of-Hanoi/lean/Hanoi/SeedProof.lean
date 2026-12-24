module
public import Hanoi.SeedLabels
public import Hanoi.SeedNumbers

/-! Apply the certified finite counts after permuting the physical labels.
The two equalities at lengths c and c+1 eliminate any additional mark
away from the corresponding endpoint. -/

@[expose] public section
namespace Hanoi
namespace SeedProof

private theorem six_orders {i j k : Nat} (q : Quad 0 i j k) :
    (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 3 ∧ k = 2) ∨
    (i = 2 ∧ j = 1 ∧ k = 3) ∨ (i = 2 ∧ j = 3 ∧ k = 1) ∨
    (i = 3 ∧ j = 1 ∧ k = 2) ∨ (i = 3 ∧ j = 2 ∧ k = 1) := by
  unfold Quad at q
  have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> simp <;> omega

private def run (n t : Nat) (w : MarkWord) := walk n t 0 (bitword n 0 1 w)

private theorem standard {n t c : Nat} (h : check n t c = true)
    {a b i j k : Nat} (q : Quad 0 1 a b) (r : Quad 0 i j k) :
    run n t [] = (seed n).p ∧
    run n t (cyc 1 a b 0 c) = (seed n).t ∧
    run n t (cyc 1 a b 0 (c+1)) = (seed n).t ∧
    run n t ((cyc 0 i j k c).reverse ++ cyc 1 a b 0 c) = (seed n).entry 1 a i ∧
    run n t (cyc 0 i j k (c+1)).reverse = run n t (cyc 0 i j k c).reverse := by
  have order : checkOrder n t c a b = true := by
    rw [check, Bool.and_eq_true] at h
    have e : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) := by unfold Quad at q; omega
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.1
    · exact h.2
  simp only [checkOrder, Bool.and_eq_true, beq_iff_eq] at order
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,z⟩,z'⟩,o1⟩,o2⟩,o3⟩,o4⟩,o5⟩,o6⟩ := order
  refine ⟨p,z,z',?_⟩
  rcases six_orders r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact o1
  · exact o2
  · exact o3
  · exact o4
  · exact o5
  · exact o6

private theorem normalized {n c : Nat} (hn : 0 < n)
    (verified : check n (FourTable.steps n) c = true)
    {s d a b i j k : Nat} (q : Quad s d a b) (r : Quad s i j k) :
    P 4 n = (seed n).p ∧
    observed n s d (cyc d a b s c) = (seed n).t ∧
    observed n s d (cyc d a b s (c+1)) = (seed n).t ∧
    observed n s d ((cyc s i j k c).reverse ++ cyc d a b s c) = (seed n).entry d a i ∧
    observed n s d (cyc s i j k (c+1)).reverse = observed n s d (cyc s i j k c).reverse := by
  obtain ⟨hs,hd,ha,hb,sd,_⟩ := id q
  obtain ⟨_,hi,hj,hk,_⟩ := id r
  have q' := inverse_quad hs hd sd q
  rw [inverse_dst sd] at q'
  have main := standard verified q' (inverse_quad hs hd sd r)
  rw [entry_eq hs hd sd ha hi] at main
  have right (l : Nat) := cycle_eq hs hd sd hd ha hb hs n l
  have left (l : Nat) := cycle_eq hs hd sd hs hi hj hk n l
  simp only [inverse_src s d, inverse_dst sd] at right left
  rw [← observed_empty n s d]
  have append (x y : MarkWord) : bitword n s d (x ++ y) = bitword n s d x ++ bitword n s d y :=
    List.map_append
  have rev (x : MarkWord) : bitword n s d x.reverse = (bitword n s d x).reverse :=
    List.map_reverse
  simp only [observed_spec hn,append,rev,right,left]
  simpa only [run,bitword,List.map_reverse,List.map_append,List.map_nil] using main

theorem checked_row {n c : Nat} (hn : 0 < n)
    (verified : check n (FourTable.steps n) c = true) :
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
          marks (L ++ [hasPeg d]) (cyc s i j k (c+1)).reverse = 0 := by
  have fixed : Quad 0 1 2 3 := by unfold Quad; decide
  refine ⟨(normalized hn verified fixed fixed).1,?_⟩
  intro s d a b q
  obtain ⟨_,t,t',_⟩ := normalized hn verified q q
  refine ⟨t,fun _ _ _ r => (normalized hn verified q r).2.2.2.1,?_⟩
  intro T hT
  obtain ⟨L,rfl⟩ := trace_ends hn s d hT
  refine ⟨L,rfl,right_zero hn (t.trans t'.symm) hT,?_⟩
  intro i j k r
  exact left_zero hn (normalized hn verified q r).2.2.2.2.symm hT

end SeedProof

theorem seed_checks : SeedChecks := by
  intro n lo hi
  exact SeedProof.checked_row (by omega) (SeedProof.finite_checks n lo hi)

end Hanoi
end
