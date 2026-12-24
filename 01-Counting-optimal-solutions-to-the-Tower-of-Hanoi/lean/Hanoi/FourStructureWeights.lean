module
public import Hanoi.FourStructureMetric

/-! Uncapped deficits for a pile on Y. For a path starting with Y
and a second peg empty, a missing rank i saves at most its ordinary
weight, and strictly less above the active triangular boundary. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu FrameLevels IntervalBound

variable {n : Nat} {Y u : Fin 4}

noncomputable def raw (i : Nat) := frameStewart 4 (i+1) - frameStewart 4 i

private theorem full_triangle (l : Nat) : frameStewart 4 (tri l) = penalty l := by
  induction l with
  | zero => exact (frameStewart_lengthFormula 4 (by decide)).1
  | succ l ih =>
    have a := (frameStewart_lengthFormula 4 (by decide)).2.2 l (l+1)
      (by rw [width_four]; omega)
    rw [start_four] at a
    rw [penalty_step,← ih,tri_succ,Nat.add_assoc]
    exact a

theorem full_price (l e : Nat) (room : e ≤ l+1) :
    frameStewart 4 (tri l+e) = penalty l + e * 2^l := by
  have a := (frameStewart_lengthFormula 4 (by decide)).2.2 l e
    (by rw [width_four]; exact room)
  rw [start_four] at a
  rw [← full_triangle]
  exact a

theorem raw_level (v e : Nat) (slot : e ≤ v) : raw (tri v+e)=2^v := by
  unfold raw
  rw [Nat.add_assoc,full_price v _ (by omega),full_price v e (by omega),Nat.succ_mul]
  have := Nat.two_pow_pos v
  omega

theorem cap_raw (l i : Nat) : weight l i = min (2^l) (raw i) := by
  obtain ⟨v,e,rfl,fit,_⟩ := coordinates i
  rw [weight_at _ _ _ fit,raw_level _ _ fit]

theorem raw_high {l i : Nat} (hi : tri (l+1) ≤ i) : 2^l < raw i := by
  have h := cap_weight (l+1) hi
  rw [cap_raw,Nat.pow_succ] at h
  have := Nat.two_pow_pos l
  omega

theorem raw_sum (n : Nat) : rankSum raw n = frameStewart 4 n := by
  induction n with
  | zero => exact (frameStewart_lengthFormula 4 (by decide)).1.symm
  | succ n ih =>
    change rankSum raw n + raw n = _
    rw [ih,raw]
    have := monotone (show n ≤ n+1 by omega)
    omega

noncomputable def active (n : Nat) := (FourTable.cell n).1-1

theorem active_bounds (hn : 0 < n) :
    tri (active n+1) ≤ n ∧ n < tri (active n+2) := by
  obtain ⟨e,h⟩ := FourTable.cell_spec n
  rw [start_four] at e
  have h0 : 0 < (FourTable.cell n).1 := by
    apply Nat.lt_of_not_ge
    intro eq
    rw [show (FourTable.cell n).1=0 by omega] at e h
    change n=0+_ at e
    omega
  unfold active
  change _ ≤ n ∧ n < triangle _
  rw [show (FourTable.cell n).1-1+2 = (FourTable.cell n).1+1 by omega,triangle_succ]
  rw [Nat.sub_add_cancel h0]
  change triangle _ ≤ _ ∧ _
  omega

theorem half_mass (n : Nat) :
    frameStewart 4 (n+1) + 2*penalty (active n) =
      2*rankSum (weight (active n)) n + 1 := by
  by_cases zero : n=0
  · subst n
    have lev : active 0 = 0 := by
      unfold active; rw [cell_index (k:=0) (by decide) (by decide)]
    rw [lev,(frameStewart_lengthFormula 4 (by decide)).2.1]
    rfl
  obtain ⟨lo,hi⟩ := active_bounds (show 0<n by omega)
  let l := active n
  change tri (l+1) ≤ n at lo
  change n < tri (l+1+1) at hi
  obtain ⟨e,h⟩ := Nat.exists_eq_add_of_le lo
  rw [tri_succ (l+1)] at hi
  have a : frameStewart 4 (n+1) = penalty (l+1)+(e+1)*2^(l+1) := by
    rw [h,Nat.add_assoc,full_price _ _ (by omega)]
  have b : rankSum (weight l) n = penalty l + (l+1+e)*2^l := by
    rw [h,tri_succ,show tri l+l+1+e=tri l+(l+1+e) by omega,mass_tail]
  change frameStewart 4 (n+1) + 2*penalty l = 2*rankSum (weight l) n + 1
  rw [a,b,penalty_step]
  have := penalty_id l
  simp only [Nat.pow_succ,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc]
  omega

noncomputable def missing (c : Board n 4) (Y : Fin 4) (k : Nat) :=
  rankSum (fun i => if h : i<n then if c ⟨i,h⟩=Y then 0 else raw i else 0) k

theorem missing_succ (c : Board n 4) (Y : Fin 4) (i : Fin n) :
    missing c Y (i.val+1) = missing c Y i.val + if c i=Y then 0 else raw i.val := by
  simp only [missing,rankSum,dite_eq_left i.isLt]

theorem missing_restrict (c : Board n 4) (Y : Fin 4) (b : Fin n) :
    missing (belowBoard b c) Y b.val = missing c Y b.val := by
  apply sum_congr
  intro i h
  have hn : i<n := by omega
  simp [h,hn,belowBoard,belowIndex]
  rfl

theorem missing_fixed (c : Board n 4) (Y : Fin 4) (t k : Nat) (tk : t ≤ k) (kn : k ≤ n)
    (onPeg : ∀ i : Fin n, t ≤ i.val → i.val < k → c i=Y) :
    missing c Y k = missing c Y t := by
  induction tk with
  | refl => rfl
  | @step k le ih =>
    let i : Fin n := ⟨k,by omega⟩
    change missing c Y (i.val+1) = _
    rw [missing_succ, ite_eq_left (onPeg i le (Nat.lt_succ_self _)),Nat.add_zero]
    exact ih (by omega) (fun j hj lt => onPeg j hj (by omega))

theorem missing_upper (c : Board n 4) (Y : Fin 4) (k : Nat) :
    missing c Y k ≤ frameStewart 4 k := by
  rw [← raw_sum]
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    unfold missing at *
    rw [rankSum,rankSum]
    split <;> try split
    all_goals omega

theorem mass_cover (c : Board n 4) (Y : Fin 4) (l k : Nat) :
    rankSum (weight l) k ≤ pile l c Y k + missing c Y k ∨ n < k := by
  by_cases h : k ≤ n
  · left
    apply sum_coverage
    intro i hi
    have hn : i < n := by omega
    simp only [pegTerm,dite_eq_left hn]
    by_cases e : c ⟨i,hn⟩=Y <;> simp [e,cap_raw]; exact Nat.min_le_right ..
  · right; omega

/-- Equality in the uncapped estimate puts every missing rank below
the next triangular number. -/
theorem missing_cutoff (c : Board n 4) (Y : Fin 4) (l : Nat)
    (exactMass : pile l c Y n + missing c Y n ≤ rankSum (weight l) n)
    (b : Fin n) (off : c b ≠ Y) : b.val < tri (l+1) := by
  apply Nat.lt_of_not_ge
  intro high
  have strict : ∀ k, b.val < k → k ≤ n →
      rankSum (weight l) k < pile l c Y k + missing c Y k := by
    intro k hk kn
    induction k with
    | zero => omega
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      change rankSum (weight l) i.val + weight l i.val <
        pile l c Y (i.val+1) + missing c Y (i.val+1)
      rw [pile_succ,missing_succ]
      by_cases eq : i=b
      · rw [eq,ite_eq_right off,ite_eq_right off]
        have := raw_high high
        have := (mass_cover c Y l b.val).resolve_right (by omega)
        rw [cap_raw]; omega
      · have h := ih (show b.val < k by
          have : k ≠ b.val := fun h => eq (Fin.ext h)
          omega) (by omega)
        change rankSum (weight l) i.val < pile l c Y i.val + missing c Y i.val at h
        split <;> rw [cap_raw] <;> omega
  exact Nat.not_le_of_lt (strict n b.isLt (Nat.le_refl _)) exactMass

theorem deficit {c : Board n 4} {xs : List (Move n 4)} (uy : u ≠ Y)
    (free : ∀ i, c i ≠ u ∧ c i ≠ Y) (leg : LegalPath c xs) :
    frameStewart 4 (n+1) ≤ 2*(xs.length + missing (run c xs) Y n)+1 := by
  obtain ⟨back,hb,eb,nb⟩ := path_backwards _ _ leg
  have price := bousch_distance n (active n) _ _ Y u hb uy.symm
    (fun i => by rw [eb]; exact (free i).symm)
  have := (mass_cover (run c xs) Y (active n) n).resolve_right (by omega)
  have := half_mass n
  omega

end Hanoi.FourStructure
end
