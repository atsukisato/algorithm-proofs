module
public import Hanoi.FourStructureProjection

/-! Equality in the small-disk budget forces the marked path to have
no remaining disk on the intermediate peg. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu FrameLevels IntervalBound

variable {n : Nat} {Y s z d u : Fin 4}

theorem split_size (large : 9 ≤ n) (b N : Fin n) (bn : b < N) (top : N.val+1=n)
    (eq : frameStewart 4 (n+1) = 2 * frameStewart 4 (b.val+1) + frameStewart 3 (n-b.val)) :
    let r := N.val-b.val-1
    2 ≤ r ∧ tri r ≤ b.val+1 ∧ active b.val ≤ r ∧ active b.val+1 < 2^r := by
  obtain ⟨e,h⟩ := FourTable.cell_spec (n+1)
  let k := (FourTable.cell (n+1)).1
  have lower : 4 ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    have hi : triangle (k+1) ≤ 10 := triangle_mono (show k+1 ≤ 4 by omega)
    rw [triangle_succ] at hi
    rw [start_four] at e
    change n+1=triangle k+_ at e
    change _ ≤ k at h
    omega
  have hk : k-1+1=k := by omega
  have atStage : b.val+1+(n-b.val) = start 4 (k-1+1) + (FourTable.cell (n+1)).2 := by
    rw [hk,show b.val+1+(n-b.val)=n+1 by omega]
    exact e
  have optimal : frameStewart 4 (b.val+1+(n-b.val)) =
      2 * frameStewart 4 (b.val+1) + frameStewart 3 (n-b.val) := by
    rw [show b.val+1+(n-b.val)=n+1 by omega]; exact eq
  obtain ⟨i,j,hi,hj,_,small,big⟩ := frameStewart_split_converse (by decide : 3 ≤ 3)
    (by rw [hk,width_four]; exact Nat.le_succ_of_le h) atStage optimal
  rw [width_four] at hi
  rw [three_width] at hj
  rw [start_four] at small
  rw [three_start,hk] at big
  let r := N.val-b.val-1
  have hr : 2 ≤ r := by dsimp [r]; omega
  have lo : tri r ≤ b.val+1 := by
    have h := triangle_mono (show r ≤ k-1 by dsimp [r]; omega)
    change triangle r ≤ _
    omega
  have prev : 0 < b.val := by
    have : 3 ≤ tri r := tri_mono (show 2 ≤ r from hr)
    omega
  have cut : active b.val ≤ r := by
    apply Nat.le_of_not_lt
    intro gt
    have p : triangle k ≤ b.val := Nat.le_trans
      (triangle_mono (show k ≤ active b.val+1 by dsimp [r] at gt; omega))
      (active_bounds prev).1
    have e := triangle_succ (k-1)
    rw [hk] at e
    omega
  have pow : r+1 < 2^r := by
    suffices ∀ j, 2 ≤ j → j+1 < 2^j from this r hr
    intro j hj
    induction hj with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  exact ⟨hr,lo,cut,show active b.val + 1 < 2^r by omega⟩

private theorem pile_cap_mono (c : Board n 4) (Y : Fin 4) {a r : Nat} (le : a ≤ r) :
    pile a c Y n ≤ pile r c Y n := by
  have point := Nat.pow_le_pow_right (by decide : 0 < 2) le
  suffices ∀ k, pile a c Y k ≤ pile r c Y k from this n
  intro k
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    unfold pile at *
    rw [rankSum,rankSum]
    simp only [pegTerm,cap_raw]
    split <;> try split
    all_goals omega

theorem suffix_price (b N : Fin n) (bn : b < N) {r : Nat} (count : r=N.val-b.val-1)
    (magnitude : tri r ≤ b.val+1) {c : Board n 4} {zs : List (Move n 4)}
    (cap : active b.val ≤ r) (sd : s ≠ d) (leg : LegalPath c zs)
    (finish : ∀ i, run c zs i ≠ s ∧ run c zs i ≠ d)
    (high : ∀ i, b < i → i < N → c i=d) :
    pile (active b.val) (belowBoard b c) d b.val + 2^r ≤ zs.length + 1 := by
  have price := bousch_distance n r _ _ d s leg sd.symm (fun i => (finish i).symm)
  have extra : ∀ e, b.val+1+e ≤ N.val →
      pile r c d (b.val+1+e) = pile r c d (b.val+1) + e*2^r := by
    intro e le
    induction e with
    | zero => simp
    | succ e ih =>
      let i : Fin n := ⟨b.val+1+e,by omega⟩
      have hit : c i=d := high i (show b.val < b.val+1+e by omega) (show b.val+1+e < N.val by omega)
      change pile r c d (i.val+1) = _
      rw [pile_succ,ite_eq_left hit,cap_weight r (show tri r ≤ i.val by dsimp [i]; omega),
        Nat.succ_mul,← Nat.add_assoc]
      exact congrArg (· + 2^r) (ih (by omega))
  have part := extra r (by omega)
  rw [show b.val+1+r = N.val by omega] at part
  have low := pile_cap_mono (belowBoard b c) d cap
  rw [pile_restrict,pile_restrict] at low
  rw [pile_restrict]
  have := pile_mono c r d (show b.val ≤ b.val+1 by omega)
  have := pile_mono c r d (show N.val ≤ n by omega)
  have := penalty_id r
  omega

theorem marked_tower {c : Board n 4} {xs : List (Move n 4)} {ls : List (Fin 4)}
    (uy : u ≠ Y) (leg : LegalPath c xs) (free : ∀ i, c i ≠ u ∧ c i ≠ Y)
    (spots : Spots Y c xs ls) (sep : Separated Y ls) (back : Returns d ls)
    (many : active n+1 < ls.length) (stop : Supported (run c xs) Y d)
    (budget : 2*(xs.length + pile (active n) (run c xs) d n)+1 ≤ frameStewart 4 (n+1)) :
    (∀ i, run c xs i=Y) ∧ frameStewart 4 (n+1) = 2*xs.length+1 := by
  have mass := half_mass n
  have cover := cover_piles (active n) _ stop
  have price : xs.length+penalty (active n) ≤ pile (active n) (run c xs) Y n := by omega
  have tight := tight_of_price uy leg free spots sep (by omega) price
  have all (i) : run c xs i=Y := by
    apply Classical.byContradiction
    intro h
    obtain ⟨b,last⟩ := outside_exists _ _ (show ∃ i, run c xs i ≠ Y from ⟨i,h⟩)
    exact Nat.not_le_of_lt many (marks_bound tight
      ⟨b,last,(stop b).resolve_left last.1⟩ spots sep back)
  have none : missing (run c xs) Y n = 0 :=
    missing_fixed _ _ 0 _ (Nat.zero_le _) (Nat.le_refl _) (fun i _ _ => all i)
  exact ⟨all,by simpa [none] using tight.exactCost⟩

end Hanoi.FourStructure
end
