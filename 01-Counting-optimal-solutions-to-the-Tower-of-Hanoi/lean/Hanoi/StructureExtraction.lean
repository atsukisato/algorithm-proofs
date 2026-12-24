module
public import Hanoi.StructureOuter

/-! Converting the simultaneous projections to clearing charges.
With one extra disk, the outside path can continue through the entire
tail at unit cost per move by following any small disk outside Y. -/

@[expose] public section
namespace Hanoi.Structure

variable {q n j x R : Nat} {Y : Fin (q+2)} {b : Fin n} {c d : Board n (q+2)}

private theorem one_disk (a z : Board 1 (q+1)) : Reach a z 1 := by
  by_cases eq : a 0 = z 0
  · have h : a = z := by funext i; rw [show i = 0 by omega]; exact eq
    rw [h]
    exact (Reach.refl _).weaken (Nat.zero_le _)
  · refine ⟨[(0,z 0)],⟨⟨eq,fun i hi => by omega⟩,trivial⟩,?_,Nat.le_refl _⟩
    funext i
    simp [show i = 0 by omega, run, place]

private theorem follow {ms : List (Move n (q+2))}
    (legal : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (outside : Throughout (fun z => ∃ i, i ≤ b ∧ z i ≠ Y) c ms)
    (i : Fin n) (low : i ≤ b) (ne : c i ≠ Y) (z : Board 1 (q+1)) :
    Reach (joinRanks (j := 1) (fun _ => omitPeg Y (c i)) (onRemaining Y (big b) c))
      (joinRanks z (onRemaining Y (big b) (run c ms))) (ms.length + 1) := by
  induction ms generalizing c i with
  | nil => exact (one_disk _ _).above_fixed _
  | cons m ms ih =>
    obtain ⟨a,t⟩ := m
    by_cases high : b < a
    · have leg : LegalPath c [(a,t)] := ⟨legal.1,trivial⟩
      have av : Throughout (LargerAvoid b Y) c [(a,t)] := ⟨off.1,at_start off.2⟩
      have diff : i ≠ a := by omega
      have free := parked_free leg av low ne (by simp [Essential.Visits, Ne.symm diff])
      have pre := replay_parked (j := 1) Y _ (big b) (big_sorted b) c [(a,t)]
        leg (big_away av) free
      have same : place c a t i = c i := by simp [place,diff]
      have tail := ih legal.2 off.2 outside.2 i low (by rwa [same])
      rw [same] at tail
      exact (pre.trans tail).weaken (by simp [movesOf,mem_big,high]; omega)
    · obtain ⟨v,hv,ev⟩ := at_start outside.2
      have same : onRemaining Y (big b) c = onRemaining Y (big b) (place c a t) := by
        funext j
        have gt := mem_big.mp (List.get_mem (big b) j)
        have diff : (big b).get j ≠ a := by omega
        simp only [onRemaining,place,ite_eq_right diff]
      have pre := (one_disk (fun _ => omitPeg Y (c i))
        (fun _ => omitPeg Y (place c a t v))).above_fixed (onRemaining Y (big b) c)
      have pre' : Reach
          (joinRanks (j := 1) (fun _ => omitPeg Y (c i)) (onRemaining Y (big b) c))
          (joinRanks (fun _ => omitPeg Y (place c a t v)) (onRemaining Y (big b) (place c a t))) 1 :=
        by rw [← same]; exact pre
      exact (pre'.trans (ih legal.2 off.2 outside.2 v hv ev)).weaken (by simp; omega)

theorem follow_tail {ms : List (Move n (q+2))}
    (legal : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (outside : Throughout (fun z => ∃ i, i ≤ b ∧ z i ≠ Y) c ms) :
    Outer Y b 1 c (run c ms) (ms.length + 2) := by
  intro a z
  obtain ⟨i,low,ne⟩ := at_start outside
  have first := (one_disk a (fun _ => omitPeg Y (c i))).above_fixed (onRemaining Y (big b) c)
  exact (first.trans (follow legal off outside i low ne z)).weaken (by omega)

theorem Outer.clears {s t : Fin (q+2)} (hq : 3 ≤ q+1)
    (st : s ≠ t) (sy : s ≠ Y) (ty : t ≠ Y)
    (stack : ∀ i, b < i → c i = s) (last : Evacuated (fun a => a ≠ s ∧ a ≠ t) d)
    (off : LargerAvoid b Y d) (o : Outer Y b j c d x) :
    Clears (q+1) (n-(b.val+1)+j) x := by
  let A := omitPeg Y s
  let D := omitPeg Y t
  have ne : A ≠ D := fun e => st (omit_inj sy ty e)
  obtain ⟨P,hA,hD⟩ := spare_peg hq A D
  have r := o (fun _ => A) (fun _ => P)
  have begin : joinRanks (j := j) (fun _ => A) (onRemaining Y (big b) c) = fun _ => A := by
    funext i
    unfold joinRanks
    split
    · rfl
    · unfold onRemaining
      rw [stack _ (mem_big.mp (List.get_mem ..))]
  rw [begin] at r
  obtain ⟨ms,leg,fin,len⟩ := r
  rw [← big_len b,Nat.add_comm (big b).length j]
  refine ⟨A,D,ms.length,ne,⟨ms,leg,?_,rfl⟩,len⟩
  intro i
  rw [fin]
  unfold joinRanks
  split
  · exact ⟨hA,hD⟩
  · rename_i ge
    let a : Fin (big b).length := ⟨i.val-j,by omega⟩
    let v := (big b).get a
    have dy := off v (mem_big.mp (List.get_mem ..))
    exact ⟨fun e => (last v).1 (omit_inj dy sy e),fun e => (last v).2 (omit_inj dy ty e)⟩

private theorem filter_complement {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter (fun i => !P i)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : P a <;> simp [h] <;> omega

private theorem index_ge {n m : Nat} (f : Fin m → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (i : Fin m) : i.val ≤ (f i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have prev := ih (by omega)
    have lt := ord ⟨i,by omega⟩ ⟨i+1,hi⟩ (by simp [Fin.lt_def])
    exact Nat.lt_of_le_of_lt prev lt

theorem inner_clears {p t : Nat} {Y X : Fin p} (hp : 3 ≤ p) (yx : Y ≠ X) (b : Fin n)
    (a z : Board n p) (ev : ∀ i, i < b → a i ≠ Y ∧ a i ≠ X)
    (few : (band Y b R z).length ≤ t)
    (reach : Reach (belowBoard b a) (belowBoard b z) x) :
    Clears p (b.val-t) (x + gatherCost p R) := by
  let P := fun i : Fin b.val => decide (R ≤ i.val ∧ z (belowIndex b i) ≠ Y)
  let good := (List.finRange b.val).filter (fun i => !P i)
  have bad := below_card b P (band Y b R z) (by
    intro i hit
    have h := of_decide_eq_true hit
    exact mem_band.mpr ⟨h.1,Nat.le_of_lt i.isLt,h.2⟩)
  have enough : b.val-t ≤ good.length := by
    have sum := filter_complement P (List.finRange b.val)
    rw [List.length_finRange] at sum
    unfold good
    omega
  let f := fun i : Fin (b.val-t) => good.get (i.castLE enough)
  have sorted : good.Pairwise (· < ·) := (Replay.rank_order _).filter _
  have ord (i j : Fin (b.val-t)) (lt : i < j) : f i < f j :=
    List.pairwise_iff_getElem.mp sorted _ _ (i.castLE enough).isLt (j.castLE enough).isLt lt
  have fixed (i : Fin (b.val-t)) (hi : R ≤ i.val) : (belowBoard b z ∘ f) i = Y := by
    have mem : f i ∈ good := List.get_mem _ (i.castLE enough)
    have keep := (List.mem_filter.mp mem).2
    have ge := Nat.le_trans hi (index_ge f ord i)
    simpa [P,ge,belowBoard] using keep
  have small : Reach (belowBoard b a ∘ f) (belowBoard b z ∘ f) x := by
    obtain ⟨ms,leg,fin,len⟩ := reach
    obtain ⟨ys,h,e,l⟩ := project_selected f ord (fun _ => true) (fun _ => rfl) _ ms leg
    rw [fin] at e
    exact ⟨ys,h,e,Nat.le_trans l (Nat.le_trans List.countP_le_length len)⟩
  obtain ⟨ms,leg,fin,len⟩ := (small.trans (gather hp _ Y fixed)).back
  exact ⟨Y,X,ms.length,yx,⟨ms,leg,by rw [fin]; exact fun i => ev _ (f i).isLt,rfl⟩,len⟩

end Hanoi.Structure
end
