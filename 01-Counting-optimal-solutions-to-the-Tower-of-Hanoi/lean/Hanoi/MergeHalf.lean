module
public import Hanoi.MergeLists
public import Hanoi.MergeTrace

/-! A complete enumeration of the histories up to the largest move.
The parameters are the actual labeled moves, so multiplicity is preserved
even if two observed histories agree. -/
@[expose] public section
namespace Hanoi.Merge

theorem half_lists {n : Nat} (cut : Fin n) (small : 0 < cut.val) (s d y z : Fin 4)
    (q : Quad s d y z) :
    Lists (halves cut.val (n-cut.val) s d y z) (Half cut s d y z) (halfView cut s) := by
  have sy : s ≠ y := mt (congrArg Fin.val) q.2.2.2.2.2.1
  let c : Board n 4 := fun _ => s
  let v := front (n-cut.val) s d y z
  let k := fun L => schedules L (transferWord (n-cut.val) s d y z)
  have ok : avoid cut y c := fun _ _ => sy
  obtain ⟨leg,eq⟩ := front_spec (n-cut.val) s d y z q
  have step (u : List (Move cut.val 4)) (h : OptimalTransfer s y u) :
      Lists (k (view s u)) (Merges cut y c u v) (retained cut c) := by
    have r := merge_lists c u v ok h.1 leg
    unfold k
    rw [← eq]
    exact r
  have all := (trace_lists small s y sy).bind (k := k) (Q := fun u => Merges cut y c u v)
    (g := fun _ => retained cut c) step
  apply (all.map (fun L => L.map (requirePeg s))).image Prod.snd
  · intro xs
    constructor
    · rintro ⟨h,o,a,e⟩
      exact ⟨(belowMoves cut xs,xs),⟨a,h,o,rfl,e⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,⟨a,h,o,e,d⟩,rfl⟩
      change belowMoves cut x = u at e
      subst u
      exact ⟨h,o,a,d⟩
  · rintro ⟨u,x⟩ ⟨_,_,_,a,_⟩ ⟨v,y⟩ ⟨_,_,_,b,_⟩ (e : x = y)
    change belowMoves cut x = u at a
    change belowMoves cut y = v at b
    subst x
    rw [← a,← b]
  · exact fun _ _ => retained_view cut s _

end Hanoi.Merge
end
