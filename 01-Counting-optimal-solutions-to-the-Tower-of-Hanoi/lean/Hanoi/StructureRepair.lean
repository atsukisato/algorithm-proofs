module
public import Hanoi.StructureReach

/-! Rearranging the larger outside disks of a selected interval.
The simulated path retains all ranks smaller than b. This allows a later
choice of any subset without changing the interval construction. -/

@[expose] public section
namespace Hanoi.Structure

variable {p q n R R₀ U : Nat}

theorem below_card (b : Fin n) (P : Fin b.val → Bool) (V : List (Fin n))
    (subset : ∀ i, P i → belowIndex b i ∈ V) :
    ((List.finRange b.val).filter P).length ≤ V.length := by
  let w := (List.finRange b.val).filter P
  have h : (w.map (belowIndex b)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ((Replay.rank_order b.val).filter P)
    intro a d lt e
    exact Nat.ne_of_lt lt (congrArg (@Fin.val n) e)
  have sub : w.map (belowIndex b) ⊆ V := by
    intro i hi
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hi
    exact subset _ (List.mem_filter.mp mem).2
  simpa [w] using h.length_le_of_subset sub

def lowWork (R : Nat) (ms : List (Move n p)) :=
  ms.countP (fun m => decide (m.1.val < R))

theorem project_low {b : Fin n} {ms : List (Move n p)} {c : Board n p}
    (legal : LegalPath c ms) (hr : R ≤ b.val) (base : Board b.val p) :
    Reach (patch R (belowBoard b c) base) (patch R (belowBoard b (run c ms)) base)
      (lowWork R ms) := by
  apply prefix_reach hr
  let f := fun i : Fin R => belowIndex b (i.castLE hr)
  exact project_selected f (fun _ _ h => h) (fun d => decide (d.val < R))
    (fun i => decide_eq_true i.isLt) c ms legal

theorem project_below_work (b : Fin n) {ms : List (Move n p)} {c : Board n p}
    (legal : LegalPath c ms) :
    Reach (belowBoard b c) (belowBoard b (run c ms)) (lowWork b.val ms) :=
  project_selected (belowIndex b) (fun _ _ h => h) (fun d => decide (d.val < b.val))
    (fun i => decide_eq_true i.isLt) c ms legal

noncomputable def repairCost (q R₀ U : Nat) :=
  2 * (gatherCost (q+1) R₀ + gatherCost q U)

/-- After gathering a prefix of ranks at Y, every disk that still has
to change position belongs to a small ordered subset on the other pegs. -/
private theorem repair {Y : Fin (q+2)} {b : Fin n}
    (hq : 3 ≤ q+1) (hr₀ : R₀ ≤ R) (hr : R ≤ b.val)
    (z : Board n (q+2)) (left right : Board b.val (q+2))
    (few : (band Y b R₀ z).length ≤ U)
    (lo : ∀ i : Fin b.val, i.val < R → left i = z (belowIndex b i) ∧ right i = z (belowIndex b i))
    (hi : ∀ i : Fin b.val, R ≤ i.val →
      (left i = Y ↔ z (belowIndex b i) = Y) ∧ (right i = Y ↔ z (belowIndex b i) = Y)) :
    Reach left right (repairCost (q+1) R₀ U) := by
  have hp : 3 ≤ q+2 := by omega
  let L := patch R₀ (fun _ => Y) left
  let D := patch R₀ (fun _ => Y) right
  have same (i : Fin b.val) : L i = Y ↔ D i = Y := by
    by_cases small : i.val < R₀
    · simp [L,D,patch,small]
    simp only [L,D,patch,small,ite_false]
    by_cases mid : i.val < R
    · rw [(lo i mid).1,(lo i mid).2]
    exact (hi i (by omega)).1.trans (hi i (by omega)).2.symm
  have count : ((List.finRange b.val).filter (fun i => decide (L i ≠ Y))).length ≤ U := by
    refine Nat.le_trans (below_card b _ _ ?_) few
    intro i h
    have ne : L i ≠ Y := of_decide_eq_true h
    have large : R₀ ≤ i.val := by
      apply Nat.le_of_not_lt
      intro small
      exact ne (by simp [L,patch,small])
    have ne' : left i ≠ Y := by simpa [L,patch,Nat.not_lt_of_ge large] using ne
    apply mem_band.mpr
    refine ⟨large,Nat.le_of_lt i.isLt,?_⟩
    by_cases mid : i.val < R
    · rwa [← (lo i mid).1]
    exact fun e => ne' ((hi i (by omega)).1.mpr e)
  have pre := gather_low hp (Nat.le_trans hr₀ hr) left Y
  have post := gather_low hp (Nat.le_trans hr₀ hr) right Y
  have change := rearrange_off hq Y L D same count
  exact ((pre.trans change).trans post.back).weaken (by unfold repairCost; rw [show q+1+1 = q+2 by rfl]; omega)

/-- Keep only the original moves below R. One repair at the selected
configuration restores the correct endpoints for every rank below b. -/
theorem selected_repair {Y : Fin (q+2)} {b : Fin n} {c : Board n (q+2)}
    {ms : List (Move n (q+2))} (hq : 3 ≤ q+1) (hr₀ : R₀ ≤ R) (hr : R ≤ b.val)
    (legal : LegalPath c ms) (sel : Selected Y b R R₀ U c ms) :
    Reach (belowBoard b c) (belowBoard b (run c ms))
      (lowWork R ms + repairCost (q+1) R₀ U) := by
  obtain ⟨held,xs,ys,rfl,few⟩ := sel
  obtain ⟨hx,hy⟩ := (legalPath_append ..).mp legal
  let z := run c xs
  let d := run z ys
  let L := patch R (belowBoard b z) (belowBoard b c)
  let D := patch R (belowBoard b z) (belowBoard b d)
  have self (v : Board b.val (q+2)) : patch R v v = v := by
    funext i; simp [patch]
  have left : Reach (belowBoard b c) L (lowWork R xs) := by
    simpa only [self] using project_low hx hr (belowBoard b c)
  have right : Reach D (belowBoard b d) (lowWork R ys) := by
    simpa only [d,z,self] using project_low hy hr (belowBoard b d)
  have bridge : Reach L D (repairCost (q+1) R₀ U) := by
    refine repair hq hr₀ hr z L D few ?_ ?_
    · intro i lt
      simp [L,D,patch,lt,belowBoard]
    · intro i ge
      have stable := held_stable legal held (belowIndex b i) ge
      rw [throughout_split] at stable
      have pre := stable.1.finish
      have post := stable.2.finish
      simp only [L,D,patch,Nat.not_lt_of_ge ge,ite_false]
      exact ⟨pre.symm,post.trans pre.symm⟩
  rw [run_append]
  exact ((left.trans bridge).trans right).weaken
    (by simp only [lowWork,List.countP_append]; omega)

end Hanoi.Structure
end
