module
public import Hanoi.StructureIntervals
public import Hanoi.PrefixGrowth

/-! Cost bounds for rearranging either a prefix or just the disks away
from a fixed peg. The bounds are uniform over all endpoint boards. -/

@[expose] public section
namespace Hanoi.Structure

variable {p q n j h R U : Nat}

noncomputable def gatherCost (p t : Nat) := t * (frameStewart p t + 1)

theorem gather (hp : 3 ≤ p) (c : Board n p) (P : Fin p)
    (endOn : ∀ i, h ≤ i.val → c i = P) :
    Reach c (fun _ => P) (gatherCost p h) := by
  cases p with
  | zero => omega
  | succ p =>
    apply Reach.weaken (gather_prefix_of_transfers hp h (frameStewart (p+1) h)
      _ n c P endOn) (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    intro j lt a b
    by_cases same : a = b
    · subst b
      exact (Reach.refl _).weaken (Nat.zero_le _)
    obtain ⟨ms,leg,fin,len⟩ := (frame_stewart_exact _ j hp _ _ same).1
    exact ⟨ms,leg,fin,len ▸ frameStewart_monotone hp (Nat.le_of_lt lt)⟩

theorem rearrange (hp : 3 ≤ p) (hj : j ≤ h) (c d : Board j p) :
    Reach c d (2 * gatherCost p h) := by
  let P : Fin p := ⟨0, by omega⟩
  have one := gather (h := h) hp c P (fun i hi => by omega)
  have two := gather (h := h) hp d P (fun i hi => by omega)
  exact (one.trans two.back).weaken (by omega)

def patch (h : Nat) (c d : Board n p) : Board n p :=
  fun i => if i.val < h then c i else d i

theorem prefix_reach {c d : Board n p} (hr : h ≤ n) (z : Board n p)
    (r : Reach (fun i : Fin h => c (i.castLE hr)) (fun i => d (i.castLE hr)) R) :
    Reach (patch h c z) (patch h d z) R := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  let base := fun i : Fin k => z (Fin.natAdd h i)
  have eq (a : Board (h+k) p) : joinRanks (fun i : Fin h => a (i.castLE hr)) base =
      patch h a z := by
    funext i
    by_cases lo : i.val < h
    · simp [joinRanks,patch,lo]
    · simp only [joinRanks,patch,lo,dite_false,ite_false,base]
      exact congrArg z (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt lo)))
  have result := r.above_fixed base
  rwa [eq,eq] at result

theorem gather_low (hp : 3 ≤ p) (hr : h ≤ n) (c : Board n p) (Y : Fin p) :
    Reach c (patch h (fun _ => Y) c) (gatherCost p h) := by
  have r := gather (h := h) hp (fun i : Fin h => c (i.castLE hr)) Y (fun _ _ => by omega)
  have a := prefix_reach (c := c) (d := fun _ => Y) hr c r
  simpa [show patch h c c = c by funext i; simp [patch]] using a

/-- Play a q-peg path on a scattered set of ranks. Every other disk
is parked on Y and hence cannot interfere with this path. -/
private theorem insert_off {Y : Fin (q+2)} {c : Board n (q+2)}
    {a : Board j (q+1)} {ms : List (Move j (q+1))}
    (f : Fin j → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (leg : LegalPath a ms) (atf : ∀ i, c (f i) = Replay.liftPeg Y (a i))
    (away : ∀ i, (∀ t, i ≠ f t) → c i = Y) :
    ∃ d, Reach c d ms.length ∧
      (∀ i, d (f i) = Replay.liftPeg Y (run a ms i)) ∧ (∀ i, (∀ t, i ≠ f t) → d i = Y) := by
  induction ms generalizing c a with
  | nil => exact ⟨c,Reach.refl _,atf,away⟩
  | cons m ms ih =>
    obtain ⟨i,t⟩ := m
    have step : Legal c (f i, Replay.liftPeg Y t) := by
      refine ⟨?_,?_⟩
      · change c (f i) ≠ Replay.liftPeg Y t
        rw [atf]
        exact fun e => leg.1.1 (Replay.lift_inj Y e)
      intro d hd
      change d < f i at hd
      change c d ≠ c (f i) ∧ c d ≠ Replay.liftPeg Y t
      rw [atf]
      by_cases inside : ∃ t, d = f t
      · obtain ⟨z,rfl⟩ := inside
        have lt : z < i := by
          by_cases e : z = i
          · subst z; omega
          by_cases h : i < z
          · have := ord i z h; omega
          omega
        rw [atf]
        exact ⟨fun e => (leg.1.2 z lt).1 (Replay.lift_inj Y e),
          fun e => (leg.1.2 z lt).2 (Replay.lift_inj Y e)⟩
      · rw [away d (fun t e => inside ⟨t,e⟩)]
        exact ⟨Ne.symm (Replay.lift_off Y _), Ne.symm (Replay.lift_off Y _)⟩
    let next := place c (f i) (Replay.liftPeg Y t)
    have map (z : Fin j) : next (f z) = Replay.liftPeg Y (place a i t z) := by
      by_cases eq : z = i
      · simp [eq,next,place]
      · have ne : f z ≠ f i := by
          by_cases lt : z < i
          · exact Fin.ne_of_lt (ord z i lt)
          exact Ne.symm (Fin.ne_of_lt (ord i z (by omega)))
        simp [next,place,ne,eq,atf]
    obtain ⟨d,reach,last,rest⟩ := ih leg.2 map (fun j hj => by
      simpa [next,place,hj i] using away j hj)
    have first : Reach c next 1 := ⟨[(f i, Replay.liftPeg Y t)],⟨step,trivial⟩,rfl,Nat.le_refl _⟩
    exact ⟨d,(first.trans reach).weaken (by simp; omega),last,rest⟩

theorem rearrange_off (hq : 3 ≤ q+1) (Y : Fin (q+2)) (c d : Board n (q+2))
    (same : ∀ i, c i = Y ↔ d i = Y)
    (few : ((List.finRange n).filter (fun i => decide (c i ≠ Y))).length ≤ U) :
    Reach c d (2 * gatherCost (q+1) U) := by
  let ranks := (List.finRange n).filter (fun i => decide (c i ≠ Y))
  have mem (i : Fin n) : i ∈ ranks ↔ c i ≠ Y := by simp [ranks]
  have away i (h : ∀ t, i ≠ ranks.get t) : c i = Y := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,eq⟩ := List.mem_iff_get.mp ((mem i).mpr ne)
    exact h t eq.symm
  have sorted : ranks.Pairwise (· < ·) := (Replay.rank_order n).filter _
  have ord (i j : Fin ranks.length) (lt : i < j) : ranks.get i < ranks.get j :=
    List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt lt
  have atf (i : Fin ranks.length) : c (ranks.get i) =
      Replay.liftPeg Y (onRemaining Y ranks c i) :=
    (Replay.lift_omit Y _ ((mem _).mp (List.get_mem _ i))).symm
  obtain ⟨ms,leg,last,len⟩ := rearrange hq few (onRemaining Y ranks c) (onRemaining Y ranks d)
  obtain ⟨z,reach,map,rest⟩ := insert_off ranks.get ord leg atf away
  have e : z = d := by
    funext i
    by_cases inside : ∃ t, i = ranks.get t
    · obtain ⟨t,rfl⟩ := inside
      rw [map,last]
      exact Replay.lift_omit Y _ (fun h => (mem _).mp (List.get_mem _ t) ((same _).mpr h))
    · have h t e := inside (Exists.intro t e)
      exact (rest i h).trans ((same i).mp (away i h)).symm
  subst z
  exact reach.weaken len

end Hanoi.Structure
end
