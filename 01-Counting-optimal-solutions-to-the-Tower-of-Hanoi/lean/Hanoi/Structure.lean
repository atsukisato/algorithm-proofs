module
public import Hanoi.StructureFees

/-!
# The central tower for sufficiently large optimal transfers

An outside projection first bounds the number of larger disks. This
ensures that the lowest interval threshold lies below the chosen bottom
disk. Simultaneous projections then force a tower at the central move.
-/

@[expose] public section
namespace Hanoi

namespace Structure

private theorem outside_bound {q n : Nat} {b : Fin n} {s d Y : Fin (q+2)}
    {c : Board n (q+2)} {ms : List (Move n (q+2))}
    (hq : 3 ≤ q+1) (win : Window b s d Y c ms) :
    frameStewart (q+1) (n-b.val) ≤ 2*ms.length + 1 := by
  have proj := replay_middle Y [] (big b) (by simp) (big_sorted b) (by simp) c ms
    win.legal (by simpa using big_away win.off)
  have o := Outer.of_replay hq (h := 0) (by simp) proj
  have simple : Outer Y b 0 c (run c ms) ms.length := by
    simp only [List.length_nil] at o
    apply o.weaken
    have cost : movesOf (big b) ms ≤ ms.length := List.countP_le_length
    simpa [gatherCost,movesOf] using cost
  have h := Clears.bound hq (simple.clears hq win.sd win.sy win.dy win.stack
    win.finish win.off.finish)
  rwa [show n-(b.val+1)+0+1 = n-b.val by omega] at h

theorem charges (q : Nat) (hq : 4 ≤ q) :
    ∃ K, ∀ k, K ≤ k → SuffixCharges q k := by
  obtain ⟨K,hK⟩ := scales hq
  refine ⟨K,?_⟩
  intro k hk n r stage hr b low s a Y c ms win cost
  obtain ⟨d,scale⟩ := hK k hk
  cases q with
  | zero => omega
  | succ q =>
    have upper : n-b.val < start (q+1) (k+4*d) := by
      apply Nat.lt_of_not_ge
      intro large
      have limit := scale.exceeds hq (scale.price hq stage hr) large
      have proj := outside_bound (by omega : 3 ≤ q+1) win
      omega
    exact (scale.schedule hq stage hr low upper).paired (by omega) win cost

end Structure

/-- For each fixed peg count at least five, sufficiently large transfers
have a full initial tower of ranks at an auxiliary peg at the midpoint. -/
theorem centralTower : CentralTower :=
  Structure.centralTower_of_charges (fun i => Structure.charges (i+3))

end Hanoi
end
