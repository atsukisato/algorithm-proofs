module
public import Hanoi.FourStructureSplit
public import Hanoi.FiveIndex

/-! The two final piles of a shortest four-peg clearing.
Disks are numbered from zero, so n is N in Appendix A. -/
@[expose] public section
namespace Hanoi.FourStructure

variable {n : Nat} {s d z Y : Fin 4}

private theorem increment (m : Nat) :
    frameStewart 4 (m+1) = frameStewart 4 m + 2^(FourTable.cell m).1 := by
  obtain ⟨e,h⟩ := FourTable.cell_spec m
  have inc := (frameStewart_lengthFormula 4 (by decide)).2.2
  have h₁ := inc _ _ (show (FourTable.cell m).2 ≤ width 4 (FourTable.cell m).1 by
    rw [width_four]; omega)
  have h₂ := inc _ _ (show (FourTable.cell m).2+1 ≤ width 4 (FourTable.cell m).1 by
    rw [width_four]; omega)
  rw [← e] at h₁
  rw [← Nat.add_assoc,← e,Nat.succ_mul] at h₂
  omega

theorem monotone {i j : Nat} (le : i ≤ j) :
    frameStewart 4 i ≤ frameStewart 4 j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [increment]; exact Nat.le_trans ih (Nat.le_add_right ..)

theorem start_cost (k : Nat) (h : 2 ≤ k) :
    2^k + 1 ≤ frameStewart 4 (triangle k) := by
  have inc := (frameStewart_lengthFormula 4 (by decide)).2.2 (k-1) 2
    (by rw [width_four]; omega)
  rw [start_four, Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)] at inc
  have base := monotone (triangle_mono (show 1 ≤ k-1 by omega))
  change frameStewart 4 1 ≤ _ at base
  rw [(frameStewart_lengthFormula 4 (by decide)).2.1] at base
  have e : triangle k = triangle (k-1) + k := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using triangle_succ (k-1)
  have := monotone (show triangle (k-1)+2 ≤ triangle k by omega)
  omega

private theorem level (large : 9 ≤ n) :
    3 ≤ (FourTable.cell n).1 ∧ triangle (FourTable.cell n).1 ≤ n := by
  obtain ⟨e,h⟩ := FourTable.cell_spec n
  rw [start_four] at e
  have hl : 3 ≤ (FourTable.cell n).1 := by
    apply Nat.le_of_not_lt
    intro lt
    have : triangle ((FourTable.cell n).1+1) ≤ 6 :=
      triangle_mono (show (FourTable.cell n).1+1 ≤ 3 by omega)
    rw [triangle_succ] at this
    omega
  exact ⟨hl,by omega⟩

/-- A complete tower on a single final peg would exceed the clearing budget. -/
private theorem two_bottoms (large : 9 ≤ n) (N : Fin n) (top : N.val + 1 = n)
    {ms : List (Move n 4)}
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s) ms)
    (cost : 2 * ms.length + 1 = frameStewart 4 (n+1)) :
    ∃ b, b < N ∧ Throughout (LargerAvoid b (run (fun _ => s) ms b)) (fun _ => s) ms := by
  obtain ⟨b,away,bottom⟩ := smallest_bottom (run (fun _ => s) ms) (by omega)
  refine ⟨b, ?_, larger_avoid_of_final_bottom short (short.evacuated b) away⟩
  apply Nat.lt_of_not_ge
  intro bad
  have ne := (short.evacuated N).1
  have same : run (fun _ => s) ms = fun _ => run (fun _ => s) ms N := by
    funext i
    obtain ⟨j,le,e⟩ := bottom i
    rw [show j = N by omega] at e
    exact e.symm
  have lb := (frame_stewart_exact 4 n (by decide) s _ ne.symm).2 ms short.legal same
  obtain ⟨k,h⟩ := level large
  have := Nat.le_trans (start_cost _ (by omega : 2 ≤ (FourTable.cell n).1)) (monotone h)
  rw [increment n] at cost
  omega

private theorem last_move (i : Fin n) (c : Board n 4) (ms : List (Move n 4))
    (h : run c ms i ≠ c i) :
    ∃ xs ys, ms = xs ++ (i,run c ms i) :: ys := by
  induction ms generalizing c with
  | nil => exact False.elim (h rfl)
  | cons m ms ih =>
    obtain ⟨j,t⟩ := m
    by_cases ne : run (place c j t) ms i ≠ place c j t i
    · obtain ⟨xs,ys,e⟩ := ih _ ne
      exact ⟨(j,t)::xs,ys,congrArg (List.cons (j,t)) e⟩
    · have eq := Classical.byContradiction (fun no => ne no)
      by_cases a : i = j
      · subst j
        exact ⟨[],ms,by simp [run,eq,place]⟩
      · exact False.elim (h (by simpa [run,place,a] using eq))

/-- At any move of the largest clearing disk to a peg other than s, its
source must be s. Swapping the two pegs on the prefix otherwise saves a move. -/
private theorem largest_from_source (N : Fin n) (top : N.val+1=n) (sz : s ≠ z)
    (xs ys : List (Move n 4))
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s) (xs ++ (N,z)::ys)) :
    run (fun _ => s) xs N = s := by
  let c := run (fun _ => s) xs
  obtain ⟨lx,step,ly⟩ := (legalPath_append ..).mp short.legal
  have diff : c N ≠ z := step.1
  apply Classical.byContradiction
  intro h
  have ns : c N ≠ s := h
  let swap := fun i : Fin 4 => if i = c N then z else if i = z then c N else i
  have inj : ∀ i j, swap i = swap j → i = j := by
    intro i j; unfold swap; split <;> split <;> grind
  obtain ⟨us,ok,stop,len⟩ := rename_pegs swap inj _ _ lx
  have start : swap ∘ (fun _ : Fin n => s) = fun _ => s := by
    funext i; simp [swap,ns.symm,sz]
  have finish : swap ∘ c = place c N z := by
    funext i
    by_cases e : i = N
    · subst i; simp [swap,place]
    · have pair : c i ≠ c N ∧ c i ≠ z := step.2 i (show i < N by omega)
      simp [swap,place,e,pair.1,pair.2]
  change run (swap ∘ (fun _ : Fin n => s)) us = swap ∘ c at stop
  rw [start,finish] at stop
  rw [start] at ok
  have saved := short.minimal (us ++ ys) ((legalPath_append ..).mpr ⟨ok,by rwa [stop]⟩)
    (by rw [run_append,stop]; simpa only [run_append,run,c] using short.evacuated)
  simp only [List.length_append,List.length_cons] at saved
  omega


/-- The first part of a clearing consumes all but half a stage increment
before the largest clearing disk leaves its peg. -/
private theorem tail_budget (N : Fin n) (top : N.val+1=n)
    (xs ys : List (Move n 4))
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s) (xs ++ (N,z)::ys))
    (cost : 2 * (xs ++ (N,z)::ys).length + 1 = frameStewart 4 (n+1))
    (base : run (fun _ => s) xs N = s) :
    2*(ys.length+1) ≤ 2^(FourTable.cell n).1 := by
  obtain ⟨before,step,_⟩ := (legalPath_append ..).mp short.legal
  obtain ⟨leg,eq⟩ := project_below N _ _ before
  have clear : EvacuationLength N.val s z (belowMoves N xs).length := by
    refine ⟨_,leg,?_,rfl⟩
    change Evacuated _ (run (belowBoard N (fun _ => s)) (belowMoves N xs))
    rw [eq]
    intro i
    simpa only [belowBoard,base] using step.2 (belowIndex N i) i.isLt
  have sz : s ≠ z := by simpa [base] using step.1
  have first := tower_bound_at_evacuation sz clear
    (show TowerLowerBound (N.val+1) 4 (frameStewart 4 (N.val+1)) from
      fun a b ne => (frame_stewart_exact 4 _ (by decide) a b ne).2)
  rw [top] at first
  rw [List.length_append,List.length_cons,increment n] at cost
  have := belowMoves_length_le N xs
  omega

private theorem price_large (large : 9 ≤ n) (N b : Fin n) (top : N.val+1=n)
    (few : N.val-b.val < (FourTable.cell n).1) :
    2*2^(FourTable.cell n).1+1 ≤ frameStewart 4 (b.val+3) := by
  let u := (FourTable.cell n).1
  obtain ⟨hu,edge⟩ : 3 ≤ u ∧ triangle u ≤ n := level large
  have e : triangle u = triangle (u-1) + u := by
    simpa [Nat.sub_add_cancel (show 1 ≤ u by omega)] using triangle_succ (u-1)
  have inc := (frameStewart_lengthFormula 4 (by decide)).2.2 (u-1) 3
    (by rw [width_four]; omega)
  rw [start_four] at inc
  have A := start_cost (u-1) (by omega)
  have B := monotone (show triangle (u-1)+3 ≤ b.val+3 by omega)
  have C : 2^u = 2^(u-1) * 2 := by
    simpa [Nat.sub_add_cancel (show 1 ≤ u by omega)] using Nat.pow_succ 2 (u-1)
  change 2*2^u+1 ≤ _
  omega

private theorem arrival_order (large : 9 ≤ n) (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    (b N : Fin n) (bn : b < N) (top : N.val+1=n)
    (pre xs ys : List (Move n 4))
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s)
      (pre ++ (N,z)::(xs ++ (b,Y)::ys)))
    (cost : 2 * (pre ++ (N,z)::(xs ++ (b,Y)::ys)).length + 1 = frameStewart 4 (n+1))
    (off : Throughout (LargerAvoid b Y) (fun _ => s) (pre ++ (N,z)::(xs ++ (b,Y)::ys)))
    (base : run (fun _ => s) pre N = s) : False := by
  let c := place (run (fun _ => s) pre) N z
  let tail := xs ++ (b,Y)::ys
  have budget := tail_budget N top pre _ short cost base
  rw [List.length_append,List.length_cons] at budget
  obtain ⟨_,step,ok⟩ := (legalPath_append ..).mp short.legal
  have beginAt (i : Fin n) (h : i < N) : c i ≠ s ∧ c i ≠ z := by
    simpa [c,place,Fin.ne_of_lt h,base] using step.2 i h
  have endAt (i : Fin n) : run c tail i ≠ s ∧ run c tail i ≠ d := by
    have h := short.evacuated i
    simpa only [c,tail,run_append,run] using h
  have next : Throughout (LargerAvoid b Y) c tail := (throughout_suffix _ _ _ _ off).2
  by_cases many : (FourTable.cell n).1 ≤ N.val-b.val
  · have high : ∀ i, b < i → i < N → c i = d := by
      intro i low hi
      have p := beginAt i hi
      have a : c i ≠ Y := (show LargerAvoid b Y c by
        cases eq : tail with
        | nil => rw [eq] at next; exact next
        | cons m ms => rw [eq] at next; exact next.1) i low
      omega
    have last : ∀ i, b < i → i < N → run c tail i = z := by
      intro i low _
      have p := endAt i
      have a : run c tail i ≠ Y := next.finish i low
      omega
    have q := four_intermediate_cost b N dz dy zy ok next high last
    simp only [List.countP_append,List.countP_cons,Fin.lt_irrefl,decide_false,
      Bool.false_eq_true,ite_false,Nat.add_zero] at q
    have m₁ := List.countP_le_length (p := fun a : Move n 4 => decide (b < a.1)) (l := xs)
    have m₂ := List.countP_le_length (p := fun a : Move n 4 => decide (b < a.1)) (l := ys)
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) many
    rw [show N.val-b.val=N.val-b.val-1+1 by omega,Nat.pow_succ] at p
    omega
  · let u := run c xs b
    obtain ⟨lx,arrive,ly⟩ := (legalPath_append _ xs ((b,Y)::ys)).mp ok
    obtain ⟨px,ex⟩ := project_below b _ _ lx
    obtain ⟨py,ey⟩ := project_below b _ _ ly
    rw [below_place_dropped b b (Nat.lt_irrefl _) _ _] at py ey
    have leg : LegalPath (belowBoard b c) (belowMoves b xs ++ belowMoves b ys) :=
      (legalPath_append ..).mpr ⟨px,by rwa [ex]⟩
    have first (i) : belowBoard b c i ≠ s ∧ belowBoard b c i ≠ z :=
      beginAt _ (Fin.lt_trans (show belowIndex b i < b from i.isLt) bn)
    have mid (i) : run (belowBoard b c) (belowMoves b xs) i ≠ u ∧
        run (belowBoard b c) (belowMoves b xs) i ≠ Y := by
      rw [ex]; exact arrive.2 _ (show belowIndex b i < b from i.isLt)
    have last (i) : run (belowBoard b c) (belowMoves b xs ++ belowMoves b ys) i ≠ s ∧
        run (belowBoard b c) (belowMoves b xs ++ belowMoves b ys) i ≠ d := by
      rw [run_append,ex,ey]
      simpa only [tail,run_append,run,belowBoard] using endAt (belowIndex b i)
    have q := four_late_essential sd sz sy dz dy zy arrive.1 first leg mid last
    have price := price_large large N b top (by omega)
    have h₁ := belowMoves_length_le b xs
    have h₂ := belowMoves_length_le b ys
    omega


/-- The bottom disk b of the pile away from N determines an optimal
split. This also locates the two arrivals and prices the moves between them. -/
theorem clearing_split (large : 9 ≤ n) (sd : s ≠ d) {ms : List (Move n 4)}
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s) ms)
    (cost : 2 * ms.length + 1 = frameStewart 4 (n+1)) :
    ∃ (b N : Fin n) (Y z : Fin 4) (xs ys zs : List (Move n 4)),
      ms = xs ++ (b,Y)::ys ++ (N,z)::zs ∧
      b < N ∧ N.val + 1 = n ∧ s ≠ Y ∧ d ≠ Y ∧ s ≠ z ∧ d ≠ z ∧ z ≠ Y ∧
      Throughout (LargerAvoid b Y) (fun _ => s) ms ∧
      run (fun _ => s) (xs ++ (b,Y)::ys) N = s ∧
      (∀ m ∈ xs, m.1 < b) ∧
      frameStewart 4 (n+1) = 2 * frameStewart 4 (b.val+1) + frameStewart 3 (n-b.val) ∧
      ys.countP (fun m => decide (b < m.1)) + 1 = 2^(N.val-b.val-1) ∧
      (∀ u : Fin 4, u ≠ Y → ∀ a : Board b.val 4, (∀ i, a i ≠ u ∧ a i ≠ Y) →
        ∀ us, LegalPath a us → run a us = belowBoard b (run (fun _ => s) (xs ++ (b,Y)::ys)) →
          (belowMoves b ys).length ≤ us.length) := by
  let N : Fin n := ⟨n-1, by omega⟩
  have top : N.val+1=n := by dsimp [N]; omega
  obtain ⟨b,bn,off⟩ := two_bottoms large N top short cost
  let z := run (fun _ => s) ms N
  let Y := run (fun _ => s) ms b
  have sz : s ≠ z := (short.evacuated N).1.symm
  have dz : d ≠ z := (short.evacuated N).2.symm
  have sy : s ≠ Y := (short.evacuated b).1.symm
  have dy : d ≠ Y := (short.evacuated b).2.symm
  have zy : z ≠ Y := off.finish N bn
  obtain ⟨pre,post,hN⟩ := last_move N (fun _ => s) ms sz.symm
  change ms = pre ++ (N,z)::post at hN
  have hm : (b,Y) ∈ ms := by
    obtain ⟨as,bs,h⟩ := last_move b (fun _ => s) ms sy.symm
    change ms = as ++ (b,Y)::bs at h
    rw [h]; exact List.mem_append_right _ List.mem_cons_self
  change Throughout (LargerAvoid b Y) (fun _ => s) ms at off
  rw [hN] at hm short cost off
  have base := largest_from_source N top sz pre post short
  rcases List.mem_append.mp hm with h|h
  · obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp h
    rw [e] at base short cost off hN
    refine ⟨b,N,Y,z,xs,ys,post,hN,bn,top,sy,dy,sz,dz,zy,by rw [hN]; exact off,base,?_⟩
    apply four_split_at_arrival sd sz sy dz dy zy b N bn top xs ys post short _ off base
    simp only [List.length_append,List.length_cons] at cost
    omega
  · rcases List.mem_cons.mp h with h|h
    · have : b = N := congrArg Prod.fst h
      omega
    obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp h
    rw [e] at short cost off
    exact False.elim (arrival_order large sd sz sy dz dy zy b N bn top pre xs ys short cost off base)

end Hanoi.FourStructure
end
