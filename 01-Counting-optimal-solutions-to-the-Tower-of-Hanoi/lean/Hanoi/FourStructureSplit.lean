module
public import Hanoi.FourStructurePrice
public import Hanoi.FourLimits
public import Hanoi.StructureBounds

/-! The two bottom disks in an optimal four-peg clearing. -/
@[expose] public section
namespace Hanoi

variable {n : Nat} {s d z Y : Fin 4}

private theorem work_partition (b : Fin n) (xs : List (Move n 4)) :
    xs.countP (fun m => decide (m.1 ≤ b)) + xs.countP (fun m => decide (b < m.1)) =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.1 ≤ b
    · simp [h,show ¬ b < a.1 by omega]; omega
    · simp [h,show b < a.1 by omega]; omega

private theorem lower_count (b : Fin n) (xs : List (Move n 4)) :
    (belowMoves b xs).length ≤ xs.countP (fun m => decide (m.1 ≤ b)) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨i,p⟩ := a
    rw [belowMoves,List.countP_cons]
    split
    · simp [show i ≤ b by omega]; omega
    · omega

private theorem half_work (b : Fin n) {xs : List (Move n 4)}
    (leg : LegalPath (fun _ => s) xs) (seen : Essential.Visits xs b) :
    frameStewart 4 (b.val+1) + 1 ≤ 2 * xs.countP (fun m => decide (m.1 ≤ b)) := by
  obtain ⟨u,l,ne,ev,charge⟩ := first_departure_charged b s xs leg seen
    (fun i => decide (i ≤ b)) (fun _ h => decide_eq_true h)
  have price := tower_bound_at_evacuation ne ev
    (show TowerLowerBound (b.val+1) 4 (frameStewart 4 (b.val+1)) from
      fun a b ne => (frame_stewart_exact 4 _ (by decide) a b ne).2)
  omega

private theorem through_join {c : Board n 4} {xs ys : List (Move n 4)}
    {P : Board n 4 → Prop} (h : Throughout P c (xs ++ ys)) :
    Throughout P c xs ∧ Throughout P (run c xs) ys := by
  induction xs generalizing c with
  | nil =>
    exact ⟨by cases ys with | nil => exact h | cons _ _ => exact h.1,h⟩
  | cons m xs ih =>
    obtain ⟨a,b⟩ := ih h.2
    exact ⟨⟨h.1,a⟩,b⟩

/-- The disks strictly between the two final bottoms move on three pegs.
Count their cost only against moves of disks larger than the lower bottom. -/
theorem four_intermediate_cost (b N : Fin n) (sd : s ≠ d) (sy : s ≠ Y) (dy : d ≠ Y)
    {xs : List (Move n 4)} {c : Board n 4}
    (leg : LegalPath c xs) (off : Throughout (LargerAvoid b Y) c xs)
    (beginAt : ∀ i, b < i → i < N → c i = s)
    (endAt : ∀ i, b < i → i < N → run c xs i = d) :
    2^(N.val-b.val-1) ≤ xs.countP (fun m => decide (b < m.1)) + 1 := by
  let k := N.val-b.val-1
  let f : Fin k → Fin n := fun i => ⟨b.val+1+i.val, by dsimp [k] at i; omega⟩
  have low (i) : b < f i := by simp [f,Fin.lt_def]; omega
  have high (i) : f i < N := by simp [f,Fin.lt_def]; dsimp [k] at i; omega
  have ord (i j) (h : i < j) : f i < f j := Nat.add_lt_add_left h _
  obtain ⟨us,lu,eu,nu,ou⟩ := project_selected_throughout f ord (fun i => decide (b < i))
    (fun i => decide_eq_true (low i)) c xs leg (fun v => ∀ i, v i ≠ Y)
    (off.mono (fun _ h i => h _ (low i)))
  obtain ⟨vs,lv,ev,nv,_⟩ := Essential.replay (id : Fin k → Fin k) (fun _ _ h => h)
    (· ≠ Y) (omitPeg Y) (fun _ _ => omit_inj) _ us lu ou
  have start : omitPeg Y ∘ (c ∘ f) ∘ id = (fun _ => omitPeg Y s) :=
    funext fun i => congrArg _ (beginAt _ (low i) (high i))
  have stop : omitPeg Y ∘ (run c xs ∘ f) ∘ id = (fun _ => omitPeg Y d) :=
    funext fun i => congrArg _ (endAt _ (low i) (high i))
  rw [eu, start, stop] at ev
  rw [start] at lv
  have lb := (frame_stewart_exact 3 k (by decide) _ _
    (fun e => sd (omit_inj sy dy e))).2 vs lv ev
  rw [frameStewart_recurrence.1] at lb
  change 2^k ≤ _
  omega

private theorem two_options (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    (i : Fin 4) (is : i ≠ s) (iz : i ≠ z) : i = Y ∨ i = d := by omega

/-- Equality in the appendix lower bound. The parking disk b arrives
before the largest clearing disk N moves. Therefore it has not moved
previously, its split is minimizing, the intervening large moves have
their exact three-peg length, and the smaller moves form a shortest
path even with a free initial board avoiding the two specified pegs. -/
theorem four_split_at_arrival (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    (b N : Fin n) (bn : b < N) (top : N.val + 1 = n)
    (xs ys zs : List (Move n 4))
    (short : Shortest (fun p => p ≠ s ∧ p ≠ d) (fun _ => s)
      (xs ++ (b,Y)::ys ++ (N,z)::zs))
    (cost : 2 * (xs.length + ys.length + zs.length + 2) + 1 = frameStewart 4 (n+1))
    (off : Throughout (LargerAvoid b Y) (fun _ => s) (xs ++ (b,Y)::ys ++ (N,z)::zs))
    (base : run (fun _ => s) (xs ++ (b,Y)::ys) N = s) :
    let c := run (fun _ => s) (xs ++ (b,Y)::ys)
    (∀ m ∈ xs, m.1 < b) ∧
    frameStewart 4 (n+1) = 2 * frameStewart 4 (b.val+1) + frameStewart 3 (n-b.val) ∧
    ys.countP (fun m => decide (b < m.1)) + 1 = 2^(N.val-b.val-1) ∧
    (∀ u : Fin 4, u ≠ Y → ∀ a : Board b.val 4, (∀ i, a i ≠ u ∧ a i ≠ Y) →
      ∀ us, LegalPath a us → run a us = belowBoard b c →
        (belowMoves b ys).length ≤ us.length) := by
  let pre := xs ++ (b,Y)::ys
  let c := run (fun _ => s) pre
  let before := run (fun _ => s) xs
  let after := place before b Y
  obtain ⟨lpre,step,tail⟩ := (legalPath_append _ pre _).mp short.legal
  obtain ⟨lx,arrival,ly⟩ := (legalPath_append ..).mp lpre
  have touch : before b ≠ Y := arrival.1
  have preOff := ((through_join (xs := pre) off).1)
  have endOff : LargerAvoid b Y c := preOff.finish
  have split (i : Fin n) (h : i < N) : c i = Y ∨ c i = d := by
    have pair := step.2 i h
    exact two_options sd sz sy dz dy zy _ (fun e => pair.1 (e.trans base.symm)) pair.2
  have high (i : Fin n) (hi : b < i) (ne : i ≠ N) : c i = d :=
    (split i (by omega)).resolve_left (endOff i hi)
  have cb : c b = Y := by
    have h := @largest_visitor_stays n 4 (fun p => p ≠ s ∧ p ≠ d) (fun _ => s)
      (xs ++ [(b,Y)]) (ys ++ (N,z)::zs) b Y
      (by simpa [List.append_assoc] using short) ⟨sy.symm,dy.symm⟩
      (by simp [run_append,run,place]) (by simpa [List.append_assoc] using off)
    change run (fun _ => s) (xs ++ (b,Y)::ys) b = Y
    rw [run_append,run,run_stationary _ b ys (fun m hm => h m (List.mem_append_left _ hm))]
    simp [place]
  have clear : ∀ i, run (place c N z) zs i ≠ s ∧ run (place c N z) zs i ≠ d := by
    have e := short.evacuated
    rw [run_append,run] at e
    exact e
  have price (u : Fin 4) (uy : u ≠ Y) (a : Board b.val 4) (free : ∀ i, a i ≠ u ∧ a i ≠ Y)
      (us) (leg : LegalPath a us) (final : run a us = belowBoard b c) :
      frameStewart 4 (n+1) ≤ 4 * (us.length + zs.length) + 5 :=
    four_early_essential sd uy b N bn c cb step high free leg final tail clear
      (fun i hi => split i (Fin.lt_trans hi bn))
  obtain ⟨la,ea⟩ := project_below b after ys ly
  have reached : run (belowBoard b after) (belowMoves b ys) = belowBoard b c := by
    simpa only [c,pre,run_append,run,before,after] using ea
  have free (i) : belowBoard b after i ≠ before b ∧ belowBoard b after i ≠ Y := by
    have lt : belowIndex b i < b := i.isLt
    simpa [belowBoard,after,before,place,Fin.ne_of_lt lt] using arrival.2 _ lt
  have low := price _ touch _ free _ la reached
  have highCost := four_intermediate_cost b N sd sy dy lpre preOff
    (fun _ _ _ => rfl) (fun i hi lt => high i hi (Fin.ne_of_lt lt))
  simp only [pre,List.countP_append,List.countP_cons,Fin.lt_irrefl,decide_false,
    Bool.false_eq_true,ite_false,Nat.add_zero] at highCost
  have firstBound : frameStewart 4 (b.val+1) + 1 ≤
      2 * (xs.countP (fun m => decide (m.1 ≤ b)) + 1) := by
    have h := half_work (s := s) b (xs := xs ++ [(b,Y)]) ((legalPath_append ..).mpr
      ⟨lx,arrival,trivial⟩) ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩
    simpa using h
  have countX := work_partition b xs
  have countY := work_partition b ys
  have countZ := lower_count b ys
  have splitBound := frameStewart_recurrence.2.2.1 0 (b.val+1) (n-b.val) (by omega)
  rw [show b.val+1+(n-b.val)=n+1 by omega] at splitBound
  simp only [Nat.zero_add] at splitBound
  have three : frameStewart 3 (n-b.val) = 4 * 2^(N.val-b.val-1) - 1 := by
    rw [frameStewart_recurrence.1, show n-b.val = N.val-b.val-1+2 by omega, Nat.pow_add,
      Nat.mul_comm]
  have pos := Nat.two_pow_pos (N.val-b.val-1)
  have noB : ∀ m ∈ xs, m.1 ≠ b := by
    intro m hm e
    have := half_work b lx ⟨m,hm,e⟩
    omega
  have noHigh : ∀ m ∈ xs, m.1 < b := by
    intro m hm
    obtain ⟨us,vs,e⟩ := List.mem_iff_append.mp hm
    have valid := (legalPath_append ..).mp (e ▸ lx : LegalPath (fun _ => s) (us ++ m::vs))
    have still := larger_wait_for_departure _ b s us (fun _ _ => rfl) valid.1
      (fun a ha => noB a (e ▸ List.mem_append_left _ ha))
    have ne := noB m hm
    apply Classical.byContradiction
    intro h
    have lt : b < m.1 := by omega
    exact (valid.2.1.2 b lt).1 ((still b (Fin.le_refl _)).trans
      (still m.1 (by omega)).symm)
  refine ⟨noHigh, by omega, ?_, ?_⟩
  · have zero : xs.countP (fun m => decide (b < m.1)) = 0 := List.countP_eq_zero.mpr
      (fun m hm => by simp [Fin.not_lt.mpr (Fin.le_of_lt (noHigh m hm))])
    omega
  · intro u uy a free us leg final
    have := price u uy a free us leg final
    omega

end Hanoi
end
