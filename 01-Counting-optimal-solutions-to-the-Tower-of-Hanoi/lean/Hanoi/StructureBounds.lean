module
public import Hanoi.ThreeSchedule
public import Hanoi.RecurrenceLengths

/-!
# Essential paths in the counting argument

Equation (3) of Section 1 and its applications to blocks in Section 2.
Disk selection preserves order, with no restriction on the endpoints.
After projection only moves of the selected disks are charged.
-/

@[expose] public section
namespace Hanoi

/-- At the central move, a prefix of disk ranks occupies one auxiliary peg. -/
def CentralTower : Prop :=
  ∀ i, 4 ≤ i+3 → ∃ K, ∀ k, K ≤ k → ∀ r, r ≤ width (i+4) (k+1) →
    ∀ n, n+1 = start (i+4) (k+1) + r →
    ∀ {s d : Fin (i+4)}, s ≠ d →
    ∀ {ms : List (Move (n+1) (i+4))}, OptimalTransfer s d ms →
    ∃ (Y : Fin (i+4)) (b : Fin n), s ≠ Y ∧ d ≠ Y ∧
      ∀ j, run (fun _ => s) (ms.take (ms.length / 2)) j = Y ↔ j.val < b.succ.val

private theorem width_zero_aux {p : Nat} (hp : 3 ≤ p) : width p 0 = 1 := by
  have h := start_succ hp 0
  rw [start_one hp, start_zero hp, Nat.zero_add] at h
  exact h.symm

private theorem width_one_aux (i : Nat) : width (i+3) 1 = i+1 := by
  induction i with
  | zero => exact three_width 1
  | succ i ih =>
    change width (i+3+1) (0+1) = _
    rw [width_add (by omega : 3 ≤ i+3), width_zero_aux (by omega), ih]
    omega

/-- The first two stages suffice for the short-tower case in Equation (3). -/
theorem frameStewart_short_tower {p n : Nat} (hp : 3 ≤ p) (hn : n < p-1) :
    frameStewart p n ≤ 2*n := by
  obtain ⟨hz,ho,inc⟩ := frameStewart_lengthFormula p hp
  cases n with
  | zero => simp [hz]
  | succ n =>
    obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
    have h := inc 1 n (by rw [width_one_aux]; omega)
    rw [start_one hp, ho, Nat.pow_one, Nat.add_comm 1 n] at h
    omega


/-- Moving every disk at least once costs at least a quarter of a tower transfer. -/
theorem essential_path_bound {n p : Nat} (hp : 3 ≤ p) {c : Board n p}
    {ms : List (Move n p)} (h : LegalPath c ms) (hv : ∀ d, Essential.Visits ms d) :
    frameStewart p n ≤ 4 * ms.length := by
  obtain ⟨g, price, _, minimal⟩ := grosu_exact p n hp
  have lower := minimal c ms h hv
  split at price
  · rename_i small
    have := frameStewart_short_tower hp small
    omega
  · omega

/-- If the selected ranks use only pegs in S, renumber those pegs into q slots.
The cost lower bound applies to the moves of these ranks alone. -/
theorem essential_selected_work {n p k q : Nat} (hq : 3 ≤ q)
    {c : Board n p} {ms : List (Move n p)} (h : LegalPath c ms)
    (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (hv : ∀ i, Essential.Visits ms (f i))
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (stay : ∀ i a, Replay.AtPeg c ms (f i) a → S a) :
    frameStewart q k ≤ 4 * Replay.work (fun d => ∃ i, f i = d) ms := by
  obtain ⟨ys, ly, _, _, hit, _, obs, work, _⟩ := Replay.select_full f ord c ms h
  have ok : Throughout (fun b => ∀ i, S (b i)) (c ∘ f) ys := by
    apply throughout_of_prefixes
    intro us vs eq i
    exact stay i _ ((obs i _).mpr ⟨us, vs, eq, rfl⟩)
  obtain ⟨zs, lz, _, cost, seen⟩ := Essential.replay (id : Fin k → Fin k)
    (fun _ _ lt => lt) S σ inj _ ys ly ok
  have bound := essential_path_bound hq lz (fun i => seen i (hit i (hv i)))
  rw [← work _ (fun _ => Iff.rfl)]
  exact Nat.le_trans bound (Nat.mul_le_mul_left 4 cost)

/-- A block in which each selected disk moves, with all p pegs available. -/
theorem essential_projected_bound {n p k : Nat} (hp : 3 ≤ p)
    {c : Board n p} {ms : List (Move n p)} (h : LegalPath c ms)
    (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (hv : ∀ i, Essential.Visits ms (f i)) :
    frameStewart p k ≤ 4 * ms.length := by
  have lower := essential_selected_work hp h f ord hv (fun _ => True) id
    (fun _ _ _ _ eq => eq) (fun _ _ _ => trivial)
  exact Nat.le_trans lower (Nat.mul_le_mul_left 4 (Replay.work_le ms))

/-- Section 2, unselected intervals. Only the selected disks need to avoid Y.
The unused peg can still be used by all the other disks in the block. -/
theorem essential_off_peg_bound {n q k : Nat} (hq : 3 ≤ q)
    {c : Board n (q+1)} {ms : List (Move n (q+1))} (h : LegalPath c ms)
    (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (hv : ∀ i, Essential.Visits ms (f i))
    (Y : Fin (q+1)) (off : ∀ i, ¬ Replay.AtPeg c ms (f i) Y) :
    frameStewart q k ≤ 4 * ms.length := by
  cases q with
  | zero => omega
  | succ q =>
    have lower := essential_selected_work hq h f ord hv (· ≠ Y) (omitPeg Y)
      (fun _ _ => omit_inj) (fun i a ha e => off i (e ▸ ha))
    exact Nat.le_trans lower (Nat.mul_le_mul_left 4 (Replay.work_le ms))

/-- At a clearing endpoint, suppose every occupied peg has a bottom disk
at least as large as b. Before the first move of b we pay a clearing cost,
and afterwards all smaller disks must move again. Here b is indexed from
zero, so its label in the manuscript is b.val + 1. -/
theorem clearing_departure_bound {p n : Nat} (hp : 3 ≤ p)
    {s d : Fin p} {ms : List (Move n p)}
    (h : Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) ms)
    (b : Fin n) (bottom : ∀ i, ∃ j, b ≤ j ∧
      run (fun _ => s) ms j = run (fun _ => s) ms i) :
    2 * frameStewart p (b.val + 1) + 2 + frameStewart p b.val ≤ 4 * ms.length := by
  have moved : Essential.Visits ms b := by
    by_cases v : Essential.Visits ms b
    · exact v
    exact False.elim ((h.evacuated b).1
      (run_stationary (fun _ => s) b ms (fun a ha he => v ⟨a, ha, he⟩)))
  obtain ⟨xs, t, ys, rfl, first⟩ := first_disk_move b ms moved
  have leg := h.legal
  have cut : LegalPath (fun _ => s) (xs ++ [(b,t)]) :=
    ((legalPath_append _ (xs ++ [(b,t)]) ys).mp (by simpa using leg)).1
  obtain ⟨q, l, ne, ev, len⟩ := first_departure_charged b s _ cut
    ⟨(b,t), List.mem_append_right _ List.mem_cons_self, rfl⟩
    (fun _ => true) (fun _ _ => rfl)
  have low := tower_bound_at_evacuation ne ev
    (show TowerLowerBound (b.val+1) p (frameStewart p (b.val+1)) from
      fun a z az => (frame_stewart_exact p _ hp a z az).2)
  have live := all_smaller_move_after_first_departure s t b xs ys first leg bottom
  have tail := essential_projected_bound hp ((legalPath_append ..).mp leg).2.2
    (belowIndex b) (fun _ _ lt => lt) (fun i => live (belowIndex b i) i.isLt)
  simp at len
  simp only [List.length_append, List.length_cons]
  omega

/-- At any disk count in stage k, going back m steps saves at most m times
the current increment, even when the earlier count is in another stage. -/
theorem frameStewart_stage_slope {p k r : Nat} (hp : 3 ≤ p)
    (hr : r ≤ width p k) {t : Nat} (ht : t ≤ start p k + r) :
    frameStewart p (start p k + r) ≤ frameStewart p t + (start p k + r - t) * 2^k := by
  have inc := (frameStewart_lengthFormula p hp).2.2
  induction k generalizing r with
  | zero =>
    rw [start_zero hp, Nat.zero_add] at ht
    rw [inc _ _ hr, start_zero hp, Nat.pow_zero, Nat.mul_one]
    have earlier := inc 0 t (Nat.le_trans ht hr)
    rw [start_zero hp, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at earlier
    omega
  | succ k ih =>
    rw [inc _ _ hr]
    by_cases inside : start p (k+1) ≤ t
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le inside
      rw [inc _ a (by omega),
        show start p (k+1) + r - (start p (k+1) + a) = r-a by omega,
        Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      exact Nat.le_refl _
    · have early : t ≤ start p k + width p k := by rw [← start_succ hp]; omega
      have prev := ih (Nat.le_refl _) early
      rw [← start_succ hp] at prev
      have scale := Nat.mul_le_mul_left (start p (k+1) - t)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ k+1 by omega))
      rw [show start p (k+1) + r - t = start p (k+1) - t + r by omega, Nat.add_mul]
      omega

private theorem size_from_departure {q n k r m : Nat} (hq : 3 ≤ q)
    (stage : n+1 = start (q+1) (k+1) + r) (hr : r ≤ width (q+1) (k+1))
    (hm : m < n)
    (low : 2 * frameStewart (q+1) (m+1) + 4 + frameStewart (q+1) m ≤
      2 * frameStewart (q+1) (n+1)) :
    start q (k+1) ≤ 8 * (n-m) := by
  have hp : 3 ≤ q+1 := by omega
  have inc := (frameStewart_lengthFormula (q+1) hp).2.2
  have left := inc k _ (Nat.le_refl _)
  rw [← start_succ hp] at left
  have width_eq : width (q+1) k = start q (k+1) :=
    Nat.add_left_cancel ((start_succ hp k).symm.trans (start_add hq k))
  rw [width_eq] at left
  have last := inc _ _ hr
  have prev := frameStewart_stage_slope hp hr (t := m) (by omega)
  have curr := frameStewart_stage_slope hp hr (t := m+1) (by omega)
  rw [← stage] at last prev curr
  rw [show n+1-m = n-m+1 by omega, Nat.succ_mul, Nat.pow_succ] at prev
  rw [Nat.add_sub_add_right, Nat.pow_succ] at curr
  have scaled : start q (k+1) * 2^k ≤ (8 * (n-m)) * 2^k := by
    have extra := Nat.mul_le_mul_right (2^k) (show 1 ≤ n-m by omega)
    rw [Nat.one_mul] at extra
    rw [← Nat.mul_assoc (n-m)] at curr prev
    rw [Nat.mul_assoc]
    omega
  exact Nat.le_of_mul_le_mul_right scaled (Nat.two_pow_pos _)

/-- Equation (7). Select the smallest final bottom disk over occupied pegs.
On a shortest clearing, the peg of that disk has avoided all larger disks
throughout. The total tower consists of the n clearing disks and a new
largest disk. The selected disk has label b.val + 1 in the paper. -/
theorem clearing_large_group {q n k r : Nat} (hq : 3 ≤ q) (hn : 0 < n)
    {s d : Fin (q+1)} {ms : List (Move n (q+1))}
    (h : Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) ms)
    (cost : 2 * ms.length + 1 = frameStewart (q+1) (n+1))
    (stage : n+1 = start (q+1) (k+1) + r) (hr : r ≤ width (q+1) (k+1)) :
    ∃ b : Fin n,
      Throughout (LargerAvoid b (run (fun _ => s) ms b)) (fun _ => s) ms ∧
      start q (k+1) ≤ 8 * (n-b.val) := by
  obtain ⟨b, away, bottom⟩ := smallest_bottom (run (fun _ => s) ms) hn
  have lower := clearing_departure_bound (by omega) h b bottom
  exact ⟨b, larger_avoid_of_final_bottom h (h.evacuated b) away,
    size_from_departure hq stage hr b.isLt (by omega)⟩

end Hanoi
end
