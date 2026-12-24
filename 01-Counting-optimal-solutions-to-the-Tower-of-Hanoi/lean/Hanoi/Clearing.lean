module
public import HanoiAllExact

/-!
# The central move of every shortest transfer

The rules are those of the Frame–Stewart proof. Cutting at the first
move of the largest disk leaves a clearing on the left. If the same disk
moved again, the reversed suffix would already pay for a second clearing
and an extra move. The minimum transfer length excludes that possibility.
-/

@[expose] public section
namespace Hanoi

variable {n p : Nat}

/-- Retrace the very same moves, with their original sources as destinations. -/
def retrace (c : Board n p) : List (Move n p) → List (Move n p)
  | [] => []
  | (d, t) :: ms => retrace (place c d t) ms ++ [(d, c d)]

theorem retrace_spec (c : Board n p) (ms : List (Move n p)) (h : LegalPath c ms) :
    LegalPath (run c ms) (retrace c ms) ∧
    run (run c ms) (retrace c ms) = c ∧ (retrace c ms).length = ms.length := by
  induction ms generalizing c with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, t⟩ := m
    obtain ⟨first, tail⟩ := h
    obtain ⟨back, last, len⟩ := ih _ tail
    have undo : Legal (place c d t) (d, c d) := by
      refine ⟨by simpa [place] using first.1.symm, ?_⟩
      intro i hi
      have ne : i ≠ d := Fin.ne_of_lt hi
      simpa [place, ne] using (first.2 i hi).symm
    simp only [retrace, run, legalPath_append, run_append, last, List.length_append,
      List.length_cons, List.length_nil, len]
    refine ⟨⟨back, undo, trivial⟩, ?_, trivial⟩
    funext i
    by_cases eq : i = d <;> simp [place, eq]

private theorem tower_price (hp : 3 ≤ p) (n : Nat) :
    TowerLowerBound n p (frameStewart p n) :=
  fun a b ab => (frame_stewart_exact p n hp a b ab).2

/-- Any path starting at a tower that moves its largest disk pays for
at least one full clearing and the move itself. -/
private theorem departure_price (hp : 3 ≤ p) {s : Fin p} {ms : List (Move (n+1) p)}
    (legal : LegalPath (fun _ => s) ms) (visit : Essential.Visits ms (Fin.last n)) :
    frameStewart p (n+1) + 1 ≤ 2 * ms.length := by
  obtain ⟨q, l, ne, ev, cost⟩ := first_departure_charged (Fin.last n) s ms legal
    visit (fun _ => true) (fun _ _ => rfl)
  have lb := tower_bound_at_evacuation ne ev (tower_price hp (n+1))
  simp at cost
  omega

private theorem clearing_optimal (hp : 3 ≤ p) {s d : Fin p} (ne : s ≠ d)
    {xs : List (Move n p)} (legal : LegalPath (fun _ => s) xs)
    (finish : Evacuated (fun a => a ≠ s ∧ a ≠ d) (run (fun _ => s) xs))
    (price : 2 * xs.length + 1 = frameStewart p (n+1)) :
    Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) xs ∧
    xs.length = evacuationDistance n s d := by
  have bound (k : Nat) (feasible : EvacuationLength n s d k) : xs.length ≤ k := by
    have lb := tower_bound_at_evacuation ne feasible (tower_price hp (n+1))
    omega
  have hd := evacuationDistance_spec (show EvacuationLength n s d xs.length from
    ⟨xs, legal, finish, rfl⟩)
  exact ⟨⟨legal, finish, fun ys hy ey => bound _ ⟨ys, hy, ey, rfl⟩⟩,
    Nat.le_antisymm (bound _ hd.1) hd.2⟩

/-- In every shortest tower transfer the largest disk moves only at the
central step, directly to the destination. On deleting it, the first
half and the retraced second half are shortest clearings of the two
end pegs. They meet at exactly the same configuration. -/
theorem shortest_clearing_halves (hp : 3 ≤ p) {s d : Fin p} (ne : s ≠ d)
    {ms : List (Move (n+1) p)} (legal : LegalPath (fun _ => s) ms)
    (finish : run (fun _ => s) ms = fun _ => d)
    (optimal : ms.length = frameStewart p (n+1)) :
    ∃ left right : List (Move (n+1) p),
      ms = left ++ (Fin.last n, d) :: right ∧
      (∀ m ∈ left ++ right, m.1 ≠ Fin.last n) ∧
      left.length = right.length ∧ left.length = evacuationDistance n s d ∧
      let front := belowMoves (Fin.last n) left
      let pivot := run (fun _ => s) front
      let back := retrace pivot (belowMoves (Fin.last n) right)
      front.length = left.length ∧ back.length = right.length ∧
      Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) front ∧
      Shortest (fun a => a ≠ d ∧ a ≠ s) (fun _ => d) back ∧
      run (fun _ => d) back = pivot := by
  let b := Fin.last n
  have visit : Essential.Visits ms b := by
    by_cases h : Essential.Visits ms b
    · exact h
    · have fixed := run_stationary (fun _ => s) b ms (fun m hm e => h ⟨m, hm, e⟩)
      rw [finish] at fixed
      exact False.elim (ne fixed.symm)
  obtain ⟨left, t, right, rfl, fixed⟩ := first_disk_move b ms visit
  obtain ⟨hl, hr⟩ := (legalPath_append ..).mp legal
  have still := run_stationary (fun _ => s) b left fixed
  have depart := (legalPath_append (fun _ => s) left [(b,t)]).mpr ⟨hl, hr.1, trivial⟩
  have lb := departure_price hp depart
    ⟨(b, t), List.mem_append_right _ List.mem_cons_self, rfl⟩
  rw [run_append, run] at finish
  simp only [List.length_append, List.length_cons, List.length_nil] at optimal lb
  have fixed' : ∀ m ∈ right, m.1 ≠ b := by
    intro m hm e
    obtain ⟨rev, hrev, _, len, visits⟩ := path_backwards_with_visits _ right hr.2
    rw [finish] at hrev
    have rb := departure_price hp hrev (visits b ⟨m, hm, e⟩)
    omega
  have td : t = d := by
    have last := run_stationary (place (run (fun _ => s) left) b t) b right fixed'
    rw [finish] at last
    simpa [place] using last.symm
  subst t
  let front := belowMoves b left
  let pivot := run (fun _ => s) front
  let tail := belowMoves b right
  obtain ⟨hf, endpoint⟩ := project_below b _ left hl
  change pivot = belowBoard b (run (fun _ => s) left) at endpoint
  have clear : Evacuated (fun a => a ≠ s ∧ a ≠ d) pivot := by
    rw [endpoint]
    intro i
    exact ⟨fun e => (hr.1.2 (belowIndex b i) i.isLt).1 (e.trans still.symm),
      (hr.1.2 (belowIndex b i) i.isLt).2⟩
  obtain ⟨ht, final⟩ := project_below b _ right hr.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ _, ← endpoint] at ht final
  rw [finish] at final
  obtain ⟨hb, meet, lengthBack⟩ := retrace_spec pivot tail ht
  change run pivot tail = fun _ => d at final
  rw [final] at hb meet
  have clear' : Evacuated (fun a => a ≠ d ∧ a ≠ s) (run (fun _ => d) (retrace pivot tail)) := by
    rw [meet]
    exact fun i => (clear i).symm
  have fl : front.length ≤ left.length := belowMoves_length_le b left
  have tl : tail.length ≤ right.length := belowMoves_length_le b right
  have lf := tower_bound_at_evacuation ne
    (show EvacuationLength n s d front.length from ⟨front, hf, clear, rfl⟩) (tower_price hp (n+1))
  have rt := tower_bound_at_evacuation ne.symm
    (show EvacuationLength n d s (retrace pivot tail).length from
      ⟨_, hb, clear', rfl⟩) (tower_price hp (n+1))
  have ⟨first, dist⟩ := clearing_optimal (n := n) hp ne (xs := front) hf clear (by omega)
  have second := (clearing_optimal (n := n) hp ne.symm hb clear' (by omega)).1
  refine ⟨left, right, rfl, ?_, by omega, by omega,
    show front.length = left.length by omega,
    show (retrace pivot tail).length = right.length by omega, first, second, meet⟩
  intro m hm
  exact (List.mem_append.mp hm).elim (fixed m) (fixed' m)

end Hanoi
end
