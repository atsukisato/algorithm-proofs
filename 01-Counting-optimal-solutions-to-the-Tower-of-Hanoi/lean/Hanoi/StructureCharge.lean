module
public import Hanoi.StructureBounds

/-!
# Charging a shortest clearing after its first departure of the bottom disk

A pair of clearings on disjoint sets of moves can be tested directly against
the two support lines. In particular it is unnecessary to prove separately
that the split minimizes the Frame–Stewart recurrence or to identify the
largest rank in a selected subset.
-/

@[expose] public section
namespace Hanoi
namespace Structure

variable {p q n k : Nat}

private theorem support (hp : 3 ≤ p) (k n : Nat) :
    frameStewart p (start p k) + n * 2^k ≤
      frameStewart p n + start p k * 2^k := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
  have base := frameStewart_cell i k 0 (Nat.zero_le _)
  simp only [Nat.add_zero, Propagation.cost, Nat.mul_zero] at base
  rw [base, start_eq_propagation, Nat.mul_comm n, Nat.mul_comm (Propagation.start i k)]
  exact Propagation.plan_support i k (frameStewart_spec i n).1

/-- The two small-disk charges can concern different numbers of disks.
One extra unit in their combined rank count forces a whole stage increment. -/
theorem excess {r m u v : Nat} (hq : 3 ≤ q)
    (stage : n+1 = start (q+1) (k+1) + r) (hr : r ≤ width (q+1) (k+1))
    (extra : 2 * (n+1) + 1 ≤ m + u + 2 * v) :
    frameStewart (q+1) (n+1) + 2^k ≤
      frameStewart (q+1) m + frameStewart (q+1) u + frameStewart q v := by
  have hp : 3 ≤ q+1 := Nat.le_succ_of_le hq
  have base := length_split frameStewart_lengthFormula hq
    (Nat.zero_le (width (q+1) k)) (Nat.zero_le (width q (k+1)))
  simp only [Nat.add_zero] at base
  rw [stage, (frameStewart_lengthFormula _ hp).2.2 _ _ hr, base]
  rw [stage, start_add hq] at extra
  have bal := Nat.mul_le_mul_right (2^k) extra
  simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at bal
  have hm := support hp k m
  have hu := support hp k u
  have hv := support hq (k+1) v
  rw [Nat.pow_succ, ← Nat.mul_assoc v, ← Nat.mul_assoc (start q (k+1))] at hv
  rw [Nat.pow_succ, ← Nat.mul_assoc r]
  omega

/-- If a complete small tower is already on Y, deleting its later moves
preserves legality for every disk above the cut in rank. -/
private theorem freeze {b : Fin n} {Y : Fin p}
    {c : Board n p} {xs : List (Move n p)}
    (legal : LegalPath c xs) (off : Throughout (LargerAvoid b Y) c xs)
    (a : Board n p) (ha : ∀ j, a j = if b < j then c j else Y) :
    ∃ ys, LegalPath a ys ∧ (∀ j, run a ys j = if b < j then run c xs j else Y) ∧
      ys.length ≤ xs.length ∧
      (ys.length = xs.length → ∀ m ∈ xs, b < m.1) := by
  induction xs generalizing c a with
  | nil => exact ⟨[], trivial, ha, Nat.le_refl _, by simp⟩
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    by_cases hi : b < i
    · have start : c i ≠ Y := off.1 i hi
      have finish : t ≠ Y := by
        have h : LargerAvoid b Y (place c i t) := by
          cases xs with | nil => exact off.2 | cons _ _ => exact off.2.1
        simpa [place] using h i hi
      have step : Legal a (i,t) := by
        have ai : a i = c i := by simp [ha, hi]
        refine ⟨by rw [show (i,t).1 = i from rfl, ai]; exact legal.1.1, ?_⟩
        intro j hj
        change a j ≠ a i ∧ a j ≠ t
        rw [ha j, ai]
        split
        · exact legal.1.2 _ hj
        · exact ⟨Ne.symm start, Ne.symm finish⟩
      obtain ⟨ys,hy,he,hl,hf⟩ := ih legal.2 off.2 (place a i t) (by
        intro j
        by_cases eq : j = i
        · simp [eq, place, hi]
        · simp [place, eq, ha])
      refine ⟨(i,t)::ys, ⟨step,hy⟩, he, Nat.succ_le_succ hl, ?_⟩
      intro len m hm
      rcases List.mem_cons.mp hm with rfl | tail
      · exact hi
      · exact hf (Nat.succ.inj len) _ tail
    · obtain ⟨ys,hy,he,hl,_⟩ := ih legal.2 off.2 a (by
        intro j
        by_cases eq : j = i
        · simp [eq, ha, hi]
        · simp [place, eq, ha])
      exact ⟨ys,hy,he,Nat.le_succ_of_le hl, by simp; omega⟩

theorem tower_persists {b : Fin n} {Y : Fin p} {A : Fin p → Prop}
    {c : Board n p} {xs : List (Move n p)}
    (short : Shortest A c xs) (off : Throughout (LargerAvoid b Y) c xs)
    (allowed : A Y) (tower : ∀ j, j ≤ b → c j = Y) :
    ∀ j, j ≤ b → run c xs j = Y := by
  obtain ⟨ys,leg,he,len,fix⟩ := freeze short.legal off c (by
    intro j
    split
    · rfl
    · exact tower _ (by omega))
  have best := short.minimal ys leg (by
    intro j
    rw [he]
    split
    · exact short.evacuated j
    · exact allowed)
  intro j hj
  rw [run_stationary c j xs (fun m hm => by have := fix (by omega) m hm; omega)]
  exact tower j hj

/-- Clearing up to a budget, with either pair of distinct end pegs. -/
def Clears (p h budget : Nat) : Prop :=
  ∃ (s d : Fin p) (l : Nat), s ≠ d ∧ EvacuationLength h s d l ∧ l ≤ budget

theorem Clears.bound {h budget : Nat} (hp : 3 ≤ p) (c : Clears p h budget) :
    frameStewart p (h+1) ≤ 2 * budget + 1 := by
  obtain ⟨s,d,l,sd,ev,le⟩ := c
  have low := tower_bound_at_evacuation sd ev
    (show TowerLowerBound (h+1) p (frameStewart p (h+1)) from
      fun a z az => (frame_stewart_exact p _ hp a z az).2)
  omega

/-- Suffix charges. The rank count uses the number of disks smaller than
the bottom disk. If t is zero the outside path carries a single extra disk. -/
def Paired (q n b k budget : Nat) : Prop :=
  ∃ t x y, t ≤ b ∧ Clears (q+1) (b-t) x ∧
    Clears q (n-(b+1) + max 1 t) y ∧ 2*(x+y) < 2*budget + 2^k

theorem no_pair {r a budget : Nat} (hq : 3 ≤ q) (b : Fin n)
    (stage : n+1 = start (q+1) (k+1) + r) (hr : r ≤ width (q+1) (k+1))
    (cost : 2 * (a + 1 + budget) + 1 = frameStewart (q+1) (n+1))
    (first : frameStewart (q+1) (b.val+1) ≤ 2*a + 1) :
    ¬ Paired q n b.val k budget := by
  rintro ⟨t,x,y,ht,hx,hy,small⟩
  have lo := Clears.bound (by omega : 3 ≤ q+1) hx
  have hi := Clears.bound hq hy
  have total := excess (m := b.val+1) (u := b.val-t+1)
    (v := n-(b.val+1) + max 1 t + 1) hq stage hr (by omega)
  omega

/-- A path segment that starts just after the first departure of b. The
larger disks are still on s. At one cut all smaller disks avoid Y and
a second peg X, because b arrives on Y from X. -/
structure Window (b : Fin n) (s d Y : Fin p) (c : Board n p)
    (ms : List (Move n p)) : Prop where
  sd : s ≠ d
  sy : s ≠ Y
  dy : d ≠ Y
  legal : LegalPath c ms
  stack : ∀ j, b < j → c j = s
  finish : Evacuated (fun a => a ≠ s ∧ a ≠ d) (run c ms)
  off : Throughout (LargerAvoid b Y) c ms
  outside : Throughout (fun z => ∃ i, i ≤ b ∧ z i ≠ Y) c ms
  landed : run c ms b = Y
  initial : c b = Y → ∃ X, Y ≠ X ∧ ∀ i, i < b → c i ≠ Y ∧ c i ≠ X

theorem arrival {b : Fin n} {Y : Fin p}
    {c : Board n p} {ms : List (Move n p)} (leg : LegalPath c ms)
    (endY : run c ms b = Y)
    (initial : c b = Y → ∃ X, Y ≠ X ∧ ∀ i, i < b → c i ≠ Y ∧ c i ≠ X) :
    ∃ (xs ys : List (Move n p)) (X : Fin p), ms = xs ++ ys ∧ Y ≠ X ∧
      ∀ i, i < b → run c xs i ≠ Y ∧ run c xs i ≠ X := by
  induction ms generalizing c with
  | nil =>
    obtain ⟨X,ne,h⟩ := initial endY
    exact ⟨[],[],X,rfl,ne,h⟩
  | cons m ms ih =>
    obtain ⟨j,t⟩ := m
    by_cases hit : j = b
    · subst j
      by_cases eq : t = Y
      · subst t
        exact ⟨[],(b,Y)::ms,c b,rfl,Ne.symm leg.1.1,
          fun i hi => And.symm (leg.1.2 i hi)⟩
      obtain ⟨xs,ys,X,e,ne,cut⟩ := ih leg.2 endY (by simp [place,eq])
      exact ⟨(b,t)::xs,ys,X,by rw [e]; rfl,ne,cut⟩
    · by_cases eq : c b = Y
      · obtain ⟨X,ne,h⟩ := initial eq
        exact ⟨[],(j,t)::ms,X,rfl,ne,h⟩
      obtain ⟨xs,ys,X,e,ne,cut⟩ := ih leg.2 endY (by simp [place,Ne.symm hit,eq])
      exact ⟨(j,t)::xs,ys,X,by rw [e]; rfl,ne,cut⟩

/-- The interval construction need only concern a legal suffix with a
specified cut. No shortest-path hypothesis is needed for that construction. -/
def SuffixCharges (q k : Nat) : Prop :=
  ∀ n r, n+1 = start (q+1) (k+1) + r → r ≤ width (q+1) (k+1) →
    ∀ (b : Fin n), start q (k+1) ≤ 8 * (n-b.val) →
    ∀ {s d Y : Fin (q+1)} {c : Board n (q+1)} {ms : List (Move n (q+1))},
      Window b s d Y c ms → 2 * ms.length ≤ frameStewart (q+1) (n+1) →
      Paired q n b.val k ms.length

theorem clearing_tower_of_charges {r : Nat} (hq : 3 ≤ q) (hn : 0 < n)
    (stage : n+1 = start (q+1) (k+1) + r) (hr : r ≤ width (q+1) (k+1))
    (charges : SuffixCharges q k) {s d : Fin (q+1)} (sd : s ≠ d)
    {ms : List (Move n (q+1))}
    (short : Shortest (fun a => a ≠ s ∧ a ≠ d) (fun _ => s) ms)
    (cost : 2 * ms.length + 1 = frameStewart (q+1) (n+1)) :
    ∃ (Y : Fin (q+1)) (b : Fin n), s ≠ Y ∧ d ≠ Y ∧
      ∀ j, run (fun _ => s) ms j = Y ↔ j ≤ b := by
  obtain ⟨b,off,size⟩ := clearing_large_group hq hn short cost stage hr
  let Y := run (fun _ => s) ms b
  have ok : Y ≠ s ∧ Y ≠ d := short.evacuated b
  refine ⟨Y,b,Ne.symm ok.1,Ne.symm ok.2, fun j => ⟨fun h => ?_, fun hj => ?_⟩⟩
  · exact Nat.le_of_not_lt (fun gt => off.finish j gt h)
  · apply Classical.byContradiction
    intro missed
    have away : Throughout (fun z => ∃ i, i ≤ b ∧ z i ≠ Y) (fun _ => s) ms := by
      apply throughout_of_prefixes
      intro xs ys eq
      have sh := shortest_suffix (eq ▸ short : Shortest _ _ (xs ++ ys))
      have av := throughout_suffix _ _ xs ys
        (show Throughout (LargerAvoid b Y) (fun _ => s) (xs ++ ys) by rw [← eq]; exact off)
      apply Classical.byContradiction
      intro h
      have remain := tower_persists sh av ok (fun i hi =>
        Classical.byContradiction (fun ne => h ⟨i,hi,ne⟩))
      apply missed
      rw [eq, run_append]
      exact remain j hj
    have move : Essential.Visits ms b := by
      apply Classical.byContradiction
      intro never
      exact ok.1 (run_stationary (fun _ => s) b ms (fun m hm eq => never ⟨m,hm,eq⟩))
    have last : run (fun _ => s) ms b = Y := rfl
    have av : Throughout (LargerAvoid b Y) (fun _ => s) ms := off
    obtain ⟨xs,t,ys,eq,fix⟩ := first_disk_move b ms move
    clear off
    rw [eq] at short cost last av away
    obtain ⟨h₁,h₂⟩ := (legalPath_append ..).mp short.legal
    have stack := larger_wait_for_departure _ b s xs (fun _ _ => rfl) h₁ fix
    let c := place (run (fun _ => s) xs) b t
    have endY : run c ys b = Y := by rw [run_append, run] at last; exact last
    have initial : c b = Y → ∃ X, Y ≠ X ∧ ∀ i, i < b → c i ≠ Y ∧ c i ≠ X := by
      intro h
      have eqt : t = Y := by simpa [c,place] using h
      refine ⟨run (fun _ => s) xs b, eqt ▸ Ne.symm h₂.1.1, ?_⟩
      intro i hi
      simpa [c,place,Fin.ne_of_lt hi,← eqt] using And.symm (h₂.1.2 i hi)
    have win : Window b s d Y c ys := {
      sd := sd
      sy := Ne.symm ok.1
      dy := Ne.symm ok.2
      legal := h₂.2
      stack := fun j hj => by
        simpa [c,place,Ne.symm (Fin.ne_of_lt hj)] using stack j (Fin.le_of_lt hj)
      finish := by simpa only [run_append,run] using short.evacuated
      off := (throughout_suffix _ _ _ _ av).2
      outside := (throughout_suffix _ _ _ _ away).2
      landed := endY
      initial := initial }
    simp only [List.length_append, List.length_cons] at cost
    have pair := charges n r stage hr b size win (by omega)
    have leg : LegalPath (fun _ => s) (xs ++ [(b,t)]) :=
      (legalPath_append ..).mpr ⟨h₁,h₂.1,trivial⟩
    obtain ⟨a,l,ne,ev,len⟩ := first_departure_charged b s _ leg
      ⟨(b,t),List.mem_append_right _ List.mem_cons_self,rfl⟩
      (fun _ => true) (fun _ _ => rfl)
    simp at len
    have first := Clears.bound (by omega : 3 ≤ q+1)
      (show Clears (q+1) b.val xs.length from ⟨s,a,l,ne,ev,by omega⟩)
    exact no_pair hq b stage hr (by omega) first pair

private theorem start_ge (hp : 3 ≤ p) (k : Nat) : k ≤ start p k := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3, by omega⟩
  induction i generalizing k with
  | zero => exact Nat.le_of_eq (three_start k).symm
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      change _ ≤ start (i+3+1) (k+1)
      rw [start_add (by omega : 3 ≤ i+3)]
      exact Nat.le_add_left_of_le (ih (k+1) (by omega))

/-- The first half of a transfer meets exactly the tower forced by
the suffix charges. -/
theorem centralTower_of_charges
    (charges : ∀ i, 4 ≤ i+3 → ∃ K, ∀ k, K ≤ k → SuffixCharges (i+3) k) :
    CentralTower := by
  intro i hq
  obtain ⟨K,h⟩ := charges i hq
  refine ⟨K+1,?_⟩
  intro k hk r hr n stage s d sd ms opt
  have hp : 3 ≤ i+4 := by omega
  have hn : 0 < n := by have := start_ge hp (k+1); omega
  obtain ⟨legal,last,cost⟩ := opt
  obtain ⟨xs,ys,rfl,fix,same,_,len,_,short,_⟩ :=
    shortest_clearing_halves hp sd legal last cost
  simp only [List.length_append,List.length_cons] at cost
  have half : (xs ++ (Fin.last n,d)::ys).length / 2 = xs.length := by
    simp only [List.length_append,List.length_cons]
    omega
  rw [half, List.take_left]
  obtain ⟨Y,b,sy,dy,tower⟩ := clearing_tower_of_charges (by omega : 3 ≤ i+3)
    hn stage hr (h k (by omega)) sd short (by rw [len]; change 2 * xs.length + 1 = frameStewart (i+4) (n+1); omega)
  refine ⟨Y,b,sy,dy,?_⟩
  intro j
  by_cases eq : j = Fin.last n
  · rw [eq,run_stationary _ _ xs (fun m hm => fix m (List.mem_append_left _ hm))]
    simp [sy]; omega
  · let a : Fin n := ⟨j.val, by have := Fin.val_last n; omega⟩
    have proj := (project_below (Fin.last n) (fun _ => s) xs
      ((legalPath_append ..).mp legal).1).2
    have ht := tower a
    change run (belowBoard (Fin.last n) (fun _ => s)) _ a = Y ↔ _ at ht
    rw [proj] at ht
    exact ht.trans (by simp [a,Fin.le_def]; omega)

end Structure
end Hanoi
end
