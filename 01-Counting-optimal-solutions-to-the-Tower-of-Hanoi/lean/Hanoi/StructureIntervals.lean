module
public import Hanoi.StructureCharge

/-!
# Partition of a path into stationary and selected intervals

A short path has a stationary low disk by the essential-path lower
bound. If the parking peg ever has no low disk, this stationary disk
is outside the peg. Otherwise the set of larger disks on it is fixed.
This avoids book-keeping for overlapping blocks of moves.
-/

@[expose] public section
namespace Hanoi.Structure

variable {p q n R R₀ U L l : Nat}

def Held (Y : Fin p) (R : Nat) (c : Board n p) : Prop :=
  ∃ i, i.val < R ∧ c i = Y

def Parked (Y : Fin p) (b : Fin n) (c : Board n p) (ms : List (Move n p)) : Prop :=
  ∃ i, i ≤ b ∧ c i ≠ Y ∧ ¬ Essential.Visits ms i

def band (Y : Fin p) (b : Fin n) (R : Nat) (c : Board n p) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (R ≤ i.val ∧ i ≤ b ∧ c i ≠ Y))

theorem mem_band {Y : Fin p} {b : Fin n} {c : Board n p} {i : Fin n} :
    i ∈ band Y b R c ↔ R ≤ i.val ∧ i ≤ b ∧ c i ≠ Y := by
  have mem : i ∈ List.finRange n := by
    simp
  simp [band,mem]

theorem band_sorted (Y : Fin p) (b : Fin n) (R : Nat) (c : Board n p) :
    (band Y b R c).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  simpa [Fin.lt_def] using ij

theorem at_start {P : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout P c ms) : P c := by
  cases ms with | nil => exact h | cons _ _ => exact h.1

theorem throughout_split (P : Board n p → Prop) (c : Board n p)
    (xs ys : List (Move n p)) :
    Throughout P c (xs ++ ys) ↔ Throughout P c xs ∧ Throughout P (run c xs) ys := by
  induction xs generalizing c with
  | nil => exact ⟨fun h => ⟨at_start h,h⟩, fun h => h.2⟩
  | cons m xs ih => simp only [List.cons_append, Throughout, run, ih, and_assoc]

theorem held_stable {Y : Fin p} {c : Board n p} {ms : List (Move n p)}
    (legal : LegalPath c ms) (held : Throughout (Held Y R) c ms)
    (j : Fin n) (hj : R ≤ j.val) :
    Throughout (fun z => z j = Y ↔ c j = Y) c ms := by
  induction ms generalizing c with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    obtain ⟨i,t⟩ := m
    have he : place c i t j = Y ↔ c j = Y := by
      by_cases e : j = i
      · subst i
        obtain ⟨d,hd,eq⟩ := held.1
        have dj : d < j := by omega
        have step := legal.1.2 d dj
        simp only [eq] at step
        have before : c j ≠ Y := Ne.symm step.1
        have after : t ≠ Y := Ne.symm step.2
        simp [place, before, after]
      · simp [place,e]
    exact ⟨Iff.rfl, (ih legal.2 held.2).mono (fun _ eq => eq.trans he)⟩

theorem band_stable {Y : Fin p} {c : Board n p} {ms : List (Move n p)}
    (legal : LegalPath c ms) (held : Throughout (Held Y R) c ms) (b : Fin n) :
    Throughout (fun z => band Y b R z = band Y b R c) c ms := by
  apply throughout_of_prefixes
  intro xs ys eq
  apply List.filter_congr
  intro j _
  by_cases hj : R ≤ j.val
  · have stable := held_stable legal held j hj
    rw [eq, throughout_split] at stable
    simp [stable.1.finish]
  · simp [hj]

/-- Any short segment is stationary or guarded. In particular no
transition move is lost from the partition. -/
theorem short_dichotomy {Y : Fin p} {b : Fin n} {c : Board n p}
    {ms : List (Move n p)} (hp : 3 ≤ p) (hr : R ≤ b.val+1)
    (legal : LegalPath c ms) (small : 4 * ms.length < frameStewart p R) :
    Parked Y b c ms ∨ Throughout (Held Y R) c ms := by
  have hn : ¬ ∀ i : Fin R, Essential.Visits ms (i.castLE (show R ≤ n by omega)) := by
    intro all
    exact Nat.not_le_of_gt small
      (essential_projected_bound hp legal (fun i => i.castLE (show R ≤ n by omega))
        (fun _ _ lt => lt) all)
  obtain ⟨i,fix⟩ := Classical.not_forall.mp hn
  let d := i.castLE (show R ≤ n by omega)
  by_cases hit : c d = Y
  · right
    apply throughout_of_prefixes
    intro xs ys eq
    refine ⟨d,i.isLt,?_⟩
    rw [run_stationary c d xs (fun m hm e => fix ⟨m,eq ▸ List.mem_append_left ys hm,e⟩)]
    exact hit
  · exact Or.inl ⟨d,show i.val ≤ b.val by omega,hit,fix⟩

/-- If there are many outside disks and the guard is present, apply
the essential-path bound on just the outside pegs. -/
theorem stationary_band {Y : Fin (q+1)} {b : Fin n} {c : Board n (q+1)}
    {ms : List (Move n (q+1))} (hq : 3 ≤ q)
    (legal : LegalPath c ms) (held : Throughout (Held Y R) c ms)
    (many : U ≤ (band Y b R c).length) (small : 4 * ms.length < frameStewart q U) :
    Parked Y b c ms := by
  let V := band Y b R c
  let f := fun i : Fin U => V.get (i.castLE many)
  have ord : ∀ i j, i < j → f i < f j := by
    intro i j lt
    exact List.pairwise_iff_getElem.mp (band_sorted Y b R c)
      _ _ (i.castLE many).isLt (j.castLE many).isLt lt
  have mem (i : Fin U) : R ≤ (f i).val ∧ f i ≤ b ∧ c (f i) ≠ Y :=
    mem_band.mp (List.get_mem V (i.castLE many))
  have off (i : Fin U) : ¬ Replay.AtPeg c ms (f i) Y := by
    rintro ⟨xs,ys,eq,e⟩
    have stable := held_stable legal held (f i) (mem i).1
    rw [eq,throughout_split] at stable
    exact (mem i).2.2 (stable.1.finish.mp e)
  have hn : ¬ ∀ i, Essential.Visits ms (f i) :=
    fun all => Nat.not_le_of_gt small (essential_off_peg_bound hq legal f ord all Y off)
  obtain ⟨i,fix⟩ := Classical.not_forall.mp hn
  exact ⟨f i,(mem i).2.1,(mem i).2.2,fix⟩

/-- A selected segment has a fixed outside band for R. At one cut
its outside band for the smaller threshold R₀ is short as well. -/
def Selected (Y : Fin p) (b : Fin n) (R R₀ U : Nat) (c : Board n p)
    (ms : List (Move n p)) : Prop :=
  Throughout (Held Y R) c ms ∧
    ∃ xs ys, ms = xs ++ ys ∧ (band Y b R₀ (run c xs)).length ≤ U

/-- The two upper bounds count selected segments and stationary
segments separately, as their rearrangement costs differ. -/
inductive Partition (Y : Fin p) (b : Fin n) (R R₀ U : Nat) :
    Board n p → List (Move n p) → Nat → Nat → Prop
  | parked {c ms a z} : Parked Y b c ms → 1 ≤ z → Partition Y b R R₀ U c ms a z
  | selected {c ms a z} : Selected Y b R R₀ U c ms → 1 ≤ a → Partition Y b R R₀ U c ms a z
  | append {c xs ys a₁ z₁ a₂ z₂ a z} :
    Partition Y b R R₀ U c xs a₁ z₁ →
    Partition Y b R R₀ U (run c xs) ys a₂ z₂ →
    a₁ + a₂ ≤ a → z₁ + z₂ ≤ z → Partition Y b R R₀ U c (xs ++ ys) a z

theorem Partition.weaken {Y : Fin p} {b : Fin n} {c : Board n p}
    {ms : List (Move n p)} {a z a' z' : Nat}
    (h : Partition Y b R R₀ U c ms a z) (ha : a ≤ a') (hz : z ≤ z') :
    Partition Y b R R₀ U c ms a' z' := by
  cases h with
  | parked p i => exact .parked p (Nat.le_trans i hz)
  | selected s i => exact .selected s (Nat.le_trans i ha)
  | append l r i j => exact .append l r (Nat.le_trans i ha) (Nat.le_trans j hz)

private theorem pieces {P : Board n p → Prop} {S : Board n p → List (Move n p) → Nat → Prop}
    (l : Nat) (pos : 0 < l)
    (one : ∀ c ms, LegalPath c ms → Throughout P c ms → ms.length ≤ l →
      ∀ a, 1 ≤ a → S c ms a)
    (join : ∀ c xs ys a z, S c xs a → S (run c xs) ys z → S c (xs ++ ys) (a+z))
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) (path : Throughout P c ms) :
    S c ms (ms.length / l + 1) := by
  induction h : ms.length using Nat.strongRecOn generalizing c ms with
  | ind m ih =>
    subst m
    by_cases short : ms.length ≤ l
    · exact one c ms legal path short _ (Nat.succ_pos _)
    let xs := ms.take l
    let ys := ms.drop l
    have eq : ms = xs ++ ys := (List.take_append_drop l ms).symm
    have len : xs.length = l := by simp [xs, Nat.min_eq_left (by omega : l ≤ ms.length)]
    have lt : ys.length < ms.length := by simp [ys]; omega
    rw [eq,legalPath_append] at legal
    rw [eq,throughout_split] at path
    have result := join c xs ys 1 _ (one c xs legal.1 path.1 (by omega) _ (by omega))
      (ih _ lt _ ys legal.2 path.2 rfl)
    rw [eq,List.length_append,len,Nat.add_div_left _ pos]
    exact (show 1 + (ys.length / l + 1) = ys.length / l + 1 + 1 by omega) ▸ result

theorem partition {Y : Fin (q+1)} {b : Fin n} {c : Board n (q+1)}
    {ms : List (Move n (q+1))} (hq : 3 ≤ q)
    (legal : LegalPath c ms) (hr : R ≤ b.val+1) (hr₀ : R₀ ≤ R)
    (long : 0 < L) (short : 0 < l)
    (hL : 4 * L < frameStewart (q+1) R)
    (hl : 4 * l < frameStewart (q+1) R₀) (hu : 4 * l < frameStewart q U) :
    Partition Y b R R₀ U c ms (ms.length / L + 1) ((ms.length / L + 1) * (L / l + 1)) := by
  have hp : 3 ≤ q+1 := by omega
  let part := Partition Y b R R₀ U
  have small (c : Board n (q+1)) (ms : List (Move n (q+1))) (leg : LegalPath c ms)
      (far : Throughout (fun z => U < (band Y b R₀ z).length) c ms) :
      part c ms 0 (ms.length / l + 1) := by
    apply pieces (S := fun z xs m => part z xs 0 m) l short _ _ c ms leg far
    · intro z xs legal outside len a pos
      rcases short_dichotomy (Y := Y) (b := b) hp (Nat.le_trans hr₀ hr)
        legal (by omega) with park | held
      · exact .parked park pos
      · exact .parked (stationary_band hq legal held (Nat.le_of_lt (at_start outside))
          (by omega)) pos
    · intro z xs ys a t h₁ h₂
      exact .append h₁ h₂ (by omega) (by omega)
  have trivialPath : Throughout (fun _ => True) c ms := throughout_of_prefixes c ms
    (fun _ _ _ => trivial)
  apply pieces (S := fun z xs a => part z xs a (a * (L / l + 1))) L long _ _ c ms
    legal trivialPath
  · intro z xs leg _ len a pos
    have enough := Nat.mul_le_mul_right (L/l+1) pos
    rw [Nat.one_mul] at enough
    rcases short_dichotomy (Y := Y) hp hr leg (by omega) with park | held
    · exact .parked park (Nat.le_trans (Nat.succ_pos _) enough)
    by_cases close : ∃ us vs, xs = us ++ vs ∧ (band Y b R₀ (run z us)).length ≤ U
    · exact .selected ⟨held,close⟩ pos
    have far : Throughout (fun w => U < (band Y b R₀ w).length) z xs := by
      apply throughout_of_prefixes
      intro us vs eq
      exact Nat.lt_of_not_ge (fun le => close ⟨us,vs,eq,le⟩)
    have le : xs.length / l ≤ L / l := Nat.div_le_div_right len
    have split := small z xs leg far
    exact split.weaken (Nat.zero_le _) (Nat.le_trans (Nat.succ_le_succ le) enough)
  · intro z xs ys a t h₁ h₂
    exact .append h₁ h₂ (by omega) (by rw [Nat.add_mul]; exact Nat.le_refl _)

end Hanoi.Structure
end
