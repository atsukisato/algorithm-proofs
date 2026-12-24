module

public import HanoiRoundTrip

@[expose] public section

/-! Tracking selected disks on the pegs other than P. The four-peg
instance gives (9) of five-peg-finite-reduction.md. -/
namespace Hanoi

variable {n p j k : Nat}

/-- Number of actual moves by the listed disks. -/
def movesOf (ds : List (Fin n)) (ms : List (Move n p)) :=
  ms.countP (fun m => decide (m.1 ∈ ds))

theorem movesOf_append (ds : List (Fin n)) (xs ys : List (Move n p)) :
    movesOf ds (xs ++ ys) = movesOf ds xs + movesOf ds ys := List.countP_append

private def weightSum {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + weightSum w as

private theorem weight_append {α : Type} (w : α → Nat) (a b : List α) :
    weightSum w (a ++ b) = weightSum w a + weightSum w b := by
  induction a with
  | nil => simp [weightSum]
  | cons x a ih => simp [weightSum, ih, Nat.add_assoc]

private theorem weight_perm {α : Type} (w : α → Nat) {a b : List α} (h : a.Perm b) :
    weightSum w a = weightSum w b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [weightSum, ih]
  | swap => simp [weightSum, Nat.add_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem cross_weights {α : Type} (w : α → Nat) (a b : List α)
    (order : ∀ i ∈ a, ∀ t ∈ b, w i ≤ w t) :
    b.length * weightSum w a ≤ a.length * weightSum w b := by
  have row (i : α) (l : List α) (h : ∀ t ∈ l, w i ≤ w t) : l.length*w i ≤ weightSum w l := by
    induction l with
    | nil => simp [weightSum]
    | cons t l ih =>
      have := ih (fun t ht => h t (by simp [ht]))
      have := h t (by simp)
      simp [weightSum, Nat.succ_mul]; omega
  induction a with
  | nil => simp [weightSum]
  | cons i a ih =>
    have hi := row i b (order i (by simp))
    have ha := ih (fun t ht => order t (by simp [ht]))
    simp only [List.length_cons, weightSum, Nat.mul_add, Nat.succ_mul]
    omega

private theorem weight_counts_moves (ms : List (Move n p)) (ds : List (Fin n)) (nodup : ds.Nodup) :
    weightSum (fun d => movesOf [d] ms) ds = movesOf ds ms := by
  induction ds with
  | nil => simp [movesOf, weightSum]
  | cons d ds ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [weightSum, ih tail]
    clear ih
    induction ms with
    | nil => rfl
    | cons m ms im =>
      simp only [movesOf, List.countP_cons] at im ⊢
      by_cases hd : m.1 = d <;> by_cases ht : m.1 ∈ ds <;>
        simp_all [List.mem_cons] <;> omega

/-- Move counts add across disjoint disk ranks. -/
theorem movesOf_cons (ms : List (Move n p)) (d : Fin n) (ds : List (Fin n))
    (distinct : (d::ds).Nodup) : movesOf (d::ds) ms = movesOf [d] ms + movesOf ds ms := by
  rw [←weight_counts_moves ms _ distinct,←weight_counts_moves ms ds (List.nodup_cons.mp distinct).2]
  rfl

private theorem sorted_by {α : Type} (w : α → Nat) (ds : List α) :
    (ds.mergeSort (fun a b => decide (w a ≤ w b))).Pairwise (fun a b => w a ≤ w b) := by
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b c h₁ h₂
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
  · intro a b; rcases Nat.le_total (w a) (w b) with h | h <;> simp [h]

/-- Select by move count, then restore disk-size order for the legal replay.
The average bound is cross-multiplied, including ties and both empty cases. -/
theorem least_moved_disks (Y : List (Fin n)) (nodup : Y.Nodup) (ms : List (Move n p))
    (j : Nat) (hj : j ≤ Y.length) :
    ∃ ds : List (Fin n), ds.length = j ∧ ds.Pairwise (· < ·) ∧
      (∀ d ∈ ds, d ∈ Y) ∧ Y.length * movesOf ds ms ≤ j * movesOf Y ms := by
  let w := fun d => movesOf [d] ms
  let ranked := Y.mergeSort (fun a b => decide (w a ≤ w b))
  let cheap := ranked.take j
  let rest := ranked.drop j
  let ds := cheap.mergeSort (fun a b : Fin n => decide (a.val ≤ b.val))
  have perm : ranked.Perm Y := List.mergeSort_perm ..
  have reorder : ds.Perm cheap := List.mergeSort_perm ..
  have decomp : cheap ++ rest = ranked := List.take_append_drop ..
  have hc : cheap.length = j := List.length_take_of_le (perm.length_eq ▸ hj)
  have unique : ds.Nodup := reorder.nodup_iff.mpr
    ((List.take_sublist j ranked).nodup (perm.nodup_iff.mpr nodup))
  have increasing : ds.Pairwise (· < ·) := ((sorted_by Fin.val cheap).and unique).imp
    (fun {a b} ⟨hab, hne⟩ => by change a < b; omega)
  refine ⟨ds, reorder.length_eq.trans hc, increasing,
    fun _ hm => perm.mem_iff.mp (List.mem_of_mem_take (reorder.mem_iff.mp hm)), ?_⟩
  have cross := cross_weights w cheap rest
    (fun _ ha _ hb => (sorted_by w Y).rel_of_mem_take_of_mem_drop ha hb)
  have full : weightSum w cheap + weightSum w rest = movesOf Y ms := by
    rw [← weight_append, decomp, weight_perm w perm, weight_counts_moves _ _ nodup]
  have len : Y.length = j + rest.length := by
    rw [← perm.length_eq, ← decomp, List.length_append, hc]
  have picked : movesOf ds ms = weightSum w cheap :=
    (weight_counts_moves ms ds unique).symm.trans (weight_perm w reorder)
  rw [hc] at cross
  rw [picked, len, ← full, Nat.add_mul, Nat.mul_add]
  omega

/-- A legal path of cost at most the given budget, with both endpoints fixed. -/
def Reach (a b : Board n p) (budget : Nat) : Prop :=
  ∃ ms, LegalPath a ms ∧ run a ms = b ∧ ms.length ≤ budget

theorem Reach.refl (a : Board n p) : Reach a a 0 := ⟨[], True.intro, rfl, Nat.le_refl _⟩

theorem Reach.weaken {a b : Board n p} {l L : Nat} (r : Reach a b l) (le : l ≤ L) : Reach a b L := by
  obtain ⟨ms, hl, he, hc⟩ := r
  exact ⟨ms, hl, he, Nat.le_trans hc le⟩

theorem Reach.trans {a b c : Board n p} {s t : Nat}
    (u : Reach a b s) (v : Reach b c t) : Reach a c (s+t) := by
  obtain ⟨xs, hx, rfl, lx⟩ := u
  obtain ⟨ys, hy, he, ly⟩ := v
  exact ⟨xs ++ ys, (legalPath_append ..).mpr ⟨hx,hy⟩, by rwa [run_append],
    by simpa using Nat.add_le_add lx ly⟩

theorem Reach.back {a b : Board n p} {s : Nat} (r : Reach a b s) : Reach b a s := by
  obtain ⟨ms, hl, rfl, hc⟩ := r
  obtain ⟨back, hb, he, hlen⟩ := path_backwards _ _ hl
  exact ⟨back, hb, he, hlen ▸ hc⟩

/-- Pack small and large disk ranks into a single board, smallest first. -/
def joinRanks {α : Type} (lo : Fin j → α) (hi : Fin k → α) (i : Fin (j+k)) : α :=
  if h : i.val < j then lo ⟨i.val,h⟩ else hi ⟨i.val-j, by omega⟩

private theorem join_comp {α β : Type} (f : α → β) (a : Fin j → α) (b : Fin k → α) :
    f ∘ joinRanks a b = joinRanks (f ∘ a) (f ∘ b) := by
  funext i; simp only [Function.comp_apply, joinRanks]; split <;> rfl

private theorem join_const (P : Fin p) :
    joinRanks (j := j) (k := k) (fun _ => P) (fun _ => P) = (fun _ => P) := by
  funext i; simp [joinRanks]

private theorem join_index {α : Type} {a : Fin j → α} {b : Fin k → α}
    (i : Fin (j+k)) : (∃ t, joinRanks a b i = a t) ∨ (∃ t, joinRanks a b i = b t) := by
  unfold joinRanks; split
  · exact Or.inl ⟨_,rfl⟩
  · exact Or.inr ⟨_,rfl⟩

/-- Relabel the pegs other than P in order. Its value on P is never used by a retained disk. -/
def omitPeg {k : Nat} (P a : Fin (k+2)) : Fin (k+1) :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩

theorem omit_inj {k : Nat} {P a b : Fin (k+2)} (ha : a ≠ P) (hb : b ≠ P)
    (e : omitPeg P a = omitPeg P b) : a = b := by
  have hv := congrArg Fin.val e
  unfold omitPeg at hv
  split at hv <;> split at hv <;> simp only at hv <;> omega

def EveryStep (T : Board n p → Move n p → Prop) (c : Board n p) : List (Move n p) → Prop
  | [] => True
  | (d,dst) :: ms => T c (d,dst) ∧ EveryStep T (place c d dst) ms

variable {sides : Nat}

private def view (P : Fin (sides+2)) (park : Fin (sides+1)) (slot : Fin j → Option (Fin n))
    (c : Board n (sides+2)) : Board j (sides+1) := fun i =>
  match slot i with
  | some d => omitPeg P (c d)
  | none => park

def OffPeg (P : Fin p) (ds : List (Fin n)) (c : Board n p) := ∀ d ∈ ds, c d ≠ P

private theorem at_start {A : Board n p → Prop} {c : Board n p} {ms : List (Move n p)}
    (h : Throughout A c ms) : A c := by cases ms with | nil => exact h | cons _ _ => exact h.1

/-- A slot either tracks a real disk or stays on a parking peg. Only tracked
moves are replayed. For a real move no parked smaller slot may block its ends. -/
private theorem replay_slots (P : Fin (sides+2)) (park : Fin (sides+1)) (slot : Fin j → Option (Fin n))
    (order : ∀ i t d e, i < t → slot i = some d → slot t = some e → d < e)
    (ds : List (Fin n)) (includes : ∀ i d, slot i = some d → d ∈ ds)
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P ds) c ms)
    (free : EveryStep (fun b m => ∀ i t, i < t → slot i = none → slot t = some m.1 →
      park ≠ omitPeg P (b m.1) ∧ park ≠ omitPeg P m.2) c ms) :
    Reach (view P park slot c) (view P park slot (run c ms)) (movesOf ds ms) := by
  induction ms generalizing c with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    have ⟨step, tail⟩ := legal
    have ⟨before, after⟩ := off
    have rest := ih _ tail after free.2
    by_cases hit : ∃ i, slot i = some d
    · obtain ⟨t, ht⟩ := hit
      have member := includes t d ht
      have hdst : dst ≠ P := by simpa [place] using at_start after d member
      have update : view P park slot (place c d dst) = place (view P park slot c) t (omitPeg P dst) := by
        funext i
        by_cases same : i = t
        · subst i; simp [view, ht, place]
        · cases hs : slot i with
          | none => simp [view, place, same, hs]
          | some e =>
            have ne : e ≠ d := by
              by_cases less : i < t
              · have := order i t e d less hs ht; omega
              · have := order t i d e (by omega) ht hs; omega
            simp [view, hs, place, same, ne]
      have hm : Legal (view P park slot c) (t, omitPeg P dst) := by
        refine ⟨?_, ?_⟩
        · simpa [view, ht] using fun he => step.1 (omit_inj (before d member) hdst he)
        · intro i hi
          cases hs : slot i with
          | none => simpa [view, hs, ht] using free.1 i t hi hs ht
          | some e =>
            have ⟨u,v⟩ := step.2 e (order i t e d hi hs ht)
            have he := before e (includes i e hs)
            simpa [view, hs, ht] using And.intro
              (fun eq => u (omit_inj he (before d member) eq)) (fun eq => v (omit_inj he hdst eq))
      rw [update] at rest
      obtain ⟨xs, hl, he, count⟩ := rest
      exact ⟨(t, omitPeg P dst) :: xs, ⟨hm,hl⟩, he,
        by simpa [movesOf, List.countP_cons, member] using Nat.succ_le_succ count⟩
    · have update : view P park slot (place c d dst) = view P park slot c := by
        funext i
        cases hs : slot i with
        | none => simp [view, hs]
        | some e =>
          have ne : e ≠ d := fun eq => hit ⟨i, eq ▸ hs⟩
          simp [view, place, hs, ne]
      rw [update] at rest
      apply rest.weaken
      simp only [movesOf, List.countP_cons]; split <;> omega

private theorem throughout_mono {A B : Board n p → Prop} (imp : ∀ b, A b → B b)
    (c : Board n p) (ms : List (Move n p)) (h : Throughout A c ms) : Throughout B c ms := by
  induction ms generalizing c with
  | nil => exact imp c h
  | cons m ms ih => exact ⟨imp c h.1, ih _ h.2⟩

private theorem step_mono {S T : Board n p → Move n p → Prop} (imp : ∀ b m, S b m → T b m)
    (c : Board n p) (ms : List (Move n p)) (h : EveryStep S c ms) : EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih => exact ⟨imp c m h.1, ih _ h.2⟩

private theorem steps_trivial {T : Board n p → Move n p → Prop} (all : ∀ c m, T c m)
    (c : Board n p) (ms : List (Move n p)) : EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih => exact ⟨all c m, ih _⟩

def onRemaining (P : Fin (sides+2)) (ds : List (Fin n)) (c : Board n (sides+2)) : Board ds.length (sides+1) :=
  fun i => omitPeg P (c (ds.get i))

/-- Five-to-four-peg specialization. -/
abbrev onFour (P : Fin 5) (ds : List (Fin n)) (c : Board n 5) := onRemaining P ds c

private theorem rank_order (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (i t : Fin ds.length) (h : i < t) : ds.get i < ds.get t :=
  List.pairwise_iff_getElem.mp sorted _ _ i.isLt t.isLt h

/-- Delete the other disks and omit P throughout. Only moves of the
listed disks are charged and their endpoint boards are retained. -/
theorem replay_off_peg (P : Fin (sides+2)) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms) (off : Throughout (OffPeg P ds) c ms) :
    Reach (onRemaining P ds c) (onRemaining P ds (run c ms)) (movesOf ds ms) := by
  exact replay_slots P 0 (some ∘ ds.get)
    (fun i t _ _ h u v => (Option.some.inj u) ▸ (Option.some.inj v) ▸ rank_order ds sorted i t h)
    ds (fun i _ h => (Option.some.inj h) ▸ List.get_mem ds i) c ms legal off
    (steps_trivial (fun _ _ _ _ _ no => by cases no) _ _)

private theorem joined_order (a b : List (Fin n)) (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (cross : ∀ d ∈ a, ∀ e ∈ b, d < e)
    (i t : Fin (a.length+b.length)) (h : i < t) :
    joinRanks a.get b.get i < joinRanks a.get b.get t := by
  unfold joinRanks
  split <;> split
  · apply rank_order a ha; exact h
  · apply cross <;> exact List.get_mem ..
  · omega
  · apply rank_order b hb; change i.val-a.length < t.val-a.length; omega

private theorem moves_disjoint_append (a b : List (Fin n)) (disjoint : ∀ d ∈ a, d ∉ b)
    (ms : List (Move n p)) : movesOf (a++b) ms = movesOf a ms + movesOf b ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [movesOf, List.countP_cons] at ih ⊢
    by_cases ha : m.1 ∈ a <;> by_cases hb : m.1 ∈ b
    · exact False.elim (disjoint _ ha hb)
    all_goals simp [List.mem_append, ha, hb] at * <;> omega

/-- The middle interval replays off the omitted peg with its exact endpoint boards.
Only moves of the selected small disks and the specified large disks are charged. -/
theorem replay_middle (P : Fin (sides+2)) (small big : List (Fin n))
    (hs : small.Pairwise (· < ·)) (hb : big.Pairwise (· < ·))
    (cross : ∀ d ∈ small, ∀ e ∈ big, d < e)
    (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P (small++big)) c ms) :
    Reach (joinRanks (onRemaining P small c) (onRemaining P big c))
      (joinRanks (onRemaining P small (run c ms)) (onRemaining P big (run c ms)))
      (movesOf small ms + movesOf big ms) := by
  let ids := joinRanks small.get big.get
  let slots := some ∘ ids
  have order i t d e (hit : i < t) (u : slots i = some d) (v : slots t = some e) : d < e := by
    exact (Option.some.inj u) ▸ (Option.some.inj v) ▸ joined_order _ _ hs hb cross i t hit
  have includes i d (h : slots i = some d) : d ∈ small++big := by
    rw [← Option.some.inj h]
    change joinRanks small.get big.get i ∈ small ++ big
    rcases join_index (a := small.get) (b := big.get) i with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact List.mem_append_left _ (List.get_mem small t)
    · rw [ht]; exact List.mem_append_right _ (List.get_mem big t)
  have reach := replay_slots P 0 slots order _ includes c ms legal off
    (steps_trivial (fun _ _ _ _ _ no => by cases no) _ _)
  have board (u : Board n (sides+2)) :
      view P 0 slots u = joinRanks (onRemaining P small u) (onRemaining P big u) :=
    join_comp (fun d => omitPeg P (u d)) small.get big.get
  rw [board, board, moves_disjoint_append _ _ (fun d hd he => by have := cross d hd d he; omega)] at reach
  exact reach

/-- A parking peg may support stationary large disks. Only the endpoints of
actual moves by large disks have to avoid the parked small tower. -/
def ParkingFree (P : Fin (sides+2)) (park : Fin (sides+1)) (big : List (Fin n))
    (c : Board n (sides+2)) (m : Move n (sides+2)) : Prop :=
  m.1 ∈ big → park ≠ omitPeg P (c m.1) ∧ park ≠ omitPeg P m.2

theorem replay_parked (P : Fin (sides+2)) (park : Fin (sides+1)) (big : List (Fin n))
    (hb : big.Pairwise (· < ·)) (c : Board n (sides+2)) (ms : List (Move n (sides+2))) (legal : LegalPath c ms)
    (off : Throughout (OffPeg P big) c ms) (free : EveryStep (ParkingFree P park big) c ms) :
    Reach (joinRanks (j := j) (fun _ => park) (onRemaining P big c))
      (joinRanks (fun _ => park) (onRemaining P big (run c ms))) (movesOf big ms) := by
  let slots := joinRanks (j := j) (fun _ => none) (some ∘ big.get)
  have order i t d e (hit : i < t) (u : slots i = some d) (v : slots t = some e) : d < e := by
    simp only [slots, joinRanks, Function.comp_apply] at u v
    split at u <;> split at v <;> try contradiction
    cases u; cases v
    apply rank_order big hb
    change i.val-j < t.val-j; omega
  have includes i d (h : slots i = some d) : d ∈ big := by
    simp only [slots, joinRanks, Function.comp_apply] at h
    split at h
    · contradiction
    · cases h; exact List.get_mem ..
  have r := replay_slots P park slots order big includes c ms legal off
    (step_mono (fun _ _ hm _ t _ _ ht => hm (includes t _ ht)) _ _ free)
  have board (u : Board n (sides+2)) :
      view P park slots u = joinRanks (j := j) (fun _ => park) (onRemaining P big u) := by
    funext i
    by_cases hi : i.val < j <;> simp [view, slots, joinRanks, hi, onRemaining]
  rwa [board, board] at r

/-- Every small-disk path can be performed while an arbitrary board of larger
disks remains fixed. -/
theorem Reach.above_fixed {a b : Board j p} {l : Nat} (r : Reach a b l) (base : Board k p) :
    Reach (joinRanks a base) (joinRanks b base) l := by
  obtain ⟨ms, legal, rfl, cost⟩ := r
  suffices h : Reach (joinRanks a base) (joinRanks (run a ms) base) ms.length from h.weaken cost
  clear cost
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨d.val, by omega⟩
    have here : joinRanks a base t = a d := by simp [t, joinRanks, d.isLt]
    have step : Legal (joinRanks a base) (t,dst) := by
      refine ⟨by simpa [here] using legal.1.1, ?_⟩
      intro i hi
      change i.val < d.val at hi
      have lo : i.val < j := Nat.lt_trans hi d.isLt
      simpa [t, joinRanks, lo, d.isLt] using legal.1.2 (⟨i.val,lo⟩ : Fin j) hi
    have update : place (joinRanks a base) t dst = joinRanks (place a d dst) base := by
      funext i
      by_cases hi : i.val < j
      · simp [joinRanks, place, hi, Fin.ext_iff, t]
      · have ne : i ≠ t := by intro e; exact hi (e ▸ d.isLt)
        simp [joinRanks, place, hi, ne]
    obtain ⟨rest, hl, he, len⟩ := ih legal.2
    rw [← update] at hl he
    exact ⟨(t,dst) :: rest, ⟨step, hl⟩, he, Nat.succ_le_succ len⟩

def EmptyPeg (c : Board j p) := ∃ q, ∀ i, c i ≠ q

/-- Interface for the transfer and preparation estimates used in
the two endpoint conversions. Costs are only for the j smallest disks. -/
structure TrackingCosts (j p F : Nat) : Prop where
  transfer : ∀ a b : Fin p, Reach (n := j) (fun _ => a) (fun _ => b) F
  gather : ∀ (c : Board j p), EmptyPeg c → ∀ a, Reach c (fun _ => a) (3*F)

abbrev FourPegCosts (j F : Nat) := TrackingCosts j 4 F

/-- Ordinary and designated labels are actual mark choices. Auxiliary labels
allow the initial and terminal pieces of the path to be represented explicitly. -/
inductive MarkKind where
  | ordinary | designated | auxiliary
  deriving DecidableEq

structure ParkingBlock (n : Nat) (sides : Nat := 3) where
  park : Fin (sides+1)
  moves : List (Move n (sides+2))
  kind : MarkKind := .ordinary

def parkingMoves : List (ParkingBlock n sides) → List (Move n (sides+2))
  | [] => []
  | b :: bs => b.moves ++ parkingMoves bs

def lastPark (s : Fin (sides+1)) : List (ParkingBlock n sides) → Fin (sides+1)
  | [] => s
  | b :: bs => lastPark b.park bs

/-- A block runs from one placement of the mark to the next. The mark
may change at consecutive moves, and a block may have no moves. -/
def LegalParking (P : Fin (sides+2)) (big : List (Fin n)) (c : Board n (sides+2)) : List (ParkingBlock n sides) → Prop
  | [] => True
  | b :: bs => LegalPath c b.moves ∧ Throughout (OffPeg P big) c b.moves ∧
    EveryStep (ParkingFree P b.park big) c b.moves ∧ LegalParking P big (run c b.moves) bs

private theorem follow_parking (j F : Nat) (costs : TrackingCosts j (sides+1) F)
    (P : Fin (sides+2)) (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (s : Fin (sides+1)) (c : Board n (sides+2)) (blocks : List (ParkingBlock n sides)) (valid : LegalParking P big c blocks) :
    Reach (joinRanks (j := j) (fun _ => s) (onRemaining P big c))
      (joinRanks (fun _ => lastPark s blocks) (onRemaining P big (run c (parkingMoves blocks))))
      (movesOf big (parkingMoves blocks) + blocks.length*F) := by
  induction blocks generalizing s c with
  | nil => simpa [parkingMoves, movesOf, lastPark, run] using
      Reach.refl (joinRanks (j := j) (fun _ => s) (onRemaining P big c))
  | cons b bs ih =>
    obtain ⟨legal, off, free, tail⟩ := valid
    have shift := (costs.transfer s b.park).above_fixed (onRemaining P big c)
    have replay := replay_parked (j := j) P b.park big sorted c b.moves legal off free
    have rest := ih b.park _ tail
    simp only [parkingMoves, run_append, lastPark, List.length_cons]
    apply ((shift.trans replay).trans rest).weaken
    simp only [movesOf, List.countP_append, Nat.succ_mul]; omega

/-- Follow the entire schedule with a virtual tower, then move it to a
permitted final peg. The last transfer is included even for an empty list. -/
theorem parking_evacuation (j F : Nat) (costs : TrackingCosts j (sides+1) F) (P : Fin (sides+2))
    (A X safe : Fin (sides+1)) (sa : safe ≠ A) (sx : safe ≠ X)
    (big : List (Fin n)) (sorted : big.Pairwise (· < ·))
    (c : Board n (sides+2)) (blocks : List (ParkingBlock n sides)) (valid : LegalParking P big c blocks)
    (start : onRemaining P big c = fun _ => A)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onRemaining P big (run c (parkingMoves blocks)))) :
    evacuationDistance (j+big.length) A X ≤ movesOf big (parkingMoves blocks)+(blocks.length+1)*F := by
  have follow := follow_parking j F costs P big sorted A c blocks valid
  rw [start,join_const] at follow
  have last := (costs.transfer (lastPark A blocks) safe).above_fixed (onRemaining P big (run c (parkingMoves blocks)))
  obtain ⟨ms,legal,arrive,len⟩ := follow.trans last
  have feasible : EvacuationLength (j+big.length) A X ms.length := by
    refine ⟨ms,legal,?_,rfl⟩
    rw [arrive]
    intro i
    rcases join_index (a := fun _ : Fin j => safe) (b := onRemaining P big (run c (parkingMoves blocks))) i with
      ⟨t,ht⟩ | ⟨t,ht⟩
    · rw [ht]; exact ⟨sa,sx⟩
    · rw [ht]; exact finish t
  have best := (evacuationDistance_spec feasible).2
  rw [Nat.succ_mul]; omega

def VacantOnRemaining (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2)) :=
  ∃ a : Fin (sides+1), ∀ d ∈ Y, omitPeg P (c d) ≠ a

abbrev VacantOnFour (P : Fin 5) (Y : List (Fin n)) (c : Board n 5) := VacantOnRemaining P Y c

/-- When no listed disk subsequently arrives on P, every disk off P at the
start stays off P throughout. For Y this follows from maximality of x. -/
theorem off_peg_of_no_arrival (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2))
    (ms : List (Move n (sides+2))) (start : OffPeg P Y c)
    (avoids : ∀ m ∈ ms, m.1 ∈ Y → m.2 ≠ P) : Throughout (OffPeg P Y) c ms := by
  induction ms generalizing c with
  | nil => exact start
  | cons m ms ih =>
    refine ⟨start, ih _ ?_ (fun m hm => avoids m (List.mem_cons_of_mem _ hm))⟩
    intro d hd
    by_cases eq : d = m.1
    · simpa [place, eq] using avoids m List.mem_cons_self (eq ▸ hd)
    · simpa [place, eq] using start d hd

/-- The concrete list corresponding to the predicate used for M in (8). -/
def outsideCandidates (x b : Fin n) (P : Fin p) (mark : Board n p) :=
  ((List.finRange b.val).map (belowIndex b)).filter (largerOutside x b P mark)

theorem outsideCandidates_spec (x b : Fin n) (P : Fin p) (mark : Board n p) (ms : List (Move n p)) :
    let Y := outsideCandidates x b P mark
    Y.Nodup ∧ Y.length = countBelow b (largerOutside x b P mark) ∧
      (∀ d, d ∈ Y ↔ largerOutside x b P mark d = true) ∧
      movesOf Y ms = ms.countP (fun m => largerOutside x b P mark m.1) := by
  let Y := outsideCandidates x b P mark
  have mem (d : Fin n) : d ∈ Y ↔ largerOutside x b P mark d = true := by
    refine ⟨fun hm => (List.mem_filter.mp hm).2, fun hd => List.mem_filter.mpr ⟨?_,hd⟩⟩
    have below := (of_decide_eq_true hd).2.1
    let i : Fin b.val := ⟨d.val,below⟩
    have memRange : i ∈ List.finRange b.val := by
      have hi : i.val < (List.finRange b.val).length := by simp
      simpa using List.getElem_mem (l := List.finRange b.val) hi
    exact List.mem_map.mpr ⟨i,memRange,rfl⟩
  have sorted : ((List.finRange b.val).map (belowIndex b)).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i t hi ht h
    simpa [belowIndex, Fin.lt_def] using h
  refine ⟨(sorted.filter _).imp (fun h => by omega), ?_, mem, ?_⟩
  · simp [outsideCandidates, countBelow, ← List.countP_eq_length_filter, List.countP_map, Function.comp_def]
  · unfold movesOf
    have eq : (fun m : Move n p => decide (m.1 ∈ Y)) = (fun m => largerOutside x b P mark m.1) := by
      funext m
      simp [mem m.1]
    exact congrArg (fun pred => ms.countP pred) eq

theorem candidates_stay_off (x b : Fin n) (P : Fin (sides+2)) (mark : Board n (sides+2)) (ms : List (Move n (sides+2)))
    (largest : ∀ m ∈ ms, m.2 = P → m.1 ≤ x) :
    Throughout (OffPeg P (outsideCandidates x b P mark)) mark ms := by
  have mem := (outsideCandidates_spec x b P mark ms).2.2.1
  apply off_peg_of_no_arrival
  · exact fun d hd => (of_decide_eq_true ((mem d).mp hd)).2.2
  · intro m hm hd hp
    have greater := (of_decide_eq_true ((mem _).mp hd)).1
    have := largest m hm hp
    omega

/-- A real large-disk move makes the destination an empty peg for all
retained smaller disks. This supplies the endpoint preparation hypothesis. -/
theorem vacant_at_large_move (P : Fin (sides+2)) (Y : List (Fin n)) (c : Board n (sides+2)) (m : Move n (sides+2))
    (legal : Legal c m) (smaller : ∀ d ∈ Y, d < m.1)
    (off : OffPeg P Y c) (dest : m.2 ≠ P) : VacantOnRemaining P Y c :=
  ⟨omitPeg P m.2, fun d hd eq => (legal.2 d (smaller d hd)).2 (omit_inj (off d hd) dest eq)⟩

private theorem empty_selection (P : Fin (sides+2)) (Y ds : List (Fin n)) (sub : ∀ d ∈ ds, d ∈ Y)
    (c : Board n (sides+2)) (vacant : VacantOnRemaining P Y c) : EmptyPeg (onRemaining P ds c) := by
  obtain ⟨q, hq⟩ := vacant
  exact ⟨q, fun i => hq _ (sub _ (List.get_mem ..))⟩

/-- Construct the evacuation on the remaining pegs. Before and after the middle
interval we follow the parked marks. Each join costs at most 3F and the
final relocation costs at most F, even when either exterior list is empty. -/
theorem tracking_inequality
    (P : Fin (sides+2)) (A X safe : Fin (sides+1)) (safeA : safe ≠ A) (safeX : safe ≠ X)
    (Y big : List (Fin n)) (unique : Y.Nodup) (sorted : big.Pairwise (· < ·))
    (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (j F : Nat) (hj : j ≤ Y.length) (costs : TrackingCosts j (sides+1) F)
    (c : Board n (sides+2)) (pre post : List (ParkingBlock n sides)) (middle : List (Move n (sides+2)))
    (start : onRemaining P big c = fun _ => A)
    (mark₀ mark₁ : Board n (sides+2)) (first : mark₀ = run c (parkingMoves pre))
    (last : mark₁ = run mark₀ middle)
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ middle)
    (off : Throughout (OffPeg P (Y++big)) mark₀ middle)
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnRemaining P Y mark₀) (empty₁ : VacantOnRemaining P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onRemaining P big (run mark₁ (parkingMoves post)))) :
    Y.length * evacuationDistance (j+big.length) A X ≤
      Y.length * (movesOf big (parkingMoves pre ++ middle ++ parkingMoves post) +
        (pre.length+post.length+7)*F) + j * movesOf Y middle := by
  obtain ⟨ds, len, increasing, sub, avg⟩ := least_moved_disks Y unique middle j hj
  subst j
  let p₀ := lastPark A pre
  have smaller i hi := cross i (sub i hi)
  have keep : Throughout (OffPeg P (ds++big)) mark₀ middle := by
    apply throughout_mono _ _ _ off
    intro u h d hd
    apply h
    rcases List.mem_append.mp hd with h | h
    · exact List.mem_append_left _ (sub _ h)
    · exact List.mem_append_right _ h
  have before := follow_parking ds.length F costs P big sorted A c pre prefixValid
  rw [start, join_const, ← first] at before
  have enter := ((costs.gather _ (empty_selection P Y ds sub mark₀ empty₀) p₀).back).above_fixed
    (onRemaining P big mark₀)
  have mid := replay_middle P ds big increasing sorted smaller mark₀ middle middleLegal keep
  rw [← last] at mid
  have leave := (costs.gather _ (empty_selection P Y ds sub mark₁ empty₁) safe).above_fixed
    (onRemaining P big mark₁)
  have after := follow_parking ds.length F costs P big sorted safe mark₁ post suffixValid
  have endMove := (costs.transfer (lastPark safe post) safe).above_fixed (onRemaining P big (run mark₁ (parkingMoves post)))
  obtain ⟨ms, legal, he, count⟩ :=
    (((((before.trans enter).trans mid).trans leave).trans after).trans endMove)
  have feasible : EvacuationLength (ds.length+big.length) A X ms.length := by
    refine ⟨ms, legal, ?_, rfl⟩
    rw [he]
    intro i
    rcases join_index (a := fun _ : Fin ds.length => safe) (b := onRemaining P big (run mark₁ (parkingMoves post))) i with
      ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]; exact ⟨safeA,safeX⟩
    · rw [ht]; exact finish t
  have dist := (evacuationDistance_spec feasible).2
  let other := movesOf big (parkingMoves pre ++ middle ++ parkingMoves post) + (pre.length+post.length+7)*F
  have bound : evacuationDistance (ds.length+big.length) A X ≤ other + movesOf ds middle := by
    dsimp only [other]
    simp only [movesOf, List.countP_append, Nat.add_mul] at count ⊢
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left Y.length bound)
    (by rw [Nat.mul_add]; exact Nat.add_le_add_left avg _)

end Hanoi
