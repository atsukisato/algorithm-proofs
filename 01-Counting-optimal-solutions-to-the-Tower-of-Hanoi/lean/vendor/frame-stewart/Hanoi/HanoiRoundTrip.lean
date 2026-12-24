module

public import HanoiEvacuation

@[expose] public section

/-! Two disjoint evacuations at a move using a designated peg.
Disk numbers increase with size. Positions and paths are as in HanoiEvacuation. -/
namespace Hanoi

variable {n p h : Nat}

/-- Reverse a legal path, recovering each move's source from the board on
which it was made. Swapping pegs is unnecessary. -/
theorem path_backwards_counts (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, back.countP (fun m => m.1 == d)=ms.countP (fun m => m.1 == d) := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl, by simp⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨back, hb, he, hl, counts⟩ := ih _ tail
    have undo : Legal (place c d dst) (d, c d) := by
      refine ⟨by simpa [place] using Ne.symm step.1, ?_⟩
      intro i hi
      change i < d at hi
      have hd : i ≠ d := by omega
      simpa [place, hd] using (step.2 i hi).symm
    have restore : place (place c d dst) d (c d) = c := by
      funext i
      by_cases hi : i = d <;> simp [place, hi]
    refine ⟨back ++ [(d, c d)], (legalPath_append ..).mpr ⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · rw [show run c ((d, dst) :: ms) = run (place c d dst) ms from rfl, he]
      exact ⟨undo, True.intro⟩
    · simpa only [run_append, run, he] using restore
    · simp [hl]
    · intro i
      simp [List.countP_cons,counts]

theorem path_backwards_with_visits (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length ∧
      ∀ d, (∃ m ∈ ms, m.1 = d) → ∃ a ∈ back, a.1 = d := by
  obtain ⟨back,hb,he,len,counts⟩ := path_backwards_counts c ms legal
  refine ⟨back,hb,he,len,fun d ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < ms.countP (fun m => m.1 == d) := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨m,hm,eq⟩ := List.countP_pos_iff.mp pos
  exact ⟨m,hm,by simpa using eq⟩

theorem path_backwards (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ back, LegalPath (run c ms) back ∧ run (run c ms) back = c ∧ back.length = ms.length := by
  obtain ⟨back,hl,he,hc,_⟩ := path_backwards_with_visits c ms legal
  exact ⟨back,hl,he,hc⟩

/-- Project to any increasing choice of disks. The replay uses at most the
moves charged to a predicate containing the chosen disks. -/
theorem project_selected_throughout (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (P : Board h p → Prop) (inv : Throughout (fun u => P (u ∘ f)) c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) ∧ Throughout P (c ∘ f) replay := by
  have inj (i j : Fin h) (he : f i = f j) : i = j := by
    by_cases hl : i < j
    · have := order i j hl; omega
    by_cases hr : j < i
    · have := order j i hr; omega
    omega
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, Nat.le_refl _, inv⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    obtain ⟨step, tail⟩ := legal
    obtain ⟨replay, hl, he, count, stays⟩ := ih _ tail inv.2
    by_cases hit : ∃ i, f i = d
    · obtain ⟨i, rfl⟩ := hit
      have update : place c (f i) dst ∘ f = place (c ∘ f) i dst := by
        funext j
        by_cases hj : j = i
        · simp [place, hj]
        · have hne : f j ≠ f i := fun e => hj (inj j i e)
          simp [Function.comp_apply, place, hj, hne]
      rw [update] at hl he stays
      have hmove : Legal (c ∘ f) (i, dst) :=
        ⟨step.1, fun j hj => step.2 (f j) (order j i hj)⟩
      exact ⟨(i, dst) :: replay, ⟨hmove, hl⟩, he,
        by simpa [List.countP_cons, selected] using Nat.succ_le_succ count, inv.1, stays⟩
    · have update : place c d dst ∘ f = c ∘ f := by
        funext i
        have hne : f i ≠ d := fun e => hit ⟨i, e⟩
        simp [Function.comp_apply, place, hne]
      rw [update] at hl he stays
      refine ⟨replay, hl, he, ?_, stays⟩
      simp only [List.countP_cons]
      split <;> omega

theorem project_selected (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (charge : Fin n → Bool)
    (selected : ∀ i, charge (f i) = true)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ replay, LegalPath (c ∘ f) replay ∧ run (c ∘ f) replay = (run c ms) ∘ f ∧
      replay.length ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨ys,hl,he,hc,_⟩ := project_selected_throughout f order charge selected c ms legal
    (fun _ => True) (throughout_of_prefixes c ms (fun _ _ _ => True.intro))
  exact ⟨ys,hl,he,hc⟩

/-- Count only the smaller disks away from P. At a marked time this is bounded
by the manuscript's bound K on all small disks away from P. -/
def outsideBelow (x : Fin n) (P : Fin p) (c : Board n p) : Nat :=
  (List.finRange x.val).countP (fun i => !(c (belowIndex x i) == P))

private theorem choose_below (x : Fin n) (keep : Fin n → Bool) (size : Nat)
    (enough : size ≤ ((List.finRange x.val).filter (keep ∘ belowIndex x)).length) :
    ∃ f : Fin size → Fin n, (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < x) ∧ ∀ i, keep (f i) = true := by
  let disks := (List.finRange x.val).filter (keep ∘ belowIndex x)
  have sorted : (List.finRange x.val).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij
  have sd : disks.Pairwise (· < ·) := sorted.filter _
  have within (i : Fin size) : i.val < disks.length := Nat.lt_of_lt_of_le i.isLt enough
  let atIndex (i : Fin size) := disks[i.val]'(within i)
  refine ⟨fun i => belowIndex x (atIndex i), ?_, fun i => (atIndex i).isLt, ?_⟩
  · intro i j hij
    exact List.pairwise_iff_getElem.mp sd _ _ (within i) (within j) hij
  · intro i
    have mem : atIndex i ∈ disks := List.getElem_mem (within i)
    exact (List.mem_filter.mp mem).2

private theorem choose_on_peg (x : Fin n) (P : Fin p) (c : Board n p) (K : Nat)
    (outside : outsideBelow x P c ≤ K) :
    ∃ f : Fin (x.val - K) → Fin n, (∀ i j, i < j → f i < f j) ∧
      (∀ i, f i < x) ∧ ∀ i, c (f i) = P := by
  let onPeg := fun i => c i == P
  have splitCount := List.length_eq_countP_add_countP (onPeg ∘ belowIndex x) (l := List.finRange x.val)
  have hlength : x.val = ((List.finRange x.val).filter (onPeg ∘ belowIndex x)).length +
      outsideBelow x P c := by
    simpa only [List.length_finRange, outsideBelow, List.countP_eq_length_filter,
      decide_not, Bool.decide_eq_true, onPeg, Function.comp_def] using splitCount
  obtain ⟨f, hf, small, kept⟩ := choose_below x onPeg (x.val-K) (by omega)
  exact ⟨f, hf, small, fun i => beq_iff_eq.mp (kept i)⟩

/-- An evacuation starts with the entire chosen tower on P and finishes with
both P and Q empty. The endpoint on the other pegs is unrestricted. -/
def EvacuationLength (h : Nat) (P Q : Fin p) (l : Nat) : Prop :=
  ∃ ms : List (Move h p), LegalPath (fun _ => P) ms ∧
    Evacuated (fun peg => peg ≠ P ∧ peg ≠ Q) (run (fun _ => P) ms) ∧ ms.length = l

theorem least_witness {A : Nat → Prop} (ex : ∃ k, A k) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  obtain ⟨k, hk⟩ := ex
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ A j
    · obtain ⟨j, hj, ha⟩ := h
      exact ih j hj ha
    · exact ⟨k, hk, fun j hj => by
        by_cases hlt : j < k
        · exact False.elim (h ⟨j, hlt, hj⟩)
        · omega⟩

/-- Pick the smallest of the bottom disks of all occupied final pegs. -/
theorem smallest_bottom (c : Board n p) (pos : 0 < n) :
    ∃ b, LargerAvoid b (c b) c ∧ ∀ i, ∃ d, b ≤ d ∧ c d = c i := by
  have onPeg (i : Fin n) : ∃ d, c d = c i ∧ LargerAvoid d (c d) c := by
    let A := fun k => ∃ d : Fin n, k+d.val=n ∧ c d=c i
    have ex : ∃ k, A k := ⟨n-i.val,i,by have := i.isLt; omega,rfl⟩
    obtain ⟨k,⟨d,sum,same⟩,least⟩ := least_witness ex
    refine ⟨d,same,?_⟩
    intro e he eq
    have smaller := least (n-e.val) ⟨e,by have := e.isLt; omega,eq.trans same⟩
    omega
  let B := fun k => ∃ b : Fin n, b.val=k ∧ LargerAvoid b (c b) c
  obtain ⟨b,_,hb⟩ := onPeg ⟨0,pos⟩
  obtain ⟨k,⟨b,rank,hb⟩,least⟩ := least_witness (show ∃ k, B k from ⟨_,b,rfl,hb⟩)
  refine ⟨b,hb,?_⟩
  intro i
  obtain ⟨d,peg,hd⟩ := onPeg i
  have le := least d.val ⟨d,rfl,hd⟩
  exact ⟨d,show b.val ≤ d.val by omega,peg⟩

/-- Minimum for this ordered pair of pegs, with zero as the default on an
unreachable instance. Every use below constructs a feasible evacuation. -/
noncomputable def evacuationDistance (h : Nat) (P Q : Fin p) : Nat := by
  classical
  exact if ex : ∃ k, EvacuationLength h P Q k then (least_witness ex).choose else 0

theorem evacuationDistance_spec {P Q : Fin p} {l : Nat} (feasible : EvacuationLength h P Q l) :
    EvacuationLength h P Q (evacuationDistance h P Q) ∧ evacuationDistance h P Q ≤ l := by
  have ex : ∃ k, EvacuationLength h P Q k := ⟨l, feasible⟩
  simp only [evacuationDistance, dif_pos ex]
  exact ⟨(least_witness ex).choose_spec.1, (least_witness ex).choose_spec.2 _ feasible⟩

def movesBelow (x : Fin n) (ms : List (Move n p)) : Nat :=
  ms.countP (fun m => decide (m.1 < x))

/-- At the reuse of P by disk x, the disks selected at the two marked boards
may be different. Each side still pays for its own evacuation of x-K disks.
The middle move itself belongs to neither count. -/
theorem peg_reuse_two_evacuations (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (left right : List (Move n p))
    (legal : LegalPath c (left ++ (x, dst) :: right))
    (uses : (run c left x = P ∧ dst = Q) ∨ (run c left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P c ≤ K)
    (atRight : outsideBelow x P (run c (left ++ (x, dst) :: right)) ≤ K) :
    evacuationDistance (x.val-K) P Q ≤ movesBelow x left ∧
    evacuationDistance (x.val-K) P Q ≤ movesBelow x right := by
  let before := run c left
  let after := place before x dst
  have ⟨hl, hr⟩ := (legalPath_append ..).mp legal
  have hm : Legal before (x, dst) := hr.1
  have clear (d : Fin n) (hd : d < x) : before d ≠ P ∧ before d ≠ Q := by
    obtain ⟨hs, ht⟩ := hm.2 d hd
    rcases uses with ⟨a, b⟩ | ⟨a, b⟩ <;> change before x = _ at a
    · exact ⟨a ▸ hs, b ▸ ht⟩
    · exact ⟨b ▸ ht, a ▸ hs⟩
  obtain ⟨f, hf, small, starts⟩ := choose_on_peg x P c K atLeft
  obtain ⟨out, ho, hout, nout⟩ := project_selected f hf (fun d => decide (d < x))
    (fun i => decide_eq_true (small i)) c left hl
  have startEq : c ∘ f = fun _ => P := funext starts
  rw [startEq] at ho hout
  have feasibleOut : EvacuationLength (x.val-K) P Q out.length := by
    refine ⟨out, ho, ?_, rfl⟩
    rw [hout]
    exact fun i => clear _ (small i)
  have rightOutside : outsideBelow x P (run after right) ≤ K := by
    simpa only [run_append, run, after, before] using atRight
  obtain ⟨g, hg, small', ends⟩ := choose_on_peg x P (run after right) K rightOutside
  obtain ⟨ret, hret, endpoint, nret⟩ := project_selected g hg (fun d => decide (d < x))
    (fun i => decide_eq_true (small' i)) after right hr.2
  obtain ⟨back, hb, restored, nback⟩ := path_backwards _ _ hret
  have endEq : run (after ∘ g) ret = fun _ => P := endpoint.trans (funext ends)
  rw [endEq] at hb restored
  have feasibleBack : EvacuationLength (x.val-K) P Q ret.length := by
    refine ⟨back, hb, ?_, nback⟩
    rw [restored]
    intro i
    have ne : g i ≠ x := by have := small' i; omega
    simpa [after, Function.comp_apply, place, ne] using clear _ (small' i)
  exact ⟨Nat.le_trans (evacuationDistance_spec feasibleOut).2 nout,
    Nat.le_trans (evacuationDistance_spec feasibleBack).2 nret⟩

private theorem disjoint_charges (x : Fin n) (Y charge : Fin n → Bool)
    (separate : ∀ d, Y d = true → x < d)
    (covers : ∀ d, d < x ∨ Y d = true → charge d = true) (ms : List (Move n p)) :
    movesBelow x ms + ms.countP (fun m => Y m.1) ≤ ms.countP (fun m => charge m.1) := by
  induction ms with
  | nil => exact Nat.le_refl _
  | cons m ms ih =>
    simp only [movesBelow,List.countP_cons] at ih ⊢
    by_cases hs : m.1 < x
    · have paid := covers m.1 (Or.inl hs)
      have hy : Y m.1 = false := by cases he : Y m.1 <;> first | rfl | have := separate _ he; omega
      simp [hs,hy,paid]; omega
    · cases hy : Y m.1 with
      | true => simp [hs,hy,covers m.1 (Or.inr hy)]; omega
      | false => simp [hs,hy]; split <;> omega

/-- The two evacuations and the tracked moves have disjoint disk ranks.
Only moves accepted by the charge predicate enter the budget. -/
theorem peg_reuse_charged (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (lead left right trail : List (Move n p))
    (legal : LegalPath (run c lead) (left ++ (x,dst) :: right))
    (uses : (run (run c lead) left x = P ∧ dst = Q) ∨
            (run (run c lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run c lead) ≤ K)
    (atRight : outsideBelow x P (run (run c lead) (left ++ (x,dst) :: right)) ≤ K)
    (Y charge : Fin n → Bool) (separate : ∀ d, Y d = true → x < d)
    (covers : ∀ d, d < x ∨ Y d = true → charge d = true) :
    2 * evacuationDistance (x.val-K) P Q +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => Y m.1) ≤
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => charge m.1) := by
  have ⟨hout,hback⟩ := peg_reuse_two_evacuations x P Q dst K _ left right legal uses atLeft atRight
  have count := disjoint_charges (p := p) x Y charge separate covers
  have hl := count left
  have hr := count right
  have hlead := count lead
  have htrail := count trail
  have pivot : Y x = false := by cases he : Y x <;> first | rfl | have := separate x he; omega
  simp only [List.countP_append,List.countP_cons,pivot,Bool.false_eq_true,if_false]
  split <;> omega

/-- The specialization charging all moves, for a projected board. -/
theorem peg_reuse_budget (x : Fin n) (P Q dst : Fin p) (K : Nat)
    (c : Board n p) (lead left right trail : List (Move n p))
    (legal : LegalPath (run c lead) (left ++ (x,dst) :: right))
    (uses : (run (run c lead) left x = P ∧ dst = Q) ∨
            (run (run c lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run c lead) ≤ K)
    (atRight : outsideBelow x P (run (run c lead) (left ++ (x,dst) :: right)) ≤ K)
    (Y : Fin n → Bool) (separate : ∀ d, Y d = true → x < d) :
    2 * evacuationDistance (x.val-K) P Q +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => Y m.1) ≤
      (lead ++ left ++ (x,dst) :: (right ++ trail)).length := by
  simpa using peg_reuse_charged x P Q dst K c lead left right trail legal uses atLeft atRight
    Y (fun _ => true) separate (fun _ _ => rfl)

/-- A nonempty set of moves by a disk has a first occurrence, even if there
are later visits to the same peg. -/
theorem first_disk_move (b : Fin n) (ms : List (Move n p)) (visits : ∃ m ∈ ms, m.1 = b) :
    ∃ pre dst post, ms = pre ++ (b, dst) :: post ∧ ∀ m ∈ pre, m.1 ≠ b := by
  induction ms with
  | nil => simp at visits
  | cons m ms ih =>
    by_cases moves : m.1 = b
    · exact ⟨[], m.2, ms, by cases m; simp_all, by simp⟩
    · obtain ⟨a, ha, hd⟩ := visits
      rcases List.mem_cons.mp ha with h | h
      · exact False.elim (moves (h ▸ hd))
      · obtain ⟨pre, dst, post, eq, fixed⟩ := ih ⟨a, h, hd⟩
        refine ⟨m :: pre, dst, post, by simp [eq], ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact moves
        · exact fixed a h

theorem first_departure_charged (b : Fin n) (src : Fin p) (ms : List (Move n p))
    (legal : LegalPath (fun _ => src) ms) (visits : ∃ m ∈ ms, m.1 = b)
    (charge : Fin n → Bool) (selected : ∀ d, d ≤ b → charge d = true) :
    ∃ Q l, src ≠ Q ∧ EvacuationLength b.val src Q l ∧ l + 1 ≤ ms.countP (fun m => charge m.1) := by
  obtain ⟨pre, dst, post, rfl, fixed⟩ := first_disk_move b ms visits
  have ⟨hp, ht⟩ := (legalPath_append ..).mp legal
  have hm := ht.1
  have still := run_stationary (fun _ => src) b pre fixed
  have ⟨replay, hl, he, cost⟩ := project_selected (belowIndex b) (fun _ _ h => h)
    charge (fun i => selected _ (Nat.le_of_lt i.isLt)) _ pre hp
  have feasible : EvacuationLength b.val src dst replay.length := by
    refine ⟨replay, hl, ?_, rfl⟩
    change Evacuated _ (run ((fun _ => src) ∘ belowIndex b) replay)
    rw [he]
    intro i
    simpa [Function.comp_apply, still] using hm.2 (belowIndex b i) i.isLt
  refine ⟨dst, replay.length, by simpa [still] using hm.1, feasible, ?_⟩
  simp only [List.countP_append,List.countP_cons,selected b (Fin.le_refl b),if_true]
  omega



/-- Prefix estimate behind (7). Starting at a complete tower, cut at a
landing of b on P. Retain any increasing set of smaller disks. An actual
preparation from their marked board to the P-tower is included in the cost.
The landing may itself be b's first move. -/
theorem landing_prefix_charged (b : Fin n) (src P : Fin p)
    (pre post : List (Move n p)) (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (small : ∀ i, f i < b)
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move h p))
    (prepLegal : LegalPath (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep)
    (prepared : run (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep = fun _ => P)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true) :
    ∃ Q l₁ l₂, src ≠ Q ∧ P ≠ run (fun _ => src) pre b ∧
      EvacuationLength b.val src Q l₁ ∧ EvacuationLength h P (run (fun _ => src) pre b) l₂ ∧
      l₁ + 1 + l₂ ≤ (pre ++ (b,P) :: post).countP (fun m => charge m.1) + prep.length := by
  let before := run (fun _ => src) pre
  let after := place before b P
  have ⟨hp, hr⟩ := (legalPath_append ..).mp legal
  have hm : Legal before (b,P) := hr.1
  have endsAtLanding : LegalPath (fun _ => src) (pre ++ [(b,P)]) :=
    (legalPath_append ..).mpr ⟨hp, hm, True.intro⟩
  obtain ⟨Q, l₁, hQ, feasibleFirst, first⟩ := first_departure_charged b src _ endsAtLanding
    ⟨(b,P), List.mem_append_right _ (by simp), rfl⟩ charge covers
  obtain ⟨replay, hl, he, cost⟩ := project_selected f order charge (fun i => covers _ (Nat.le_of_lt (small i)))
    after post hr.2
  have join : run (after ∘ f) replay = run (fun _ => src) (pre ++ (b,P) :: post) ∘ f := by
    simpa only [run_append, run, after, before] using he
  have path := (legalPath_append (after ∘ f) replay prep).mpr ⟨hl, join ▸ prepLegal⟩
  obtain ⟨back, hb, hrestored, nback⟩ := path_backwards _ _ path
  have start : run (after ∘ f) (replay ++ prep) = fun _ => P := by
    simpa only [run_append, join] using prepared
  rw [start] at hb hrestored
  have feasible : EvacuationLength h P (before b) back.length := by
    refine ⟨back, hb, ?_, rfl⟩
    rw [hrestored]
    intro i
    have ne : f i ≠ b := by have := small i; omega
    simpa [after, Function.comp_apply, place, ne] using (hm.2 (f i) (small i)).symm
  refine ⟨Q, l₁, back.length, hQ, Ne.symm hm.1, feasibleFirst, feasible, ?_⟩
  simp only [List.length_append,List.countP_append,List.countP_cons,List.countP_nil,covers b (Fin.le_refl b),if_true] at nback first ⊢
  omega


/-- Full path length on a projected board. -/
theorem landing_prefix_evacuations (b : Fin n) (src P : Fin p)
    (pre post : List (Move n p)) (f : Fin h → Fin n)
    (order : ∀ i j, i < j → f i < f j) (small : ∀ i, f i < b)
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move h p))
    (prepLegal : LegalPath (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep)
    (prepared : run (run (fun _ => src) (pre ++ (b,P) :: post) ∘ f) prep = fun _ => P) :
    ∃ Q l₁ l₂, src ≠ Q ∧ P ≠ run (fun _ => src) pre b ∧
      EvacuationLength b.val src Q l₁ ∧ EvacuationLength h P (run (fun _ => src) pre b) l₂ ∧
      l₁ + 1 + l₂ ≤ (pre ++ (b,P) :: post).length + prep.length := by
  simpa using landing_prefix_charged b src P pre post f order small legal prep prepLegal prepared
    (fun _ => true) (fun _ _ => rfl)

/-! Relating the two-peg evacuation to a complete transfer of one more disk. -/

def withBase (c : Board n p) (base : Fin p) : Board (n+1) p :=
  Fin.lastCases (motive := fun _ => Fin p) base c

private theorem base_const (P : Fin p) :
    withBase (n := n) (fun _ => P) P = fun _ => P := by
  funext i
  exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase]) i

theorem lift_over_base (c : Board n p) (base : Fin p) (ms : List (Move n p))
    (legal : LegalPath c ms) :
    ∃ lifted, LegalPath (withBase c base) lifted ∧
      run (withBase c base) lifted = withBase (run c ms) base ∧ lifted.length = ms.length := by
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have update : place (withBase c base) d.castSucc dst = withBase (place c d dst) base := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        place (withBase c base) d.castSucc dst i = withBase (place c d dst) base i) _ _ i
      · have ne : Fin.last n ≠ d.castSucc := by have := Fin.castSucc_lt_last d; omega
        simp [place, withBase, ne]
      · intro j; simp [place, withBase, Fin.castSucc_inj]
    have canMove : Legal (withBase c base) (d.castSucc, dst) := by
      refine ⟨by simpa [withBase] using step.1, ?_⟩
      intro i hi
      change i < d.castSucc at hi
      have small : i.val < n := Nat.lt_trans hi d.isLt
      let j : Fin n := ⟨i.val, small⟩
      have eq : i = j.castSucc := Fin.ext rfl
      have hj : j < d := hi
      simpa [eq, withBase] using step.2 j hj
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d.castSucc, dst) :: rest, ⟨canMove, hl⟩, he, by simp [hc]⟩

theorem rename_pegs (σ : Fin p → Fin p) (inj : ∀ a b, σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms) :
    ∃ mapped, LegalPath (σ ∘ c) mapped ∧ run (σ ∘ c) mapped = σ ∘ run c ms ∧
      mapped.length = ms.length := by
  have preserves {a b} (h : a ≠ b) : σ a ≠ σ b := fun e => h (inj a b e)
  induction ms generalizing c with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨d, dst⟩ := m
    have ⟨step, tail⟩ := legal
    have move : Legal (σ ∘ c) (d, σ dst) :=
      ⟨preserves step.1, fun i hi => ⟨preserves (step.2 i hi).1, preserves (step.2 i hi).2⟩⟩
    have update : place (σ ∘ c) d (σ dst) = σ ∘ place c d dst := by
      funext i
      by_cases hd : i = d <;> simp [Function.comp_apply, place, hd]
    obtain ⟨rest, hl, he, hc⟩ := ih _ tail
    rw [← update] at hl he
    exact ⟨(d,σ dst) :: rest, ⟨move, hl⟩, he, by simp [hc]⟩

/-- Any evacuation of length l gives a legal complete transfer of h+1 disks
in exactly 2*l+1 moves. This is the direction needed to invoke the smaller
complete towers in the least-counterexample induction. -/
theorem tower_from_evacuation {P Q : Fin p} (distinct : P ≠ Q) {l : Nat}
    (feasible : EvacuationLength h P Q l) :
    ∃ ms : List (Move (h+1) p), LegalPath (fun _ => P) ms ∧
      run (fun _ => P) ms = (fun _ => Q) ∧ ms.length = 2*l+1 := by
  obtain ⟨out, legal, empty, lengthEq⟩ := feasible
  let start : Board h p := fun _ => P
  let cleared := run start out
  let swap := fun a : Fin p => if a = P then Q else if a = Q then P else a
  have twice (a : Fin p) : swap (swap a) = a := by
    by_cases hp : a = P <;> by_cases hq : a = Q <;> simp_all [swap, Ne.symm distinct]
  have inj (a b : Fin p) (e : swap a = swap b) : a = b := by
    simpa only [twice] using congrArg swap e
  have stable : swap ∘ cleared = cleared := by
    funext i
    have ⟨u, v⟩ := empty i
    change cleared i ≠ P at u
    change cleared i ≠ Q at v
    simp [Function.comp_apply, swap, u, v]
  obtain ⟨back, hb, he, nb⟩ := path_backwards start out legal
  obtain ⟨ret, hr, er, nr⟩ := rename_pegs swap inj cleared back hb
  rw [stable] at hr er
  have endRet : run cleared ret = fun _ => Q := by
    change run cleared back = start at he
    simpa [he, start, Function.comp_def, swap] using er
  obtain ⟨first, hfirst, efirst, nfirst⟩ := lift_over_base start P out legal
  obtain ⟨last, hlast, elast, nlast⟩ := lift_over_base cleared Q ret hr
  rw [endRet, base_const] at elast
  change run (withBase start P) first = withBase cleared P at efirst
  have starts : withBase start P = fun _ => P := base_const P
  rw [starts] at hfirst efirst
  let big := Fin.last h
  have pivot : Legal (withBase cleared P) (big,Q) := by
    refine ⟨by simpa [withBase, big] using distinct, ?_⟩
    intro i hi
    change i < Fin.last h at hi
    let j : Fin h := ⟨i.val, hi⟩
    have eq : i = j.castSucc := Fin.ext rfl
    simpa [eq, withBase, big] using (show cleared j ≠ P ∧ cleared j ≠ Q from empty j)
  have switched : place (withBase cleared P) big Q = withBase cleared Q := by
    funext i
    apply Fin.lastCases (motive := fun i =>
      place (withBase cleared P) big Q i = withBase cleared Q i) _ _ i
    · simp [big, withBase, place]
    · intro j
      have ne : j.castSucc ≠ big := by have := Fin.castSucc_lt_last j; dsimp [big]; omega
      simp [place, withBase, ne]
  refine ⟨first ++ (big,Q) :: last, (legalPath_append ..).mpr ⟨hfirst, ?_⟩, ?_, ?_⟩
  · rw [efirst]
    exact ⟨pivot, switched ▸ hlast⟩
  · simpa only [run_append, efirst, run, switched] using elast
  · simp only [List.length_append, List.length_cons]
    omega

/-- Lower bound for a complete transfer between any two distinct pegs. -/
def TowerLowerBound (n p H : Nat) : Prop :=
  ∀ (P Q : Fin p), P ≠ Q → ∀ ms : List (Move n p), LegalPath (fun _ => P) ms →
    run (fun _ => P) ms = (fun _ => Q) → H ≤ ms.length

theorem tower_bound_at_evacuation {P Q : Fin p} {l H : Nat} (distinct : P ≠ Q)
    (feasible : EvacuationLength h P Q l) (lower : TowerLowerBound (h+1) p H) :
    H ≤ 2*l + 1 := by
  obtain ⟨ms, legal, reached, len⟩ := tower_from_evacuation distinct feasible
  simpa [len] using lower P Q distinct ms legal reached

private theorem shortest_of_evacuation {A X : Fin p} {l : Nat} (path : EvacuationLength n A X l) :
    ∃ ms : List (Move n p), Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ ms.length ≤ l := by
  obtain ⟨⟨ms,legal,finish,len⟩,best⟩ := evacuationDistance_spec path
  refine ⟨ms,⟨legal,finish,fun xs hx ex => ?_⟩,by omega⟩
  have feasible : EvacuationLength n A X xs.length := ⟨xs,hx,ex,rfl⟩
  rw [len]; exact (evacuationDistance_spec feasible).2

/-- A short transfer forces a short *shortest* evacuation. Cut at the
first move of the largest disk. The reverse of the remaining path starts
at the destination tower and must move that disk at least once. The two
resulting evacuation lengths sum to at most the transfer length minus one. -/
theorem short_evacuation_of_tower_failure {H : Nat} (failure : ¬ TowerLowerBound (n+1) p H) :
    ∃ (A X : Fin p) (ms : List (Move n p)), A ≠ X ∧
      Shortest (fun q => q ≠ A ∧ q ≠ X) (fun _ => A) ms ∧ 2*ms.length+1 < H := by
  classical
  simp only [TowerLowerBound,Classical.not_forall,not_imp,Nat.not_le] at failure
  obtain ⟨src,dst,ne,ms,legal,endEq,short⟩ := failure
  let b := Fin.last n
  have moved (peg : Fin p) (xs : List (Move (n+1) p)) (diff : run (fun _ => peg) xs b ≠ peg) :
      ∃ m ∈ xs, m.1=b := by
    by_cases h : ∃ m ∈ xs, m.1=b
    · exact h
    · exact False.elim (diff (run_stationary _ b xs (fun m hm eq => h ⟨m,hm,eq⟩)))
  obtain ⟨front,tgt,tail,rfl,fixed⟩ := first_disk_move b ms (moved src ms (by rw [endEq]; exact ne.symm))
  obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have first := (legalPath_append (fun _ => src) front [(b,tgt)]).mpr ⟨hl,hr.1,True.intro⟩
  obtain ⟨q₁,l₁,ne₁,path₁,cost₁⟩ := first_departure_charged b src _ first
    ⟨_,List.mem_append_right _ (List.mem_cons_self (a := (b,tgt))),rfl⟩ (fun _ => true) (fun _ _ => rfl)
  obtain ⟨back,hb,restore,nb⟩ := path_backwards _ _ hr
  rw [run_append] at endEq
  rw [endEq] at hb restore
  have diff : run (fun _ => dst) back b ≠ dst := by rw [restore,run_stationary _ b front fixed]; exact ne
  obtain ⟨q₂,l₂,ne₂,path₂,cost₂⟩ := first_departure_charged b dst _ hb (moved dst back diff)
    (fun _ => true) (fun _ _ => rfl)
  simp at cost₁ cost₂ nb short
  by_cases left : l₁ ≤ l₂
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₁
    exact ⟨src,q₁,out,ne₁,best,by omega⟩
  · obtain ⟨out,best,len⟩ := shortest_of_evacuation path₂
    exact ⟨dst,q₂,out,ne₂,best,by omega⟩

def throughBoard (x : Fin n) (c : Board n p) : Board (x.val+1) p :=
  fun i => c ⟨i.val, Nat.lt_of_lt_of_le i.isLt x.isLt⟩

private def padded (n : Nat) (c : Board h p) (P : Fin p) : Board n p :=
  fun i => if hi : i.val < h then c ⟨i.val, hi⟩ else P

private theorem lift_padded (c : Board h p) (P : Fin p) (ms : List (Move h p))
    (legal : LegalPath c ms) (hn : h ≤ n) :
    ∃ lifted, LegalPath (padded n c P) lifted ∧
      run (padded n c P) lifted = padded n (run c ms) P ∧ lifted.length = ms.length := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction extra with
  | zero =>
    have same (a : Board h p) : padded h a P = a := by funext i; simp [padded, i.isLt]
    exact ⟨ms, by simpa [same] using legal, by simp [same], rfl⟩
  | succ k ih =>
    have grow (a : Board h p) : padded (h+k+1) a P = withBase (padded (h+k) a P) P := by
      funext i
      apply Fin.lastCases (motive := fun i =>
        padded (h+k+1) a P i = withBase (padded (h+k) a P) P i) _ _ i
      · simp [padded, withBase, show ¬ h+k < h by omega]
      · intro j; simp [padded, withBase]
    obtain ⟨small, hl, he, hc⟩ := ih (by omega)
    obtain ⟨big, hb, endBig, nbig⟩ := lift_over_base _ P small hl
    refine ⟨big, ?_, ?_, nbig.trans hc⟩
    · change LegalPath (padded (h+k+1) c P) big
      rwa [grow]
    · change run (padded (h+k+1) c P) big = padded (h+k+1) (run c ms) P
      simpa only [grow, he] using endBig

/-- At τ₀ the tracked set Y contains exactly the disks strictly between x
and b that are off P. Disk b itself is removed in the prefix evacuation. -/
def largerOutside (x b : Fin n) (P : Fin p) (mark : Board n p) (i : Fin n) : Bool :=
  decide (x < i ∧ i < b ∧ mark i ≠ P)

def countBelow (b : Fin n) (Y : Fin n → Bool) :=
  (List.finRange b.val).countP (Y ∘ belowIndex b)

/-- Delete b and Y. A preparation given only on disks 0,…,x still completes
the retained tower without increasing its cost, since the other retained
disks are already on P. -/
theorem prepare_retained (x b : Fin n) (P : Fin p) (mark : Board n p)
    (prep : List (Move (x.val+1) p))
    (legal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P) :
    let Y := largerOutside x b P mark
    ∃ (f : Fin (b.val-countBelow b Y) → Fin n) (short : List (Move (b.val-countBelow b Y) p)),
      (∀ i j, i < j → f i < f j) ∧ (∀ i, f i < b) ∧ LegalPath (mark ∘ f) short ∧
      run (mark ∘ f) short = (fun _ => P) ∧ short.length ≤ prep.length := by
  let Y := largerOutside x b P mark
  let keep := fun i => !(Y i)
  have partition := List.length_eq_countP_add_countP (Y ∘ belowIndex b) (l := List.finRange b.val)
  have total : b.val = countBelow b Y + ((List.finRange b.val).filter (keep ∘ belowIndex b)).length := by
    simpa [countBelow, keep, Function.comp_def, List.countP_eq_length_filter] using partition
  obtain ⟨f, order, small, kept⟩ := choose_below b keep (b.val-countBelow b Y) (by omega)
  obtain ⟨lifted, hl, he, hc⟩ := lift_padded (throughBoard x mark) P prep legal x.isLt
  obtain ⟨short, hs, es, ns⟩ := project_selected f order (fun _ => true) (fun _ => rfl) _ _ hl
  have agree : padded n (throughBoard x mark) P ∘ f = mark ∘ f := by
    funext i
    by_cases hi : (f i).val < x.val+1
    · simp [Function.comp_apply, padded, hi, throughBoard]
    · have hg : x < f i := by omega
      have atP : mark (f i) = P := by
        have hk := kept i
        simpa [keep, Y, largerOutside, hg, small i] using hk
      simp [Function.comp_apply, padded, hi, atP]
  rw [agree] at hs es
  refine ⟨f, short, order, small, hs, ?_, ?_⟩
  · rw [es, he, prepared]
    funext i
    simp [Function.comp_apply, padded]
  · simpa [hc] using ns

/-- Prefix estimate (7), charging only the selected disk ranks. -/
theorem marked_prefix_cost_charged (b x : Fin n) (src P : Fin p) (W R : Nat)
    (pre post : List (Move n p)) (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true) :
    W+R ≤ 2*((pre ++ (b,P) :: post).countP (fun m => charge m.1)+prep.length) := by
  obtain ⟨f,short,order,small,hl,he,hc⟩ := prepare_retained x b P mark prep prepLegal prepared
  obtain ⟨S,l₁,l₂,hS,hP,evac₁,evac₂,prefixCost⟩ :=
    landing_prefix_charged b src P pre post f order small prefixLegal short (atMark ▸ hl) (atMark ▸ he) charge covers
  have first := tower_bound_at_evacuation hS evac₁ lowerW
  have last := tower_bound_at_evacuation hP evac₂ lowerR
  omega

/-- Equation (8) on the full board with only small-disk moves in the budget. -/
theorem marked_interval_charged (b x : Fin n) (src P Q dst : Fin p) (K W R d : Nat)
    (pre post lead left right trail : List (Move n p))
    (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (windowLegal : LegalPath (run mark lead) (left ++ (x,dst) :: right))
    (uses : (run (run mark lead) left x = P ∧ dst = Q) ∨
            (run (run mark lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run mark lead) ≤ K)
    (atRight : outsideBelow x P (run (run mark lead) (left ++ (x,dst) :: right)) ≤ K)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true)
    (below : ∀ d, d < x → charge d = true)
    (budget : (pre ++ (b,P) :: post).countP (fun m => charge m.1) +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => charge m.1) + d ≤ W) :
    2 * (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => largerOutside x b P mark m.1) +
      2*d + R + 4*evacuationDistance (x.val-K) P Q ≤ W + 2*prep.length := by
  have prior := marked_prefix_cost_charged b x src P W R pre post prefixLegal mark atMark
    prep prepLegal prepared lowerW lowerR charge covers
  have window := peg_reuse_charged x P Q dst K mark lead left right trail windowLegal uses atLeft atRight
    (largerOutside x b P mark) charge (fun _ hi => (of_decide_eq_true hi).1)
    (fun d h => h.elim (below d) (fun mem => covers d (Nat.le_of_lt (of_decide_eq_true mem).2.1)))
  omega

/-- The integer form of (8) for a reused peg. The prepared prefix ends at τ₀.
The marked interval begins there, with lead and trail allowed on either side
of the two nearest marks. W and R are lower bounds on the two smaller complete
towers in (7). Any unused small-move budget after τ₁ is allowed.

Writing M for the Y-moves, e for the evacuation distance, and B for
prep.length, the conclusion is 2*M + 2*d + R + 4*e ≤ W + 2*B.
Equivalently M ≤ (W-R)/2 - d + (B-2*e), with signed arithmetic. -/
theorem marked_interval_cancellation (b x : Fin n) (src P Q dst : Fin p) (K W R d : Nat)
    (pre post lead left right trail : List (Move n p))
    (prefixLegal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (prep : List (Move (x.val+1) p)) (prepLegal : LegalPath (throughBoard x mark) prep)
    (prepared : run (throughBoard x mark) prep = fun _ => P)
    (windowLegal : LegalPath (run mark lead) (left ++ (x,dst) :: right))
    (uses : (run (run mark lead) left x = P ∧ dst = Q) ∨
            (run (run mark lead) left x = Q ∧ dst = P))
    (atLeft : outsideBelow x P (run mark lead) ≤ K)
    (atRight : outsideBelow x P (run (run mark lead) (left ++ (x,dst) :: right)) ≤ K)
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-countBelow b (largerOutside x b P mark)+1) p R)
    (budget : (pre ++ (b,P) :: post).length +
      (lead ++ left ++ (x,dst) :: (right ++ trail)).length + d ≤ W) :
    2 * (lead ++ left ++ (x,dst) :: (right ++ trail)).countP (fun m => largerOutside x b P mark m.1) +
      2*d + R + 4*evacuationDistance (x.val-K) P Q ≤ W + 2*prep.length := by
  simpa using marked_interval_charged b x src P Q dst K W R d pre post lead left right trail
    prefixLegal mark atMark prep prepLegal prepared windowLegal uses atLeft atRight lowerW lowerR
    (fun _ => true) (fun _ _ => rfl) (fun _ _ => rfl) (by simpa using budget)

/-- Equation (8) on the full board when there is no reuse. -/
theorem marked_without_reuse_charged (b : Fin n) (src P : Fin p) (W R d : Nat)
    (pre post window : List (Move n p))
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-outsideBelow b P mark+1) p R)
    (charge : Fin n → Bool) (covers : ∀ d, d ≤ b → charge d = true)
    (budget : (pre ++ (b,P) :: post).countP (fun m => charge m.1) + window.countP (fun m => charge m.1) + d ≤ W) :
    2 * window.countP (fun m => decide (m.1 < b ∧ mark m.1 ≠ P)) + 2*d + R ≤ W := by
  obtain ⟨f, order, small, onPeg⟩ := choose_on_peg b P mark (outsideBelow b P mark) (Nat.le_refl _)
  have gathered : run (mark ∘ f) [] = (fun _ => P) := funext onPeg
  obtain ⟨S, l₁, l₂, hS, hP, evac₁, evac₂, prefixCost⟩ :=
    landing_prefix_charged b src P pre post f order small legal [] True.intro (atMark ▸ gathered) charge covers
  have first := tower_bound_at_evacuation hS evac₁ lowerW
  have last := tower_bound_at_evacuation hP evac₂ lowerR
  have counted := List.countP_mono_left (l := window) (p := fun m : Move n p => decide (m.1 < b ∧ mark m.1 ≠ P))
    (q := fun m => charge m.1) (fun m _ h => covers _ (Nat.le_of_lt (of_decide_eq_true h).1))
  simp only [List.length_nil, Nat.add_zero] at prefixCost
  omega

/-- The x=-1 branch of (8). At the mark, removing the disks off P leaves
a complete tower on P, so the preparation is empty. Bounding later tracked
moves by the length of the whole interval already suffices. -/
theorem marked_interval_without_reuse (b : Fin n) (src P : Fin p) (W R d : Nat)
    (pre post window : List (Move n p))
    (legal : LegalPath (fun _ => src) (pre ++ (b,P) :: post))
    (mark : Board n p) (atMark : mark = run (fun _ => src) (pre ++ (b,P) :: post))
    (lowerW : TowerLowerBound (b.val+1) p W)
    (lowerR : TowerLowerBound (b.val-outsideBelow b P mark+1) p R)
    (budget : (pre ++ (b,P) :: post).length + window.length + d ≤ W) :
    2 * window.countP (fun m => decide (m.1 < b ∧ mark m.1 ≠ P)) + 2*d + R ≤ W := by
  simpa using marked_without_reuse_charged b src P W R d pre post window legal mark atMark lowerW lowerR
    (fun _ => true) (fun _ _ => rfl) (by simpa using budget)

end Hanoi
