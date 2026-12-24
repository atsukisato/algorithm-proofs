module
public import Hanoi.SeedBitmap

/-! Count marked shortest transfers using the reachability bitmaps and prove the count correct. -/

@[expose] public section
namespace Hanoi.SeedProof

def forceNat {α} (v : Nat) (f : Nat → α) : α :=
  match v with
  | 0 => f 0
  | i+1 => f (i+1)

def concatN (f : Nat → List Nat) : Nat → List Nat
  | 0 => []
  | m+1 => concatN f m ++ f m

/-- Test the bit by masking in place. This avoids retaining a shifted
copy of an entire board bitmap at each visited vertex. -/
def hit (x i : Nat) : Bool := (x &&& (1 <<< i)) != 0

theorem hit_eq (x i : Nat) : hit x i = x.testBit i := by
  have sh : 1 <<< i = 2^i := by simp [Nat.shiftLeft_eq]
  rw [Bool.eq_iff_iff,hit,sh,bne_iff_ne]
  constructor
  · intro h
    cases falsebit : x.testBit i with
    | true => rfl
    | false =>
      apply False.elim
      apply h
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases eq : i = j
      · subst j; simp [falsebit]
      · simp [eq]
  · intro h e
    have := congrArg (fun n : Nat => n.testBit i) e
    simp [Nat.testBit_and,h] at this

def edges (n t x : Nat) : List Nat :=
  concatN (fun i => forceNat (digit x i) (fun a => concatN (fun b =>
    if a ≠ b ∧ hit (layer i a b n) x then
      let y := x - a*4^i + b*4^i
      if hit (live n t) y then [y] else []
    else []) 4)) n

def consume (x : Nat) (tail : List Nat → Nat) : List Nat → Nat
  | [] => tail []
  | a::w => tail (a::w) + (if Nat.testBit a x then consume x tail w else 0)

def walk (n : Nat) : Nat → Nat → List Nat → Nat
  | 0, x => consume x (fun w => if Nat.testBit (live n 0) x && w.isEmpty then 1 else 0)
  | t+1, x => consume x (fun w => total (edges n t x)
    (fun y => forceNat y (fun z => walk n t z w)))

def bitword (n s d : Nat) (w : MarkWord) : List Nat :=
  w.map fun a => shape (fun _ peg => hasPeg (labelPeg s d peg) a) n
theorem force_eq {α} (v : Nat) (f : Nat → α) : forceNat v f = f v := by
  cases v <;> rfl

theorem total_concat (f : Nat → List Nat) (g : Nat → Nat) (n : Nat) :
    total (concatN f n) g = total (List.finRange n) (fun i => total (f i) g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [concatN, total_append, ih, List.finRange_succ_last, total_append, total_map,
      total_cons, total_nil]
    rfl

theorem total_edges {n : Nat} {x : State n} (ok : Valid x) (t : Nat) (g : Nat → Nat) :
    total (edges n t (index x)) g =
      total (List.finRange n) (fun i => total (List.finRange 4) (fun b =>
        if legal x i b ∧ (live n t).testBit (index (move x i b)) = true
        then g (index (move x i b)) else 0)) := by
  rw [edges, total_concat]
  apply total_congr
  intro i
  rw [force_eq, index_digit ok, total_concat]
  apply total_congr
  intro b
  simp only [hit_eq, layer_iff ok i, legal, true_and]
  obtain ⟨r,hx,hy⟩ := index_move x i b
  simp only [hx, Nat.add_sub_cancel,hy]
  split
  · rename_i hl
    split
    · rename_i pos
      rw [ite_eq_left (And.intro hl pos),total_cons,total_nil,Nat.add_zero]
    · rename_i neg
      rw [ite_eq_right (fun h => neg h.2),total_nil]
  · rename_i hn
    simp [hn]

theorem marks_cons (x : MarkRow) (L : Timeline) (a : MarkLetter) (w : MarkWord) :
    marks (x::L) (a::w) = marks L (a::w) +
      (if x a then marks (x::L) w else 0) := by
  have same (u : MarkWord) : marks [x] (a::u) = if x a then marks [x] u else 0 := by
    rw [← marks_reverse, List.reverse_singleton, List.reverse_cons, marks_last]
    cases h : x a
    · simp [atMark,h]
    · simpa [atMark,h] using marks_reverse [x] u
  rw [show x :: L = [x] ++ L from rfl, marks_append, marks_append [x] L w,
    splitsOf,total_cons,total_map]
  cases h : x a <;> simp only [marks_empty, Nat.one_mul, same,h,↓reduceIte,
    Bool.false_eq_true,Nat.zero_mul,total_zero]

theorem marks_nil (w : MarkWord) : marks [] w = if w.isEmpty then 1 else 0 := by
  rw [← marks_reverse]
  cases w with
  | nil => rfl
  | cons => simp [marks_last,atMark]

private theorem consume_total {n : Nat} {x : State n} (ok : Valid x)
    (s d : Nat) (ys : List (List (State n))) (tail : List Nat → Nat)
    (spec : ∀ w, tail (bitword n s d w) =
      total ys (fun xs => marks (xs.map (boardRow s d)) w)) (w : MarkWord) :
    consume (index x) tail (bitword n s d w) =
      total ys (fun xs => marks (boardRow s d x :: xs.map (boardRow s d)) w) := by
  induction w with
  | nil =>
    rw [show bitword n s d [] = [] from rfl, consume]
    simpa only [marks_empty, bitword,List.map_nil] using spec []
  | cons a w ih =>
    let p := fun (_ peg : Nat) => hasPeg (labelPeg s d peg) a
    have h : (shape p n).testBit (index x) = boardRow s d x a := by
      rw [Bool.eq_iff_iff,shape_at _ ok,boardRow,decide_eq_true_iff]
    have e : bitword n s d (a::w) = shape p n :: bitword n s d w := rfl
    rw [e, consume, h, ← e, spec, ih]
    cases ha : boardRow s d x a <;>
      simp only [marks_cons,ha,↓reduceIte,Bool.false_eq_true,Nat.add_zero,total_add]

theorem walk_spec {n : Nat} (s d t : Nat) {x : State n} (ok : Valid x) (w : MarkWord) :
    walk n t (index x) (bitword n s d w) =
      total (paths 4 t x) (fun xs => marks (boardRow s d x :: xs.map (boardRow s d)) w) := by
  induction t generalizing x w with
  | zero =>
    rw [walk]
    apply consume_total ok
    intro u
    simp only [live, Bool.and_eq_true,shape_at _ ok,beq_iff_eq,paths]
    by_cases h : ∀ i, x i = 1 <;> simp [h,bitword,marks_nil]
  | succ t ih =>
    rw [walk]
    apply consume_total ok
    intro u
    rw [total_edges ok,paths,total_bind]
    apply total_congr
    intro i
    rw [total_bind]
    apply total_congr
    intro b
    simp only [force_eq]
    by_cases l : legal x i b
    · rw [ite_eq_left l, total_map, ih (valid_move ok i b)]
      by_cases hit : (live n t).testBit (index (move x i b)) = true
      · rw [ite_eq_left (And.intro l hit)]
        rfl
      · have empty : paths 4 t (move x i b) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro xs h
          exact hit (live_of_path (valid_move ok i b) h)
        simp [empty]
    · simp [l]

theorem index_initial (n : Nat) : index (n := n) (fun _ => 0) = 0 := by
  have e : atDisk (n := n) (fun _ => 0) = fun _ => 0 := by
    funext i
    simp [atDisk]
  rw [index,e]
  clear e
  induction n <;> simp [code, *]

theorem boardRow_const {n : Nat} (hn : 0 < n) (s d p : Nat) :
    boardRow (n := n) s d (fun _ => p) = hasPeg (labelPeg s d p) := by
  funext a
  rw [Bool.eq_iff_iff,boardRow,decide_eq_true_iff]
  exact ⟨fun h => h ⟨0,hn⟩,fun h _ => h⟩

theorem observed_spec {n : Nat} (hn : 0 < n) (s d : Nat) (w : MarkWord) :
    observed n s d w = walk n (FourTable.steps n) 0 (bitword n s d w) := by
  have ok : Valid (n := n) (fun _ => 0) := fun _ => (by decide : 0 < 4)
  have eq := walk_spec s d (FourTable.steps n) ok w
  rw [index_initial,boardRow_const hn] at eq
  rw [eq, observed,traces,total_map]
  rfl

end Hanoi.SeedProof
end
