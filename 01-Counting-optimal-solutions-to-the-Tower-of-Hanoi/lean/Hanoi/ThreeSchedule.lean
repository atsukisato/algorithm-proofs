module
public import Hanoi.Clearing
public import Hanoi.ThreeScheduleLabels

/-!
# The omitted peg in the three-peg transfer

At each move of a three-peg path exactly one peg is neither the source nor the
destination of that move. An optimal path has a periodic sequence of omitted
pegs. The proof starts from arbitrary legal move lists of minimum length.
-/

@[expose] public section
namespace Hanoi

/-- A transfer whose length attains the proved minimum. -/
def OptimalTransfer {n p : Nat} (s d : Fin p) (ms : List (Move n p)) : Prop :=
  LegalPath (fun _ => s) ms ∧ run (fun _ => s) ms = (fun _ => d) ∧
    ms.length = frameStewart p n

variable {n : Nat} {s d z : Fin 3}

/-- The disk index does not change when a new largest disk is added. -/
def extendThree (m : Move n 3) : Move (n+1) 3 := (m.1.castSucc, m.2)

private theorem restore_three (xs : List (Move (n+1) 3))
    (fixed : ∀ m ∈ xs, m.1 ≠ Fin.last n) :
    (belowMoves (Fin.last n) xs).map extendThree = xs := by
  induction xs with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨a, t⟩ := m
    have ne : a ≠ Fin.last n := fixed (a,t) List.mem_cons_self
    have small : a.val < (Fin.last n).val := by have := Fin.val_last n; omega
    rw [belowMoves, dite_eq_left small, List.map_cons, ih (fun u hu => fixed u (List.mem_cons_of_mem _ hu))]
    rfl

/-- Split a shortest three-peg path at the unique move of the largest
disk. The subpaths preserve the actual moves and their order. -/
theorem optimal_three_halves (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z)
    {ms : List (Move (n+1) 3)} (h : OptimalTransfer s d ms) :
    ∃ l r : List (Move n 3), ms = l.map extendThree ++ (Fin.last n, d) :: r.map extendThree ∧
      OptimalTransfer s z l ∧ OptimalTransfer z d r := by
  obtain ⟨legal,last,cost⟩ := h
  obtain ⟨xs,ys,rfl,fixed,eqlen,_,front,_,short,_⟩ :=
    shortest_clearing_halves (by decide) sd legal last cost
  let b := Fin.last n
  have left := restore_three xs (fun m hm => fixed m (List.mem_append_left _ hm))
  have right := restore_three ys (fun m hm => fixed m (List.mem_append_right _ hm))
  have meeting : run (fun _ => s) (belowMoves b xs) = fun _ => z := by
    funext i
    obtain ⟨off₁,off₂⟩ := short.evacuated i
    change run (fun _ => s) (belowMoves b xs) i ≠ s at off₁
    change run (fun _ => s) (belowMoves b xs) i ≠ d at off₂
    simp only [ne_eq, Fin.ext_iff] at off₁ off₂ sd sz dz ⊢
    omega
  obtain ⟨pre,post⟩ := (legalPath_append ..).mp legal
  obtain ⟨hl,el⟩ := project_below b _ _ pre
  obtain ⟨hr,er⟩ := project_below b _ _ post.2
  rw [run_append,run] at last
  rw [last] at er
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ _, ← el] at hr er
  change LegalPath (run (fun _ => s) (belowMoves b xs)) (belowMoves b ys) at hr
  change run (run (fun _ => s) (belowMoves b xs)) (belowMoves b ys) = fun _ => d at er
  rw [meeting] at hr er
  have ysLen := congrArg List.length right
  rw [List.length_map] at ysLen
  rw [List.length_append,List.length_cons,frameStewart_recurrence.1,Nat.pow_succ] at cost
  have len : xs.length = frameStewart 3 n := by rw [frameStewart_recurrence.1]; omega
  refine ⟨belowMoves b xs, belowMoves b ys, ?_, ⟨hl,meeting,front.trans len⟩,
    ⟨hr,er,ysLen.trans (eqlen.symm.trans len)⟩⟩
  rw [left,right]

/-- The omitted peg is defined at every step from the physical source
and target of its disk. -/
def thirdPeg (a t : Fin 3) : Fin 3 :=
  if a ≠ 0 ∧ t ≠ 0 then 0 else if a ≠ 1 ∧ t ≠ 1 then 1 else 2

theorem thirdPeg_spec : ∀ a t u : Fin 3, a ≠ t →
    (thirdPeg a t = u ↔ u ≠ a ∧ u ≠ t) := by decide

def omittedPegs (c : Board n 3) : List (Move n 3) → List (Fin 3)
  | [] => []
  | (i,t) :: ms => thirdPeg (c i) t :: omittedPegs (place c i t) ms

/-- The schedule in recursive order, before expressing it in terms of
the parity of the disk count. -/
def recursiveOmissions : Nat → Fin 3 → Fin 3 → Fin 3 → List (Fin 3)
  | 0, _, _, _ => []
  | k+1, a, t, u => recursiveOmissions k a u t ++ u :: recursiveOmissions k u t a

theorem lift_three_data (c : Board n 3) (a : Fin 3) (xs : List (Move n 3)) :
    run (withBase c a) (xs.map extendThree) = withBase (run c xs) a ∧
    omittedPegs (withBase c a) (xs.map extendThree) = omittedPegs c xs := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    have update : place (withBase c a) i.castSucc t = withBase (place c i t) a := by
      funext j
      refine Fin.lastCases (motive := fun j =>
        place (withBase c a) i.castSucc t j = withBase (place c i t) a j) ?_ ?_ j
      · have ne : Fin.last n ≠ i.castSucc := by have := Fin.castSucc_lt_last i; omega
        simp [place,withBase,ne]
      · intro j; simp [place,withBase,Fin.castSucc_inj]
    obtain ⟨last,pegs⟩ := ih (place c i t)
    simp only [List.map_cons, extendThree, run, omittedPegs, update, last, pegs]
    simp [withBase]

theorem omitted_append (c : Board n 3) (xs ys : List (Move n 3)) :
    omittedPegs c (xs ++ ys) = omittedPegs c xs ++ omittedPegs (run c xs) ys := by
  induction xs generalizing c with
  | nil => rfl
  | cons m xs ih =>
    obtain ⟨i,t⟩ := m
    rw [List.cons_append, omittedPegs, omittedPegs, run, ih, List.cons_append]

/-- The move list whose first half determines the legal insertion times.
This definition uses the usual recursive tower transfer, with no parity rule. -/
def threeMoves : (b : Nat) → Fin 3 → Fin 3 → Fin 3 → List (Move b 3)
  | 0, _, _, _ => []
  | b+1, a, t, u =>
    (threeMoves b a u t).map extendThree ++
      (Fin.last b, t) :: (threeMoves b u t a).map extendThree

/-- A shortest transfer has the recursive move list and omitted-peg schedule. -/
theorem moves_of_optimal (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z)
    {ms : List (Move n 3)} (h : OptimalTransfer s d ms) :
    ms = threeMoves n s d z ∧
    omittedPegs (fun _ => s) ms = recursiveOmissions n s d z := by
  induction n generalizing s d z with
  | zero =>
    have eq := h.2.2
    rw [frameStewart_recurrence.1,Nat.pow_zero,Nat.sub_self,List.length_eq_zero_iff] at eq
    subst ms
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := optimal_three_halves sd sz dz h
    obtain ⟨left,lpegs⟩ := ih sz sd dz.symm hl
    obtain ⟨right,rpegs⟩ := ih dz.symm sz.symm sd.symm hr
    constructor
    · rw [left, right, threeMoves]
    obtain ⟨arrive,left₁⟩ := lift_three_data (fun _ => s) s l
    obtain ⟨_,right₁⟩ := lift_three_data (fun _ => z) d r
    have base : withBase (n := n) (fun _ => s) s = fun _ => s := by
      funext i
      exact Fin.lastCases (by simp [withBase]) (fun _ => by simp [withBase]) i
    rw [base, hl.2.1] at arrive
    rw [base,lpegs] at left₁
    have update : place (withBase (n := n) (fun _ => z) s) (Fin.last n) d =
        withBase (fun _ => z) d := by
      funext i
      refine Fin.lastCases (motive := fun i =>
        place (withBase (n := n) (fun _ => z) s) (Fin.last n) d i =
          withBase (fun _ => z) d i) ?_ ?_ i
      · simp [place,withBase]
      · intro j
        have ne : j.castSucc ≠ Fin.last n := Fin.ne_of_lt (Fin.castSucc_lt_last j)
        simp [place,withBase,ne]
    have mid : thirdPeg (withBase (n := n) (fun _ => z) s (Fin.last n)) d = z := by
      simpa [withBase] using (thirdPeg_spec s d z sd).mpr ⟨sz.symm,dz.symm⟩
    rw [omitted_append, arrive, omittedPegs, update, mid, left₁, right₁, rpegs, recursiveOmissions]

/-- The recursive list realizes an optimal transfer from 0 to 1. -/
theorem three_moves_optimal (b : Nat) : OptimalTransfer 0 1 (threeMoves b 0 1 2) := by
  obtain ⟨ms,legal,finish,len⟩ := (frame_stewart_exact 3 b (by decide) 0 1 (by decide)).1
  have opt : OptimalTransfer 0 1 ms := ⟨legal,finish,len⟩
  rw [← (moves_of_optimal (by decide) (z := 2) (by decide) (by decide) opt).1]
  exact opt

private theorem omissions_length (b : Nat) (s d z : Fin 3) :
    (recursiveOmissions b s d z).length = 2^b-1 := by
  induction b generalizing s d z with
  | zero => rfl
  | succ b ih =>
    rw [recursiveOmissions, List.length_append, List.length_cons, ih, ih, Nat.pow_succ]
    have := Nat.pow_pos (n := b) (by decide : 0 < 2)
    omega

private theorem three_power_mod (b : Nat) : 2^b % 3 = if b%2 = 0 then 1 else 2 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.pow_succ]
    split at ih <;> split <;> omega

private theorem unused_first (k s d z i : Nat) :
    threeUnused k s z d i = threeUnused (k+1) s d z i := by
  unfold threeUnused
  by_cases e : k%2 = 0
  · simp [e,show (k+1)%2 ≠ 0 by omega]
  · simp [e,show (k+1)%2 = 0 by omega]

private theorem unused_middle (k s d z : Nat) :
    threeUnused (k+1) s d z (2^k-1) = z := by
  have h := three_power_mod k
  have p := Nat.pow_pos (n := k) (by decide : 0 < 2)
  unfold threeUnused
  split at h <;> repeat' first | rfl | split | omega

private theorem unused_second (k s d z i : Nat) (hi : 2^k ≤ i) :
    threeUnused k z d s (i-2^k) = threeUnused (k+1) s d z i := by
  have h := three_power_mod k
  unfold threeUnused
  split at h <;> repeat' first | rfl | split | omega

private theorem omissions_get (lab : Fin 3 → Nat) (b : Nat) (s d z : Fin 3)
    (i : Nat) (hi : i < (recursiveOmissions b s d z).length) :
    lab (recursiveOmissions b s d z)[i] = threeUnused b (lab s) (lab d) (lab z) i := by
  induction b generalizing s d z i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ b ih =>
    simp only [recursiveOmissions] at hi ⊢
    have len := omissions_length b s z d
    by_cases first : i < (recursiveOmissions b s z d).length
    · rw [List.getElem_append_left first,ih,unused_first]
    rw [List.getElem_append_right (Nat.le_of_not_lt first)]
    have positive := Nat.pow_pos (n := b) (by decide : 0 < 2)
    by_cases mid : i = 2^b-1
    · subst i
      rw [unused_middle]
      simp [len]
    have hi' : 2^b ≤ i := by omega
    have idx : i - (recursiveOmissions b s z d).length = (i-2^b) + 1 := by omega
    simp only [idx, List.getElem_cons_succ]
    rw [ih,unused_second _ _ _ _ _ hi']

/-- An optimal three-peg path omits the pegs with labels d, z, s in
cyclic order when n is even, and z, d, s when n is odd. Labels may be
those of the containing four-peg puzzle. -/
theorem optimal_three_unused (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z)
    {ms : List (Move n 3)} (h : OptimalTransfer s d ms) (lab : Fin 3 → Nat) :
    (omittedPegs (fun _ => s) ms).map lab =
      (List.range (2^n-1)).map (threeUnused n (lab s) (lab d) (lab z)) := by
  rw [(moves_of_optimal sd sz dz h).2]
  apply List.ext_getElem
  · rw [List.length_map,List.length_map,List.length_range,omissions_length]
  intro i hi hi'
  rw [List.getElem_map,List.getElem_map,List.getElem_range,omissions_get lab]

/-- The first half of the transfer gives the complete list of insertion
constraints before the largest disk moves. -/
theorem optimal_three_prefix (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z)
    {ms : List (Move n 3)} (h : OptimalTransfer s d ms) (lab : Fin 3 → Nat) :
    ((omittedPegs (fun _ => s) ms).take (ms.length / 2)).map lab =
      (List.range (2^(n-1)-1)).map (threeUnused n (lab s) (lab d) (lab z)) := by
  have len : (2^n-1)/2 = 2^(n-1)-1 := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.pow_succ,Nat.add_sub_cancel]
      omega
  rw [List.map_take, optimal_three_unused sd sz dz h lab,
    h.2.2,frameStewart_recurrence.1, ← List.map_take, List.take_range,
    Nat.min_eq_left (Nat.div_le_self _ _),len]

end Hanoi
end
