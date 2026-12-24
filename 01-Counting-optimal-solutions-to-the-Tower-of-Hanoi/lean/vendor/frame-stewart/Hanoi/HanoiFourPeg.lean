module

public import HanoiTracking

@[expose] public section

/-! Construct the four-peg costs used at the two joins of the tracking proof.
The Frame–Stewart value is the least cost of a split plan. Optimality of this
algorithm among *all* paths is not needed for these upper bounds. -/
namespace Hanoi

variable {j k p : Nat}

private def lowPart (c : Board (j+k) p) : Board j p := fun i => c ⟨i.val, by omega⟩
private def highPart (c : Board (j+k) p) : Board k p := fun i => c ⟨j+i.val, by omega⟩

private theorem split_board (c : Board (j+k) p) : joinRanks (lowPart c) (highPart c) = c := by
  funext i
  simp only [joinRanks, lowPart, highPart]; split
  · rfl
  · congr 1; apply Fin.ext; simp only; omega

private theorem uniform (a : Fin p) :
    joinRanks (j := j) (k := k) (fun _ => a) (fun _ => a) = fun _ => a := by
  funext i; simp [joinRanks]

private def includePeg (P : Fin (p+1)) (a : Fin p) : Fin (p+1) :=
  if a.val < P.val then ⟨a.val, by omega⟩ else ⟨a.val+1, by omega⟩

private def removePeg (P a : Fin (p+1)) (ha : a ≠ P) : Fin p :=
  if h : a.val < P.val then ⟨a.val, by have := P.isLt; omega⟩ else ⟨a.val-1, by have := a.isLt; omega⟩

private theorem include_inj (P : Fin (p+1)) (a b : Fin p) (e : includePeg P a = includePeg P b) : a = b := by
  have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> split at v <;> simp only at v <;> omega

private theorem include_other (P : Fin (p+1)) (a : Fin p) : P ≠ includePeg P a := by
  intro e; have v := congrArg Fin.val e
  unfold includePeg at v; split at v <;> simp only at v <;> omega

private theorem include_remove (P a : Fin (p+1)) (h : a ≠ P) : includePeg P (removePeg P a h) = a := by
  apply Fin.ext
  by_cases ha : a.val < P.val
  · simp [includePeg, removePeg, ha]
  · have le : P.val ≤ a.val-1 := by omega
    simp [includePeg, removePeg, ha, show ¬a.val-1 < P.val by omega]; omega

/-- A legal path on the remaining p pegs lifts to the larger disks while
the whole small tower stays on the omitted peg. -/
private theorem under_parked {a b : Board k p} {l : Nat} (r : Reach a b l) (P : Fin (p+1)) :
    Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ b)) l := by
  obtain ⟨ms, hl, rfl, count⟩ := r
  suffices path : Reach (joinRanks (j := j) (fun _ => P) (includePeg P ∘ a))
      (joinRanks (fun _ => P) (includePeg P ∘ run a ms)) ms.length from path.weaken count
  clear count
  induction ms generalizing a with
  | nil => exact Reach.refl _
  | cons m ms ih =>
    obtain ⟨d,dst⟩ := m
    let t : Fin (j+k) := ⟨j+d.val, by omega⟩
    let board := fun c : Board k p => joinRanks (j := j) (fun _ => P) (includePeg P ∘ c)
    have large : ¬j+d.val < j := by omega
    have sub : j+d.val-j = d.val := by omega
    have here : board a t = includePeg P (a d) := by simp [board, t, joinRanks, large, sub]
    have step : Legal (board a) (t,includePeg P dst) := by
      refine ⟨?_, ?_⟩
      · rw [show (t,includePeg P dst).1 = t from rfl, here]
        exact fun eq => hl.1.1 (include_inj _ _ _ eq)
      · intro i hi
        change i.val < j+d.val at hi
        change board a i ≠ board a t ∧ board a i ≠ includePeg P dst
        rw [here]
        by_cases lo : i.val < j
        · simpa [board, joinRanks, lo] using And.intro (include_other P (a d)) (include_other P dst)
        · let e : Fin k := ⟨i.val-j, by omega⟩
          have less : e < d := by change i.val-j < d.val; omega
          have ⟨u,v⟩ := hl.1.2 e less
          simpa [board, joinRanks, lo, e] using And.intro
            (fun eq => u (include_inj _ _ _ eq)) (fun eq => v (include_inj _ _ _ eq))
    have update : place (board a) t (includePeg P dst) = board (place a d dst) := by
      funext i
      by_cases lo : i.val < j
      · have ne : i ≠ t := by intro eq; have := congrArg Fin.val eq; dsimp [t] at this; omega
        simp [board, joinRanks, lo, place, ne]
      · by_cases eq : i = t
        · subst i; simp [board, joinRanks, t, place, large, sub, Fin.ext_iff]
        · have ne : i.val-j ≠ d.val := by
            intro same
            apply eq; apply Fin.ext; change i.val = j+d.val; omega
          simp [board, joinRanks, lo, place, Fin.ext_iff, ne, eq, t, show i.val ≠ j+d.val by omega]
    obtain ⟨rest, legal, he, len⟩ := ih hl.2
    change LegalPath (board (place a d dst)) rest at legal
    change run (board (place a d dst)) rest = _ at he
    rw [← update] at legal he
    exact ⟨(t,includePeg P dst)::rest, ⟨step,legal⟩, he, Nat.succ_le_succ len⟩

private def threeCost : Nat → Nat
  | 0 => 0
  | n+1 => 2*threeCost n+1

private theorem threeCost_eq (n : Nat) : threeCost n = 2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [threeCost, ih, Nat.pow_succ]; have := Nat.two_pow_pos n; omega

theorem spare_peg {p : Nat} (hp : 3 ≤ p) (a b : Fin p) :
    ∃ s : Fin p, s ≠ a ∧ s ≠ b := by
  by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
  · exact ⟨⟨0,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
  · exact ⟨⟨1,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  exact ⟨⟨2,by omega⟩, by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩

private theorem move_base {p n : Nat} (s old target : Fin (p+1))
    (so : s ≠ old) (st : s ≠ target) (different : old ≠ target) :
    Reach (joinRanks (j := n) (k := 1) (fun _ => s) (fun _ => old))
      (joinRanks (fun _ => s) (fun _ => target)) 1 := by
  let u := removePeg s old (Ne.symm so)
  let v := removePeg s target (Ne.symm st)
  have uv : u ≠ v := by
    intro eq
    have e := congrArg (includePeg s) eq
    exact different (by simpa [u,v,include_remove] using e)
  have one : Reach (n := 1) (fun _ => u) (fun _ => v) 1 := by
    refine ⟨[(0,v)], ⟨⟨uv, ?_⟩, True.intro⟩, ?_, Nat.le_refl _⟩
    · intro i hi; change i.val < 0 at hi; omega
    · funext i; have eq : i = 0 := by omega
      simp [run,place,eq]
  simpa only [Function.comp_def,u,v,include_remove] using under_parked (j := n) one s

/-- On three pegs an arbitrary board can be gathered onto any peg in 2^n-1 moves. -/
private theorem gather_three (n : Nat) (c : Board n 3) (target : Fin 3) :
    Reach c (fun _ => target) (threeCost n) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have small := (ih (lowPart (k := 1) c) target).above_fixed (highPart (j := n) c)
      rw [split_board, base, same, uniform] at small
      exact small.weaken (by simp [threeCost]; omega)
    · obtain ⟨s, so, st⟩ := spare_peg (by decide) old target
      have s1 := (ih (lowPart (k := 1) c) s).above_fixed (highPart (j := n) c)
      rw [split_board, base] at s1
      have pivot := move_base (n := n) s old target so st same
      have s2 := (ih (fun _ => s) target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at s2
      exact ((s1.trans pivot).trans s2).weaken (by simp [threeCost]; omega)

theorem three_transfer (n : Nat) (a b : Fin 3) :
    Reach (n := n) (fun _ => a) (fun _ => b) (2^n-1) := by
  simpa only [threeCost_eq] using gather_three n (fun _ => a) b

/-- The Frame–Stewart splits for four pegs. The larger group is nonempty. -/
inductive FourSplitPlan : Nat → Nat → Prop where
  | empty : FourSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FourSplitPlan u f) :
      FourSplitPlan (u+(v+1)) (2*f + (2^(v+1)-1))

private theorem gather_around_park (c : Board k 4) (Q T : Fin 4)
    (outside : ∀ i, c i ≠ Q) (target : T ≠ Q) :
    Reach (joinRanks (j := j) (fun _ => Q) c) (joinRanks (fun _ => Q) (fun _ => T)) (2^k-1) := by
  let moved : Board k 3 := fun i => removePeg Q (c i) (outside i)
  have back : includePeg Q ∘ moved = c := by funext i; simp [moved, include_remove]
  have lifted := under_parked (j := j) (gather_three k moved (removePeg Q T target)) Q
  simpa [back, Function.comp_def, moved, include_remove, threeCost_eq] using lifted

theorem costs_of_four_plan {n f : Nat} (plan : FourSplitPlan n f) : FourPegCosts n f := by
  induction plan with
  | empty =>
    have unique (a b : Board 0 4) : a = b := funext (fun i => Fin.elim0 i)
    constructor
    · intro a b; rw [unique (fun _ : Fin 0 => a) (fun _ => b)]; exact Reach.refl _
    · intro c _ a; rw [unique c (fun _ => a)]; exact Reach.refl _
  | @split u f v _ ih =>
    let g := 2^(v+1)-1
    have transfer (a b : Fin 4) :
        Reach (n := u+(v+1)) (fun _ => a) (fun _ => b) (2*f+g) := by
      obtain ⟨Q,qa,qb⟩ := spare_peg (by decide) a b
      have first := (ih.transfer a Q).above_fixed (k := v+1) (fun _ => a)
      have middle := gather_around_park (j := u) (k := v+1) (fun _ => a) Q b (fun _ => Ne.symm qa) (Ne.symm qb)
      have last := (ih.transfer Q b).above_fixed (k := v+1) (fun _ => b)
      rw [uniform] at first last
      exact ((first.trans middle).trans last).weaken (by dsimp [g]; omega)
    refine ⟨transfer, ?_⟩
    intro c empty target
    obtain ⟨Q,unused⟩ := empty
    obtain ⟨alt,other,_⟩ := spare_peg (by decide) Q Q
    let T := if target = Q then alt else target
    have ht : T ≠ Q := by by_cases h : target = Q <;> simp [T, h, other]
    have lowEmpty : EmptyPeg (lowPart (j := u) (k := v+1) c) := ⟨Q, fun i => unused _⟩
    have small := (ih.gather _ lowEmpty Q).above_fixed (highPart c)
    rw [split_board] at small
    have middle := gather_around_park (j := u) (highPart (j := u) c) Q T (fun i => unused _) ht
    have last := (ih.transfer Q T).above_fixed (k := v+1) (fun _ => T)
    rw [uniform] at last
    exact (((small.trans middle).trans last).trans (transfer T target)).weaken (by dsimp [g]; omega)

theorem has_plan (n : Nat) : ∃ l, FourSplitPlan n l := by
  cases n with
  | zero => exact ⟨_, .empty⟩
  | succ n => exact ⟨2^(n+1)-1, by simpa using FourSplitPlan.split (u := 0) n .empty⟩

/-- Minimum over the standard split recurrence, independently of any distance
lower bound or conjecture. -/
noncomputable def frameFour (n : Nat) := (least_witness (has_plan n)).choose

theorem frameFour_spec (n : Nat) :
    FourSplitPlan n (frameFour n) ∧ ∀ l, FourSplitPlan n l → frameFour n ≤ l :=
  (least_witness (has_plan n)).choose_spec

theorem frameFour_costs (n : Nat) : FourPegCosts n (frameFour n) :=
  costs_of_four_plan (frameFour_spec n).1

/-- Compose any two tower transfer algorithms. Their budgets may
come from actual shortcuts in either part of the split. -/
theorem split_transfer {p u k f g : Nat} (hp : 3 ≤ p+1)
    (small : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (large : ∀ a b : Fin p, Reach (n := k) (fun _ => a) (fun _ => b) g)
    (a b : Fin (p+1)) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+g) := by
  obtain ⟨s,sa,sb⟩ := spare_peg hp a b
  have first := (small a s).above_fixed (k := k) (fun _ => a)
  have mid := under_parked (j := u) (large (removePeg s a sa.symm) (removePeg s b sb.symm)) s
  simp only [Function.comp_def,include_remove] at mid
  have last := (small s b).above_fixed (k := k) (fun _ => b)
  rw [uniform] at first last
  exact ((first.trans mid).trans last).weaken (by omega)

/-- Five-peg instance with the four-peg split-plan budget. -/
theorem split_transfer_five {u f : Nat} (k : Nat)
    (small : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f) (a b : Fin 5) :
    Reach (n := u+k) (fun _ => a) (fun _ => b) (2*f+frameFour k) :=
  split_transfer (by decide) small (frameFour_costs k).transfer a b

/-- Prepare any prescribed board starting with a full tower. -/
def CornerUpper (n p budget : Nat) :=
  ∀ (A : Fin p) (c : Board n p), Reach (fun _ => A) c budget

/-- Park the smaller tower on a peg absent from the larger target.
After preparing the larger ranks, unpack the smaller ones onto their
specified pegs, which may include the source and the parking peg. -/
theorem prepare_split {p j k F G L : Nat}
    (transfer : ∀ a b : Fin (p+1), Reach (n := j) (fun _ => a) (fun _ => b) F)
    (larger : CornerUpper k p G) (smaller : CornerUpper j (p+1) L)
    (free : ∀ (A : Fin (p+1)) (v : Board k (p+1)), ∃ R, A ≠ R ∧ ∀ i, v i ≠ R) :
    CornerUpper (j+k) (p+1) (F+G+L) := by
  intro A c
  obtain ⟨R,ar,off⟩ := free A (highPart (j := j) c)
  have first := (transfer A R).above_fixed (k := k) (fun _ => A)
  let middle : Board k p := fun i => removePeg R (highPart (j := j) c i) (off i)
  have prep := under_parked (j := j) (larger (removePeg R A ar) middle) R
  have last := (smaller R (lowPart (k := k) c)).above_fixed (highPart (j := j) c)
  have endBig : includePeg R ∘ middle = highPart (j := j) c := by
    funext i; simp [Function.comp_def,middle,include_remove]
  rw [endBig] at prep
  simp only [Function.comp_def,include_remove] at prep
  rw [uniform] at first
  rw [split_board] at last
  exact (first.trans prep).trans last

/-- A free-endpoint path can be started with any specified hole, and
each disk ends on a different peg from the one it started on. -/
def ChangingPath (n p f : Nat) := ∀ hole : Fin p, ∃ c d : Board n p,
  (∀ i, c i ≠ hole) ∧ (∀ i, c i ≠ d i) ∧ Reach c d f

private def swapPeg (s t x : Fin p) := if x=s then t else if x=t then s else x

private theorem swap_inj (s t a b : Fin p) (e : swapPeg s t a=swapPeg s t b) : a=b := by
  have twice (x : Fin p) : swapPeg s t (swapPeg s t x)=x := by
    by_cases eq : s=t
    · subst t; by_cases h : x=s <;> simp [swapPeg,h]
    · by_cases h : x=s <;> by_cases j : x=t <;> simp_all [swapPeg,Ne.symm eq]
  simpa only [twice] using congrArg (swapPeg s t) e

private theorem rename_reach {n p f : Nat} {c d : Board n p} (path : Reach c d f)
    (σ : Fin p → Fin p) (inj : ∀ a b, σ a=σ b → a=b) : Reach (σ ∘ c) (σ ∘ d) f := by
  obtain ⟨ms,legal,last,price⟩ := path
  obtain ⟨xs,hx,ex,len⟩ := rename_pegs σ inj c ms legal
  rw [last] at ex
  exact ⟨xs,hx,ex,len ▸ price⟩

/-- Reverse a preparation while interchanging the source with a second
peg empty at its end. This gathers the prepared disks on that peg. -/
theorem Reach.reflect_to {A V : Fin p} {c : Board n p} {f : Nat}
    (path : Reach (fun _ => A) c f) (off : ∀ i, c i ≠ A ∧ c i ≠ V) :
    Reach c (fun _ => V) f := by
  have back := rename_reach path.back (swapPeg A V) (swap_inj A V)
  have fixed : swapPeg A V ∘ c = c := by
    funext i; simp [Function.comp_apply,swapPeg,(off i).1,(off i).2]
  rw [fixed] at back
  simpa [Function.comp_def,swapPeg] using back

theorem transfer_on_any_pair {a b : Fin p} (ne : a ≠ b)
    (path : Reach (n := n) (fun _ => a) (fun _ => b) f) (s t : Fin p) :
    Reach (n := n) (fun _ => s) (fun _ => t) f := by
  by_cases st : s=t
  · subst t; exact (Reach.refl _).weaken (Nat.zero_le _)
  let v := swapPeg a s b
  have first : swapPeg a s a=s := by simp [swapPeg]
  have distinct : s ≠ v := fun e => ne (swap_inj a s _ _ (first.trans e))
  have twice := rename_reach (rename_reach path _ (swap_inj a s)) _ (swap_inj v t)
  change Reach (fun _ => swapPeg v t (swapPeg a s a)) (fun _ => swapPeg v t v) f at twice
  have fixed : swapPeg v t s=s := by simp [swapPeg,distinct,st]
  have target : swapPeg v t v=t := by simp [swapPeg]
  rwa [first,fixed,target] at twice

private theorem changing_of_one_hole {n p f : Nat} {c d : Board n p} {h : Fin p}
    (empty : ∀ i, c i ≠ h) (changed : ∀ i, c i ≠ d i) (path : Reach c d f) :
    ChangingPath n p f := by
  intro hole
  let σ := swapPeg h hole
  have maps : σ h=hole := by simp [σ,swapPeg]
  exact ⟨σ ∘ c,σ ∘ d,fun i e => empty i (swap_inj h hole _ _ (e.trans maps.symm)),
    fun i e => changed i (swap_inj h hole _ _ e),rename_reach path σ (swap_inj h hole)⟩

theorem changing_single : ChangingPath 1 2 1 := by
  let c : Board 1 2 := fun _ => 0
  let d : Board 1 2 := fun _ => 1
  apply changing_of_one_hole (c := c) (d := d) (h := 1)
    (fun _ => (by decide : (0 : Fin 2) ≠ 1)) (fun _ => (by decide : (0 : Fin 2) ≠ 1))
  refine ⟨[(0,1)],⟨⟨by decide,?_⟩,True.intro⟩,?_,by decide⟩
  · intro i hi; have := i.isLt; change i.val < 0 at hi; omega
  · funext i; have eq : i=0 := by omega
    simp [c,d,run,place,eq]

/-- Add a largest marker and a group of j smaller disks. Reversing a
true evacuation gathers this group on the new peg, leaving the old
path free to use all the other pegs. -/
theorem changing_extend {n p f j e : Nat} (old : ChangingPath n p f)
    {P Q : Fin (p+1)} (ne : P ≠ Q) (ev : EvacuationLength j P Q e) :
    ChangingPath (j+n+1) (p+1) (1+e+f) := by
  obtain ⟨a,b,hole,changed,middle⟩ := old (removePeg P Q ne.symm)
  obtain ⟨ms,legal,free,len⟩ := ev
  let small := run (fun _ => P) ms
  let c := joinRanks small (includePeg P ∘ a)
  let d := joinRanks (j := j) (fun _ => P) (includePeg P ∘ b)
  have cleared (i : Fin (j+n)) : c i ≠ P ∧ c i ≠ Q := by
    unfold c joinRanks
    split
    · exact free _
    · rename_i hi
      let t : Fin n := ⟨i.val-j,by omega⟩
      exact ⟨(include_other P _).symm,fun h => hole t
        (include_inj P _ _ (h.trans (include_remove P Q ne.symm).symm))⟩
  have moved (i : Fin (j+n)) : c i ≠ d i := by
    unfold c d joinRanks
    split
    · exact (free _).1
    · exact fun h => changed _ (include_inj P _ _ h)
  have gather : Reach small (fun _ => P) e :=
    (show Reach (fun _ => P) small e from ⟨ms,legal,rfl,Nat.le_of_eq len⟩).back
  have rest : Reach c d (e+f) :=
    (gather.above_fixed (includePeg P ∘ a)).trans (under_parked middle P)
  have pivot : Legal (withBase c Q) (Fin.last _,P) := by
    refine ⟨by simpa [withBase] using ne.symm,?_⟩
    intro i hi
    let t : Fin (j+n) := ⟨i.val,hi⟩
    have eq : i=t.castSucc := Fin.ext rfl
    simpa [eq,withBase] using And.intro (cleared t).2 (cleared t).1
  have switch : place (withBase c Q) (Fin.last _) P = withBase c P := by
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [withBase,place]
    · have other : t.castSucc ≠ Fin.last _ := by have := Fin.castSucc_lt_last t; omega
      simp [withBase,place,other]
  obtain ⟨xs,lx,ex,cost⟩ := rest
  obtain ⟨ys,ly,ey,cy⟩ := lift_over_base c P xs lx
  rw [ex] at ey
  apply changing_of_one_hole (c := withBase c Q) (d := withBase d P) (h := P)
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using (cleared t).1) i
  · intro i; exact Fin.lastCases (by simpa [withBase] using ne.symm)
      (fun t => by simpa [withBase] using moved t) i
  · exact ⟨(Fin.last _,P)::ys,⟨pivot,switch ▸ ly⟩,by simpa only [run,switch] using ey,
      by simp only [List.length_cons,cy]; omega⟩

theorem ChangingPath.lower_le {n p f G : Nat} (path : ChangingPath n p f) (hole : Fin p)
    (lower : EssentialLowerBound n p G) : G ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  apply Nat.le_trans (lower c ms legal ?_) cost
  intro i
  by_cases h : ∃ m ∈ ms, m.1=i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)

/-- Two distinct pegs carry no disks. -/
def TwoEmpty (c : Board n p) := ∃ Q R, Q ≠ R ∧ ∀ i, c i ≠ Q ∧ c i ≠ R

/-- Park the low ranks on one empty peg. The high ranks retain the other
empty peg on the reduced board. The split need not be an optimal FS split. -/
theorem split_gather_two_empty (u k B C f : Nat)
    (gather : ∀ c : Board u (p+1), TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (middle : ∀ c : Board k p, EmptyPeg c → ∀ t, Reach c (fun _ => t) C)
    (tower : ∀ a b : Fin (p+1), Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) (p+1)) (empty : TwoEmpty c) (target : Fin (p+1)) :
    Reach c (fun _ => target) (B+C+f) := by
  obtain ⟨Q,R,diff,qt,free⟩ : ∃ Q R, Q ≠ R ∧ target ≠ Q ∧ ∀ i, c i ≠ Q ∧ c i ≠ R := by
    obtain ⟨a,b,ab,h⟩ := empty
    by_cases same : target=a
    · exact ⟨b,a,ab.symm,same ▸ ab,fun i => (h i).symm⟩
    · exact ⟨a,b,ab,same,h⟩
  have small := (gather (lowPart c) ⟨Q,R,diff,fun _ => free _⟩ Q).above_fixed (highPart c)
  rw [split_board] at small
  let hi : Board k p := fun i => removePeg Q (highPart (j := u) c i) (free _).1
  have hole : EmptyPeg hi := by
    refine ⟨removePeg Q R diff.symm,fun i eq => ?_⟩
    have same := congrArg (includePeg Q) eq
    simp only [hi,highPart,include_remove] at same
    exact (free _).2 same
  have mid := under_parked (j := u) (middle hi hole (removePeg Q target qt)) Q
  simp only [hi,highPart,Function.comp_def,include_remove] at mid
  have last := (tower Q target).above_fixed (k := k) (fun _ => target)
  rw [uniform] at last
  exact (small.trans mid).trans last

theorem split_gather_five (u k B f : Nat)
    (gather : ∀ c : Board u 5, TwoEmpty c → ∀ t, Reach c (fun _ => t) B)
    (tower : ∀ a b : Fin 5, Reach (n := u) (fun _ => a) (fun _ => b) f)
    (c : Board (u+k) 5) (empty : TwoEmpty c) (target : Fin 5) :
    Reach c (fun _ => target) (B+3*frameFour k+f) :=
  split_gather_two_empty u k B _ f gather (frameFour_costs k).gather tower c empty target

/-- If only the first t ranks may be displaced, gather them while leaving
larger ranks on their target. At most one tower transfer and one single
move per displaced level are needed, even from an arbitrary board. -/
theorem gather_prefix_of_transfers (hp : 3 ≤ p+1) (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin (p+1), Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n (p+1)) (target : Fin (p+1)) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) := by
  induction n generalizing target with
  | zero =>
    have eq : c = fun _ => target := funext (fun i => Fin.elim0 i)
    rw [eq]; simpa using Reach.refl (n := 0) (fun _ => target)
  | succ n ih =>
    let old := highPart (j := n) (k := 1) c 0
    have base : highPart (j := n) (k := 1) c = fun _ => old := by
      funext i; have eq : i = 0 := by omega
      rw [eq]
    by_cases same : old = target
    · have r := (ih (lowPart (k := 1) c) target (fun i hi => fixed _ hi)).above_fixed (highPart (j := n) c)
      rw [split_board,base,same,uniform] at r
      exact r.weaken (Nat.mul_le_mul_right _ (by omega))
    · have lt : n < t := by
        apply Nat.lt_of_not_ge
        intro le
        exact same (fixed ⟨n+0,by omega⟩ (by simpa using le))
      obtain ⟨s,so,st⟩ := spare_peg hp old target
      have first := (ih (lowPart (k := 1) c) s (fun i hi => by have := i.isLt; omega)).above_fixed (highPart (j := n) c)
      rw [split_board,base] at first
      have last := (tower n lt s target).above_fixed (k := 1) (fun _ => target)
      rw [uniform] at last
      apply ((first.trans (move_base s old target so st same)).trans last).weaken
      rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),Nat.succ_mul]
      omega

theorem gather_five_prefix (t U : Nat)
    (tower : ∀ j, j < t → ∀ a b : Fin 5, Reach (n := j) (fun _ => a) (fun _ => b) U)
    (n : Nat) (c : Board n 5) (target : Fin 5) (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (min t n * (U+1)) :=
  gather_prefix_of_transfers (p := 4) (by decide) t U tower n c target fixed

private theorem shorter_plan {n f : Nat} (plan : FourSplitPlan n f) (positive : 0 < n) :
    ∃ l, FourSplitPlan (n-1) l ∧ l ≤ f := by
  cases plan with
  | empty => omega
  | @split u s v small =>
    cases v with
    | zero => exact ⟨s, by simpa using small, by omega⟩
    | succ v =>
      refine ⟨2*s+(2^(v+1)-1), ?_, ?_⟩
      · simpa [← Nat.add_assoc] using FourSplitPlan.split v small
      · rw [Nat.pow_succ 2 (v+1)]; omega

theorem frameFour_mono {i j : Nat} (h : i ≤ j) : frameFour i ≤ frameFour j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have plan := (frameFour_spec (i+(d+1))).1
    obtain ⟨l, sm, le⟩ := shorter_plan plan (by omega)
    have min := (frameFour_spec (i+d)).2 l (by simpa [← Nat.add_assoc] using sm)
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans min le)

def markCount (kind : MarkKind) (blocks : List (ParkingBlock n)) :=
  blocks.countP (fun b => decide (b.kind = kind))

theorem partition_marks (bs : List (ParkingBlock n)) :
    bs.length = markCount .ordinary bs + markCount .designated bs + markCount .auxiliary bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : b.kind <;> simp [markCount, List.countP_cons, h] at ih ⊢ <;> omega

theorem no_designated (bs : List (ParkingBlock n)) (none : ∀ b ∈ bs, b.kind ≠ .designated) :
    markCount .designated bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := none b List.mem_cons_self
    have t := ih (fun u hu => none u (by simp [hu]))
    simpa [markCount, List.countP_cons, h] using t

/-- Only the first block after the middle may start at the last designated
mark. There are at most two auxiliary endpoint pieces. Ordinary marks
strictly inside the middle only increase the available budget. -/
theorem exterior_mark_count (pre mid post : List (ParkingBlock n))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2) :
    pre.length + post.length + 7 ≤ markCount .ordinary (pre++mid++post) + 10 := by
  have front := no_designated pre beforeFirst
  have rear : markCount .designated post ≤ 1 := by
    cases post with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      have tail := no_designated bs afterLast
      simp only [markCount, List.countP_cons] at tail ⊢
      split <;> omega
  have a := partition_marks pre
  have b := partition_marks post
  simp only [markCount, List.countP_append] at *
  omega

/-- Equation (9) with the actual price of the j selected disks. -/
theorem marked_tracking_cost (P : Fin 5) (A X : Fin 4) (Y big : List (Fin n))
    (unique : Y.Nodup) (sorted : big.Pairwise (· < ·)) (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (J : Nat)
    (pre mid post : List (ParkingBlock n)) (c mark₀ mark₁ : Board n 5)
    (start : onFour P big c = fun _ => A)
    (first : mark₀ = run c (parkingMoves pre)) (last : mark₁ = run mark₀ (parkingMoves mid))
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ (parkingMoves mid))
    (off : Throughout (OffPeg P (Y++big)) mark₀ (parkingMoves mid))
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnFour P Y mark₀) (empty₁ : VacantOnFour P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour P big (run mark₁ (parkingMoves post))))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2) :
    let y := Y.length
    let j := min y J
    let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
    let M := movesOf Y (parkingMoves mid)
    y * evacuationDistance (j+big.length) A X ≤ y*(N+(markCount .ordinary (pre++mid++post)+10)*frameFour j)+j*M := by
  let y := Y.length
  let j := min y J
  obtain ⟨safe, sa, sx⟩ := spare_peg (by decide) A X
  have raw := tracking_inequality P A X safe sa sx Y big unique sorted cross j (frameFour j)
    (Nat.min_le_left ..) (frameFour_costs j) c pre post (parkingMoves mid) start mark₀ mark₁
    first last prefixValid middleLegal off suffixValid empty₀ empty₁ finish
  let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
  let M := movesOf Y (parkingMoves mid)
  let E := (pre.length+post.length+7)*frameFour j
  change y * evacuationDistance (j+big.length) A X ≤ y*(N+E)+j*M at raw
  exact Nat.le_trans raw (Nat.add_le_add_right (Nat.mul_le_mul_left y (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (exterior_mark_count pre mid post beforeFirst afterLast ends)) N)) _)

/-- Equation (9) with the common mark budget (5). -/
theorem marked_tracking_bound (P : Fin 5) (A X : Fin 4) (Y big : List (Fin n))
    (unique : Y.Nodup) (sorted : big.Pairwise (· < ·)) (cross : ∀ d ∈ Y, ∀ e ∈ big, d < e)
    (J a den : Nat)
    (pre mid post : List (ParkingBlock n)) (c mark₀ mark₁ : Board n 5)
    (start : onFour P big c = fun _ => A)
    (first : mark₀ = run c (parkingMoves pre)) (last : mark₁ = run mark₀ (parkingMoves mid))
    (prefixValid : LegalParking P big c pre) (middleLegal : LegalPath mark₀ (parkingMoves mid))
    (off : Throughout (OffPeg P (Y++big)) mark₀ (parkingMoves mid))
    (suffixValid : LegalParking P big mark₁ post)
    (empty₀ : VacantOnFour P Y mark₀) (empty₁ : VacantOnFour P Y mark₁)
    (finish : Evacuated (fun q => q ≠ A ∧ q ≠ X) (onFour P big (run mark₁ (parkingMoves post))))
    (beforeFirst : ∀ b ∈ pre, b.kind ≠ .designated)
    (afterLast : ∀ b ∈ post.drop 1, b.kind ≠ .designated)
    (ends : markCount .auxiliary (pre++post) ≤ 2)
    (budget : den * ((markCount .ordinary (pre++mid++post)+10) * frameFour J) ≤ a) :
    let y := Y.length
    let j := min y J
    let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
    let M := movesOf Y (parkingMoves mid)
    den * (y * evacuationDistance (j+big.length) A X) ≤ den * (y*N + j*M) + y*a := by
  let y := Y.length
  let j := min y J
  let N := movesOf big (parkingMoves pre ++ parkingMoves mid ++ parkingMoves post)
  let M := movesOf Y (parkingMoves mid)
  let E := (markCount .ordinary (pre++mid++post)+10)*frameFour j
  have raw := marked_tracking_cost P A X Y big unique sorted cross J pre mid post c mark₀ mark₁
    start first last prefixValid middleLegal off suffixValid empty₀ empty₁ finish beforeFirst afterLast ends
  change y * evacuationDistance (j+big.length) A X ≤ y*(N+E)+j*M at raw
  have he : den * E ≤ a := Nat.le_trans (Nat.mul_le_mul_left den (Nat.mul_le_mul_left _
    (frameFour_mono (Nat.min_le_right y J)))) budget
  change den * (y * evacuationDistance (j+big.length) A X) ≤ den * (y*N+j*M) + y*a
  calc
    _ ≤ den * (y*(N+E) + j*M) := Nat.mul_le_mul_left den raw
    _ = den * (y*N+j*M) + y*(den*E) := by simp only [Nat.mul_add]; rw [Nat.mul_left_comm den y E]; omega
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left y he) _

end Hanoi
