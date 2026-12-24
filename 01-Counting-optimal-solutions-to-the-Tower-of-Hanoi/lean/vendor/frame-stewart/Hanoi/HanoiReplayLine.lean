module

public import HanoiReplayMixed

@[expose] public section

/-! Combining a four-peg clearing with the price of an upper three-peg
replay. A first upper letter can be unavailable for reinsertion. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n p t k s b a : Nat} {P Q I : Fin 5} {W V : Word 5}

theorem threeOnFive (t : Nat) (play : Plays k V) (qi : Q ≠ I)
    (offQ : Avoids Q V) (offI : Avoids I V) :
    Score (2^(t+1)) V (2*2^(t+1)*k) (2^(t+1)*(t+4)) := by
  have h := freeThreeOff t (play.omit offQ) (offQ.mapOmit offI qi)
  have lift := h.map (liftPeg Q) (fun _ _ => lift_inj _)
  obtain ⟨c,xs,lx,all,rfl⟩ := play
  rw [offQ.restore] at lift
  exact lift

theorem firstOnFive (t : Nat) {e : Edge 5} (play : Plays k (e::V)) (qi : Q ≠ I)
    (offQ : Avoids Q (e::V)) (offI : Avoids I (e::V)) :
    Score (2^(t+1)) V (2*2^(t+1)*k) (2^(t+1)*(t+4)+1) := by
  have h := firstThreeOff t (a := renameEdge (omitPeg Q) e) (W := V.map (renameEdge (omitPeg Q)))
    (play.omit offQ) (offQ.mapOmit offI qi)
  have lift := h.map (liftPeg Q) (fun _ _ => lift_inj _)
  have fix : ((e::V).map (renameEdge (omitPeg Q))).map (renameEdge (liftPeg Q)) = e::V := by
    obtain ⟨c,xs,lx,all,eq⟩ := play
    rw [← eq] at offQ ⊢
    exact offQ.restore
  rw [(List.cons.inj fix).2] at lift
  exact lift

/-- If a low group of size s has at least a ordinary disks, an upper
group of size k can omit d additional disks when another d additional
disks remain in that upper group. -/
theorem line_price {d L : Nat} (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ L + 2^(t+1)*(tri (t+1)+1)) :
    2*2^(t+1)*(n-b) + credit t b + 1 + (2^(t+1)*(t+4)+d) ≤
      L + 2^(t+1)*s + 2*2^(t+1)*k + (towerCharge t + 2*2^(t+1)) := by
  have hi := Nat.mul_le_mul_left (2^(t+1)) enough
  have e := congrArg (fun x => 2^(t+1)*x) (Nat.sub_add_cancel hb)
  have cap : credit t b ≤ 2^(t+1)*b := Nat.min_le_left _ _
  rw [towerCharge,tri_succ (t+1)]
  have prod (x : Nat) : 2^(t+1)*(2*x) = 2*(2^(t+1)*x) := by ac_rfl
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one,prod] at e hi cleared ⊢
  omega

theorem reinsertScore {L D : Nat} (hs : s ≤ n) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (all : Covers s xs)
    (score : Score (2^(t+1)) (high s c xs) L D) :
    Score (2^(t+1)) (word c xs) (L+2^(t+1)*s) D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hs
  subst n
  obtain ⟨j,U,play,sub,pay⟩ := score
  obtain ⟨V,hv,inc,len⟩ := reinsert s _ _ leg all sub play
  exact ⟨_,V,hv,inc,by rw [length_word,Nat.mul_add]; omega⟩

theorem mixed_line {d : Nat} (c : Board n 5) (xs ys : List (Move n 5))
    (leg : LegalPath c (xs++ys)) (hs : s ≤ n) (all : Covers s ys)
    (hb : b ≤ n) (enough : 2*n ≤ a+s+2*k+b)
    (cleared : 2^(t+1)*a+d ≤ xs.length + 2^(t+1)*(tri (t+1)+1))
    (upper : Score (2^(t+1)) (high s (run c xs) ys) (2*2^(t+1)*k) (2^(t+1)*(t+4)+d)) :
    Repay t (n-b) (credit t b) (word c (xs++ys)) := by
  have add := reinsertScore hs _ _ ((legalPath_append ..).mp leg).2 all upper
  rw [word_append]
  apply Score.sub add (List.sublist_append_right ..)
  simp only [List.length_append,length_word]
  have pay := line_price hb enough cleared
  omega

theorem count_lt (hs : s ≤ n) : count (fun i : Fin n => i.val < s) = s := by
  induction s with
  | zero =>
    exact (count_congr (B := fun _ => False) (fun _ => by simp)).trans (count_none n)
  | succ s ih =>
    let j : Fin n := ⟨s,hs⟩
    rw [← count_remove (i := j) (A := fun i => i.val < s+1) (by simp [j])]
    have eq : count (fun i : Fin n => i.val < s+1 ∧ i ≠ j) =
        count (fun i : Fin n => i.val < s) :=
      count_congr (fun i => by simp [Fin.ext_iff,j]; omega)
    rw [eq,ih (by omega)]

theorem count_le (B : Fin n → Prop) : count B ≤ n := by
  have := count_compl B; omega

theorem count_single {A : Fin n → Prop} {i : Fin n} (hi : A i) (only : ∀ j, A j → j = i) :
    count A = 1 := by
  rw [← count_one i]
  exact count_congr (fun j => ⟨only j,fun e => e.symm ▸ hi⟩)

theorem count_zero {A : Fin n → Prop} (none : ∀ i, ¬ A i) : count A = 0 :=
  (count_congr (B := fun _ => False) (fun i => by simp [none i])).trans (count_none _)

theorem count_union_disjoint {A B C : Fin n → Prop} (eq : ∀ i, A i ↔ B i ∨ C i)
    (apart : ∀ i, B i → C i → False) : count A = count B + count C :=
  (count_congr eq).trans (count_add apart)

theorem count_at_least_two {A : Fin n → Prop} {i j : Fin n} (ai : A i) (aj : A j)
    (ne : i ≠ j) : 2 ≤ count A := by
  have pos : 0 < count (fun d => A d ∧ d ≠ j) :=
    List.length_pos_of_mem (mem_ranks.mpr ⟨ai,ne⟩)
  have := count_remove aj
  omega

theorem count_exhausted {A : Fin n → Prop} {i j : Fin n} (hi : A i) (hj : A j)
    (ne : i ≠ j) (small : count A ≤ 2) (d) (hd : A d) : d = i ∨ d = j := by
  by_cases eq : d = j
  · exact .inr eq
  left
  apply Classical.byContradiction
  intro bad
  have two := count_at_least_two (A := fun k => A k ∧ k ≠ j) ⟨hd,eq⟩ ⟨hi,ne⟩ bad
  have := count_remove hj
  omega

def Ordinary (B : Fin n → Prop) (s : Nat) (i : Fin n) := i.val < s ∧ ¬B i

def Retain (B C : Fin n → Prop) (s : Nat) (i : Fin n) := s ≤ i.val ∧ (¬B i ∨ C i)

/-- Dropping an unqualified disk above the low group is affordable
because a larger qualified additional disk is also above that group. -/
theorem retain_size {B C : Fin n → Prop} (hs : s ≤ n)
    (small : count B ≤ 2)
    (good : ∀ i, B i → C i ∨ ∃ j, B j ∧ i < j ∧ C j) :
    2*n ≤ count (Ordinary B s) + s + 2*count (Retain B C s) + count B := by
  let E := fun i : Fin n => i.val < s ∧ B i
  let T := fun i : Fin n => s ≤ i.val ∧ B i
  let D := fun i : Fin n => s ≤ i.val ∧ B i ∧ ¬C i
  have sum := count_union_disjoint (A := B) (B := E) (C := T)
    (fun i => by unfold E T; by_cases b : B i <;> simp [b] <;> omega)
    (fun i l h => Nat.not_lt_of_ge h.1 l.1)
  have lo := count_union_disjoint (A := fun i : Fin n => i.val < s) (B := Ordinary B s) (C := E)
    (fun i => by unfold Ordinary E; by_cases b : B i <;> simp [b])
    (fun _ l h => l.2 h.2)
  have hi := count_union_disjoint (A := fun i : Fin n => ¬ i.val < s) (B := Retain B C s) (C := D)
    (fun i => by unfold Retain D; by_cases b : B i <;> by_cases c : C i <;> simp [b,c])
    (fun _ l h => l.2.elim (fun ne => ne h.2.1) (fun e => h.2.2 e))
  have total := count_compl (fun i : Fin n => i.val < s)
  have size := count_lt hs
  suffices extra : 2*count D ≤ count T by omega
  by_cases ex : ∃ i, D i
  · obtain ⟨i,ge,bi,bad⟩ := ex
    obtain ⟨j,bj,lt,cj⟩ := (good i bi).resolve_left bad
    have top : T j := ⟨by omega,bj⟩
    have two := count_at_least_two (A := T) ⟨ge,bi⟩ top (by omega)
    have single := count_single (A := D) (i := i) ⟨ge,bi,bad⟩ (by
      intro d hd
      exact (count_exhausted bi bj (by omega) small d hd.2.1).resolve_right
        (fun eq => hd.2.2 (eq.symm ▸ cj)))
    omega
  · rw [count_zero (A := D) (fun i v => ex ⟨i,v⟩)]; omega

open FrameLevels

theorem work_le {A : Fin n → Prop} (xs : List (Move n p)) : work A xs ≤ xs.length :=
  List.countP_le_length

theorem work_gap {A : Fin n → Prop} {xs : List (Move n p)} {i : Fin n}
    (seen : Visits xs i) (no : ¬A i) : work A xs + 1 ≤ xs.length := by
  obtain ⟨m,hm,eq⟩ := seen
  obtain ⟨ls,rs,rfl⟩ := List.append_of_mem hm
  rw [work_append,List.length_append,List.length_cons]
  have u := work_le (A := A) ls
  have v := work_le (A := A) rs
  have skip : work A (m::rs) = work A rs := by simp [work,List.countP_cons,eq,no]
  omega

theorem off_after {c : Board n 5} {xs : List (Move n 5)} (off : Avoids Q (word c xs))
    (i : Fin n) (ne : c i ≠ Q) : run c xs i ≠ Q :=
  fun eq => off.stays ne ⟨_,[],by simp,eq⟩

/-- Charge a four-peg clearing only to the ordinary disks in the
selected group. -/
theorem clearPrice (t : Nat) {c : Board n 5} {xs : List (Move n 5)}
    (leg : LegalPath c xs) (off : Avoids Q (word c xs)) (A : Fin n → Prop)
    (pq : P ≠ Q) {D : Fin 5} (dq : D ≠ Q) (pd : P ≠ D)
    (init : ∀ i, A i → c i = P) (endAt : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ D) :
    2^(t+1)*(count A+1) ≤ work A xs + 2^(t+1)*(tri (t+1)+1) := by
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  obtain ⟨ys,h⟩ := focusRanks A leg
  have initY i : c (f i) = P := init _ (mem i)
  obtain ⟨zs,lz,last,letters,_⟩ := shrink _ _ h.legal (off.sub h.letters)
    (fun i => by change c (f i) ≠ Q; rwa [initY])
  have len := congrArg List.length letters
  rw [List.length_map,length_word,length_word,h.len] at len
  rw [h.last] at last
  have start : omitPeg Q ∘ c ∘ f = fun _ => omitPeg Q P := by
    funext i; simp [initY]
  change LegalPath (omitPeg Q ∘ c ∘ f) zs at lz
  change run (omitPeg Q ∘ c ∘ f) zs = omitPeg Q ∘ run c xs ∘ f at last
  rw [start] at lz last
  have path : EvacuationLength (count A) (omitPeg Q P) (omitPeg Q D) (work A xs) := by
    refine ⟨zs,lz,?_,len⟩
    unfold count
    rw [last]
    intro i
    have e := endAt _ (mem i)
    have safe := off_after off (f i) (by rwa [initY])
    exact ⟨fun h => e.1 (omit_inj safe pq h),fun h => e.2 (omit_inj safe dq h)⟩
  have paid := tower_bound_at_evacuation (fun e => pd (omit_inj pq dq e)) path (four_tower _)
  have line := four_support (t+2) (count A+1)
  rw [costFour_succ,tri_succ (t+1),Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,
    Nat.mul_comm (t+1) (2*2^(t+1))] at line
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at line ⊢
  omega

theorem ordinary_step (B : Fin n → Prop) (d : Fin n) :
    count (Ordinary B (d.val+1)) ≤ count (Ordinary B d.val) + 1 := by
  by_cases b : B d
  · have eq : count (Ordinary B (d.val+1)) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e,b]
      · have same : i.val < d.val+1 ↔ i.val < d.val := by omega
        rw [same]
    omega
  · have eq := count_remove (A := Ordinary B (d.val+1)) (i := d) ⟨by omega,b⟩
    have same : count (fun i => Ordinary B (d.val+1) i ∧ i ≠ d) = count (Ordinary B d.val) := by
      apply count_congr
      intro i
      unfold Ordinary
      by_cases e : i = d
      · simp [e]
      · rw [show i.val < d.val+1 ↔ i.val < d.val by omega]; simp [e]
    omega

end Hanoi.Replay
