module

public import HanoiGrosu

@[expose] public section

/-! The integer level weights in Bousch's four-peg distance theorem
(Grosu, Theorem 7). Ranks start at zero. -/
namespace Hanoi.Grosu
open FrameLevels IntervalBound Essential

/-- Cumulative weight of a consecutive prefix of ranks. -/
def rankSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rankSum f n + f n

/-- Rank i in level v has untruncated weight 2^v, the increase from
i to i+1 disks in the four-peg split recurrence. -/
noncomputable def weight (L i : Nat) := min (2^L) (frameFour (i+1)-frameFour i)

theorem weight_at (L v e : Nat) (slot : e ≤ v) : weight L (tri v+e)=min (2^L) (2^v) := by
  have next := four_level v (e+1) (by omega)
  rw [←Nat.add_assoc,Nat.mul_succ] at next
  simp only [weight,next,four_level v e (by omega : e ≤ v+1)]
  congr 1; rw [←Nat.add_assoc,Nat.add_sub_cancel_left]

private theorem level_order {v e w k : Nat} (le : tri v+e ≤ tri w+k) (fit : k ≤ w) : v ≤ w := by
  apply Nat.le_of_not_gt
  intro h
  have bound := tri_mono (show w+1 ≤ v by omega)
  rw [tri_succ] at bound; omega

theorem weight_mono (L : Nat) {i j : Nat} (le : i ≤ j) : weight L i ≤ weight L j := by
  obtain ⟨v,e,rfl,slot,_⟩ := coordinates i
  obtain ⟨w,k,rfl,fit,_⟩ := coordinates j
  rw [weight_at _ _ _ slot,weight_at _ _ _ fit]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (level_order le fit)
  omega

/-- Bousch's level penalty written without signed subtraction:
penalty L + 2^L = L * 2^L + 1. -/
def penalty (L : Nat) := L*2^L+1-2^L

theorem penalty_eq_cost (L : Nat) : penalty L=costFour L := by
  cases L with
  | zero => rfl
  | succ v => rw [costFour_succ]; simp [penalty,Nat.succ_mul]; omega

theorem mass_tail (L e : Nat) : rankSum (weight L) (tri L+e)=penalty L+e*2^L := by
  have initial (n : Nat) (hn : n ≤ tri L) : rankSum (weight L) n=frameFour n := by
    induction n with
    | zero => exact (four_level 0 0 (by decide)).symm
    | succ n ih =>
      obtain ⟨v,k,coord,slot,_⟩ := coordinates n
      have vl : v ≤ L := level_order (by omega : tri v+k ≤ tri L+0) (Nat.zero_le _)
      have pow := Nat.pow_le_pow_right (by decide : 0 < 2) vl
      have base := four_level v k (by omega)
      have next := four_level v (k+1) (by omega)
      rw [←Nat.add_assoc,Nat.mul_succ,coord] at next
      rw [coord] at base
      rw [rankSum,ih (by omega),←coord,weight_at _ _ _ slot,Nat.min_eq_right pow,coord,next,base]
      omega
  induction e with
  | zero => simpa [penalty_eq_cost] using (initial (tri L) (Nat.le_refl _)).trans
              (show frameFour (tri L)=costFour L by simpa using four_level L 0 (Nat.zero_le _))
  | succ e ih =>
    obtain ⟨v,k,coord,slot,_⟩ := coordinates (tri L+e)
    have lv := level_order (by omega : tri L+0 ≤ tri v+k) slot
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) lv
    change rankSum (weight L) (tri L+e) + weight L (tri L+e)=_
    rw [ih,←coord,weight_at _ _ _ slot,Nat.min_eq_left pow,Nat.succ_mul]; omega

/-- One level suffices for the two-set inequality (Grosu, Lemma 10).
The first n ranks minimize the total weight among n distinct ranks. -/
theorem partition_level (n : Nat) : ∃ L, frameFour (n+3) + 8*penalty L ≤ 4*rankSum (weight L) n + 5 := by
  obtain ⟨v,k,eq,slot,_⟩ := coordinates (n+2)
  by_cases low : v < 2
  · have bound := tri_mono (show v+1 ≤ 2 by omega)
    rw [tri_succ] at bound; change _ ≤ 3 at bound
    have h : n=0 := by omega
    subst n; exact ⟨0,by have := four_level 2 0 (by decide); change frameFour 3=5 at this; simp [this,penalty,rankSum]⟩
  obtain ⟨L,rfl⟩ : ∃ L, v=L+2 := ⟨v-2,by omega⟩
  refine ⟨L,?_⟩
  have index := eq
  rw [tri_succ (L+1),tri_succ L] at index
  let e := n-tri L
  have coord : tri L+e=n := by dsimp [e]; omega
  have value := four_level (L+2) (k+1) (by omega)
  rw [←Nat.add_assoc,eq,costFour_succ] at value
  change frameFour (n+3)=(L+1)*2^(L+2)+1+2^(L+2)*(k+1) at value
  have penaltyId : penalty L+2^L=L*2^L+1 := by
    cases L with
    | zero => rfl
    | succ l => simp [penalty,Nat.succ_mul]; omega
  have exactSize : e=L+L+k+1 := by dsimp [e]; omega
  rw [value,←coord,mass_tail,exactSize]
  rw [Nat.pow_add]; simp only [Nat.reducePow,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  rw [←Nat.mul_assoc L, Nat.mul_right_comm (2^L) 4 k, Nat.mul_comm (2^L) k]
  omega


variable {n p : Nat}

theorem sum_congr {f g : Nat → Nat} (n : Nat) (same : ∀ i, i<n → f i=g i) :
    rankSum f n=rankSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rankSum,rankSum,ih (fun i hi => same i (by omega)),same n (by omega)]

theorem sum_coverage {w f g : Nat → Nat} (n : Nat) (covered : ∀ i, i<n → w i ≤ f i+g i) :
    rankSum w n ≤ rankSum f n+rankSum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (fun i hi => covered i (by omega))
    have := covered n (by omega)
    simp only [rankSum]; omega

def Supported (c : Board n 4) (P Q : Fin 4) := ∀ i, c i=P ∨ c i=Q

noncomputable def pegTerm (L : Nat) (c : Board n 4) (P : Fin 4) (i : Nat) :=
  if h : i<n then if c ⟨i,h⟩=P then weight L i else 0 else 0

noncomputable def pile (L : Nat) (c : Board n 4) (P : Fin 4) (k : Nat) :=
  rankSum (pegTerm L c P) k

theorem pile_restrict (L : Nat) (c : Board n 4) (P : Fin 4) (b : Fin n) :
    pile L (belowBoard b c) P b.val=pile L c P b.val := by
  apply sum_congr; intro i hi; have hn : i<n := by omega
  simp [pegTerm,hi,hn,belowBoard,belowIndex]
  rfl

theorem pile_eq_of_agree (L k : Nat) {c d : Board n 4} (h : k ≤ n) (P : Fin 4)
    (same : ∀ i : Fin n, i.val<k → c i=d i) : pile L c P k=pile L d P k := by
  apply sum_congr; intro i hi; have hn : i<n := by omega
  simp [pegTerm,hn,same ⟨i,hn⟩ hi]

/-- Concrete level form of Bousch's Theorem 2.9 (Grosu, Theorem 7).
At the end of the path the queried peg and a second peg are empty. -/
def BouschDistance : Prop := ∀ (n L : Nat) (c : Board n 4) (ms : List (Move n 4)) (P Q : Fin 4),
  LegalPath c ms → P ≠ Q → (∀ i, run c ms i ≠ P ∧ run c ms i ≠ Q) →
  pile L c P n ≤ ms.length+penalty L

theorem metric_reach (metric : BouschDistance) (L : Nat) {c d : Board n 4} {l : Nat}
    (path : Reach c d l) (P Q : Fin 4) (diff : P ≠ Q) (clear : ∀ i, d i ≠ P ∧ d i ≠ Q) :
    pile L c P n ≤ l+penalty L := by
  obtain ⟨ms,legal,endpoint,len⟩ := path
  have h := metric n L c ms P Q legal diff (endpoint ▸ clear)
  omega

theorem below_path (b : Fin n) (c : Board n 4) (ms : List (Move n 4)) (legal : LegalPath c ms) :
    Reach (belowBoard b c) (belowBoard b (run c ms)) ms.length := by
  have h := project_below b c ms legal
  exact ⟨belowMoves b ms,h.1,h.2,belowMoves_length_le ..⟩

theorem charge_departure (metric : BouschDistance) (L : Nat) (b : Fin n) (c : Board n 4)
    (ms : List (Move n 4)) (legal : LegalPath c ms) (hit : Visits ms b) :
    pile L c (c b) b.val + 1 ≤ ms.length+penalty L := by
  obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move b ms hit
  obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  have same := run_stationary c b xs idle
  have move := hr.1
  have clear (i : Fin b.val) := move.2 (belowIndex b i) (show belowIndex b i < b from i.isLt)
  have cost := metric_reach metric L (below_path b c xs hl) (c b) dst (same ▸ move.1) (fun i =>
    ⟨(same ▸ (clear i).1),(clear i).2⟩)
  rw [pile_restrict] at cost
  simp only [List.length_append,List.length_cons]; omega

theorem complementary (P Q : Fin 4) (ne : P ≠ Q) :
    ∃ A B, A ≠ B ∧ A ≠ P ∧ A ≠ Q ∧ B ≠ P ∧ B ≠ Q ∧
      ∀ i : Fin 4, i ≠ P → i ≠ Q → i=A ∨ i=B := by
  let good (P Q A B : Fin 4) := A ≠ B ∧ A ≠ P ∧ A ≠ Q ∧ B ≠ P ∧ B ≠ Q ∧
      ∀ i : Fin 4, i ≠ P → i ≠ Q → i=A ∨ i=B
  have find : ∀ P Q : Fin 4, P ≠ Q → (List.finRange 4).any (fun A =>
      (List.finRange 4).any (fun B => decide (good P Q A B))) = true := by decide
  obtain ⟨A,_,h⟩ := List.any_eq_true.mp (find P Q ne)
  obtain ⟨B,_,h⟩ := List.any_eq_true.mp h
  exact ⟨A,B,of_decide_eq_true h⟩

theorem cover_piles (L : Nat) (c : Board n 4) {P Q : Fin 4} (split : Supported c P Q) :
    rankSum (weight L) n ≤ pile L c P n + pile L c Q n := by
  apply sum_coverage; intro i hi
  rcases split ⟨i,hi⟩ with h | h <;> simp [pegTerm,hi,h]

private theorem first_crossing (b : Fin n) (c : Board n 4) (ms : List (Move n 4)) (S : Fin 4 → Prop)
    (start : S (c b)) (finish : ¬S (run c ms b)) :
    ∃ xs dst ys, ms=xs++(b,dst)::ys ∧ S (run c xs b) ∧ ¬S dst := by
  classical
  induction ms generalizing c with
  | nil => exact False.elim (finish start)
  | cons m ms ih =>
    by_cases h : S (place c m.1 m.2 b)
    · obtain ⟨xs,dst,ys,eq,hs,hd⟩ := ih _ h finish
      exact ⟨m::xs,dst,ys,by simp [eq],hs,hd⟩
    · have eq : m.1=b := by
        apply Classical.byContradiction; intro ne; simp [place,Ne.symm ne,start] at h
      obtain ⟨_,dst⟩ := m
      subst b
      exact ⟨[],dst,ms,rfl,start,by simpa [place] using h⟩

/-- Grosu's Lemma 12, lower-bound direction. At the largest disk's first
crossing from one pair to the other, the two surviving piles can be
charged to disjoint intervals, once backwards and once forwards. -/
theorem disjoint_supports (metric : BouschDistance) (c : Board (n+1) 4) (ms : List (Move (n+1) 4))
    (legal : LegalPath c ms) (A B : Fin 4) (ab : A ≠ B) (initial : Supported c A B)
    (endOff : ∀ i, run c ms i ≠ A ∧ run c ms i ≠ B) : frameFour (n+3) ≤ 4*ms.length+1 := by
  let S (q : Fin 4) := decide (q=A ∨ q=B)
  have start (i) : S (c i)=true := decide_eq_true (initial i)
  have finish (i) : S (run c ms i)=false := by simp [S,(endOff i).1,(endOff i).2]
  let b := Fin.last n
  obtain ⟨xs,dst,ys,rfl,hsrc,hdst⟩ := first_crossing b c ms (fun q => S q=true)
    (start b) (by change ¬S (run c ms b)=true; simp [finish])
  obtain ⟨hx,hy⟩ := (legalPath_append ..).mp legal
  let cut := run c xs
  let small := belowBoard b cut
  have move := hy.1
  obtain ⟨P,Q,pq,ps,pd,qs,qd,cover⟩ := complementary (cut b) dst move.1
  have support : Supported small P Q := fun i => cover _ (move.2 _ i.isLt).1 (move.2 _ i.isLt).2
  obtain ⟨L,threshold⟩ := partition_level n
  have left := (below_path b c xs hx).back
  have right := below_path b _ ys hy.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst] at right
  have back (p : Fin 4) (hp : S p=false) (ne : p ≠ dst) : pile L small p n ≤ xs.length+penalty L := by
    apply metric_reach metric L left p dst ne
    intro i; have s := start (belowIndex b i)
    exact ⟨fun e => by rw [←e] at hp; simp [belowBoard,s] at hp,
      fun e => hdst (e ▸ s)⟩
  have fwd (p : Fin 4) (hp : S p=true) (ne : p ≠ cut b) : pile L small p n ≤ ys.length+penalty L := by
    apply metric_reach metric L right p (cut b) ne
    intro i
    have h := finish (belowIndex b i)
    rw [run_append] at h
    change S (run (place cut b dst) ys (belowIndex b i))=false at h
    exact ⟨fun e => by have eq : S p=false := e ▸ h; simp [eq] at hp,
      fun e => by have hh : S (cut b)=false := e ▸ h; change S (cut b)=true at hsrc; simp [hh] at hsrc⟩
  have coverCost := cover_piles L small support
  change rankSum (weight L) n ≤ pile L small P n + pile L small Q n at coverCost
  simp only [List.length_append,List.length_cons]
  have twoColor : ∀ a b x y z : Fin 4, a ≠ b → x ≠ y → x ≠ z → y ≠ z →
      ¬((x=a ∨ x=b) ↔ (y=a ∨ y=b)) ∨ ¬((x=a ∨ x=b) ↔ (z=a ∨ z=b)) := by decide
  by_cases sp : S P=true <;> by_cases sq : S Q=true
  · have no := twoColor A B P Q (cut b) ab pq ps qs
    simp only [S,decide_eq_true_eq] at sp sq hsrc
    change cut b=A ∨ cut b=B at hsrc
    simp [sp,sq,hsrc] at no
  · have h := fwd P sp ps; have h' := back Q (by simpa using sq) qd; omega
  · have h := back P (by simpa using sp) pd; have h' := fwd Q sq qs; omega
  · have no := twoColor A B P Q dst ab pq pd qd
    simp only [S,decide_eq_true_eq] at sp sq hdst
    simp [sp,sq,hdst] at no


private theorem disk_price (L n : Nat) : 4*weight L n ≤ frameFour (n+2)+3 := by
  obtain ⟨v,k,coord,slot,_⟩ := coordinates n
  rw [←coord,weight_at _ _ _ slot]
  by_cases zero : v=0
  · subst v; have : k=0 := by omega
    subst k
    have val := four_level 1 1 (by decide); change frameFour 2=3 at val
    change 4*min _ 1 ≤ frameFour 2+3; omega
  obtain ⟨u,rfl⟩ : ∃ u, v=u+1 := ⟨v-1,by omega⟩
  have value := four_level (u+1) 2 (by omega)
  rw [costFour_succ] at value
  have lower := frameFour_mono (show tri (u+1)+2 ≤ tri (u+1)+k+2 by omega)
  rw [value] at lower
  have h : 4*2^(u+1) ≤ u*2^(u+1)+2^(u+1)*2+4 := by
    cases u with
    | zero => decide
    | succ u => cases u with
      | zero => decide
      | succ v =>
        have scale (k t : Nat) (lo : 2 ≤ k) : 4*t ≤ k*t+t*2+4 := by
          have := Nat.mul_le_mul_right t lo; omega
        exact scale _ _ (by omega)
  have cap := Nat.min_le_right (2^L) (2^(u+1))
  omega

/-- There are at least two empty pegs. -/
def TwoFree (c : Board n 4) := ∃ A B : Fin 4, A ≠ B ∧ ∀ i, c i ≠ A ∧ c i ≠ B

theorem free_restrict {c : Board n 4} (free : TwoFree c) (b : Fin n) : TwoFree (belowBoard b c) := by
  obtain ⟨A,B,ne,h⟩ := free
  exact ⟨A,B,ne,fun i => h (belowIndex b i)⟩

theorem charge_empty (metric : BouschDistance) (L : Nat) {c d : Board n 4} {l : Nat}
    (path : Reach c d l) (free : TwoFree d) (P : Fin 4) (empty : ∀ i, d i ≠ P) :
    pile L c P n ≤ l+penalty L := by
  obtain ⟨A,B,ne,off⟩ := free
  by_cases e : P=A
  · exact metric_reach metric L path P B (e ▸ ne) (fun i => ⟨empty i,(off i).2⟩)
  · exact metric_reach metric L path P A e (fun i => ⟨empty i,(off i).1⟩)

theorem support_of_occupied {c : Board n 4} {P Q : Fin 4} (free : TwoFree c)
    (diff : P ≠ Q) (i j : Fin n) (ip : c i=P) (jq : c j=Q) : Supported c P Q := by
  obtain ⟨A,B,ne,off⟩ := free
  have p := off i; have q := off j; rw [ip] at p; rw [jq] at q
  have four : ∀ a b p q x : Fin 4, a ≠ b → p ≠ q → p ≠ a → p ≠ b → q ≠ a → q ≠ b →
      x ≠ a → x ≠ b → x=p ∨ x=q := by decide
  exact fun d => four A B P Q _ ne diff p.1 p.2 q.1 q.2 (off d).1 (off d).2

theorem base_view (c : Board (n+1) p) :
    withBase (belowBoard (Fin.last n) c) (c (Fin.last n))=c := by
  funext i; exact Fin.lastCases (by simp [withBase]) (fun j => by simp [withBase,belowBoard,belowIndex]; rfl) i

/-- Keep the largest disk on its first destination and interchange the
two pegs for all later moves of smaller disks. They occupy neither peg
at this cut, so the two paths meet on exactly the same board. -/
private theorem reflected_suffix (c : Board (n+1) 4) (P dst : Fin 4) (src : c (Fin.last n)=P) (move : Legal c (Fin.last n,dst))
    (ys : List (Move (n+1) 4)) (legal : LegalPath (place c (Fin.last n) dst) ys)
    (free : TwoFree (run (place c (Fin.last n) dst) ys))
    (dstEmpty : ∀ i, run (place c (Fin.last n) dst) ys i ≠ dst)
    (occupied : ∃ i, run (place c (Fin.last n) dst) ys i=P) :
    ∃ target, Reach (place c (Fin.last n) dst) target ys.length ∧ TwoFree target ∧ ∀ i, target i ≠ P := by
  let b := Fin.last n
  let v := place c b dst
  let swap := fun x : Fin 4 => if x=P then dst else if x=dst then P else x
  have distinct : P ≠ dst := src ▸ move.1
  have inv (x) : swap (swap x)=x := by
    by_cases a : x=P <;> by_cases e : x=dst <;> simp_all [swap,Ne.symm distinct]
  have inj (a b : Fin 4) (e : swap a=swap b) : a=b := by simpa only [inv] using congrArg swap e
  obtain ⟨zs,hl,he,hc⟩ := below_path b v ys legal
  obtain ⟨ts,ht,et,nt⟩ := rename_pegs swap inj _ zs hl
  have stable : swap ∘ belowBoard b v=belowBoard b v := by
    funext i
    have h := move.2 (belowIndex b i) (show belowIndex b i < b from i.isLt)
    have eq : belowBoard b v i=c (belowIndex b i) := by
      exact congrFun (below_place_dropped b b (Nat.lt_irrefl _) c dst) i
    simp only [Function.comp_apply,eq,belowBoard] at *
    rw [src] at h
    simp [swap,eq,h.1,h.2]
  rw [stable] at ht et
  obtain ⟨ms,hm,em,nm⟩ := lift_over_base _ dst ts ht
  have vb : v b=dst := by simp [v,place]
  have initial : withBase (belowBoard b v) dst=v := vb ▸ base_view v
  rw [initial] at hm em
  rw [et,he] at em
  obtain ⟨A,B,ne,off⟩ := free
  obtain ⟨d,hd⟩ := occupied
  have op := off d; rw [hd] at op
  obtain ⟨Q,qp,qd,oq⟩ : ∃ Q : Fin 4, Q ≠ P ∧ Q ≠ dst ∧ ∀ i, run v ys i ≠ Q := by
    by_cases ad : A=dst
    · exact ⟨B,Ne.symm op.2,ad ▸ ne.symm,fun i => (off i).2⟩
    · exact ⟨A,Ne.symm op.1,ad,fun i => (off i).1⟩
  let target := withBase (swap ∘ belowBoard b (run v ys)) dst
  have clear (i) : target i ≠ P ∧ target i ≠ Q := by
    apply Fin.lastCases (motive := fun i => target i ≠ P ∧ target i ≠ Q) _ _ i
    · simpa [target,withBase] using And.intro distinct.symm qd.symm
    · intro j
      have d := dstEmpty (belowIndex b j)
      change run v ys (belowIndex b j) ≠ dst at d
      have q := oq (belowIndex b j)
      by_cases h : run v ys (belowIndex b j)=P <;>
        simp [target,withBase,Function.comp_def,belowBoard,swap,h,d,q,distinct.symm,qd.symm]
  exact ⟨target,⟨ms,hm,em,by omega⟩,⟨P,Q,Ne.symm qp,clear⟩,fun i => (clear i).1⟩


theorem pile_last (L : Nat) (c : Board (n+1) 4) (P : Fin 4) :
    pile L c P (n+1) = pile L (belowBoard (Fin.last n) c) P n +
      (if c (Fin.last n)=P then weight L n else 0) := by
  rw [show pile L (belowBoard (Fin.last n) c) P n = pile L c P n from pile_restrict ..]
  unfold pile; rw [rankSum]; simp [pegTerm]; rfl

/-- A common form of Grosu's Lemmas 13 and 14. The starting board is
arbitrary. Every disk initially on the queried peg must move, and the
ending board must have two empty pegs. -/
theorem charge_to_two_free (metric : BouschDistance) (L : Nat) (c : Board n 4)
    (ms : List (Move n 4)) (legal : LegalPath c ms) (free : TwoFree (run c ms)) (P : Fin 4)
    (hits : ∀ i, c i=P → Visits ms i) : pile L c P n ≤ ms.length+penalty L := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let b := Fin.last n
    let small := belowBoard b c
    by_cases top : c b=P
    · by_cases empty : ∀ i, run c ms i ≠ P
      · exact charge_empty metric L ⟨ms,legal,rfl,Nat.le_refl _⟩ free P empty
      obtain ⟨i,oi⟩ := Classical.not_forall.mp empty
      have occupied : run c ms i=P := Classical.not_not.mp oi
      obtain ⟨xs,dst,ys,rfl,idle⟩ := first_disk_move b ms (hits b top)
      obtain ⟨hl,hr⟩ := (legalPath_append ..).mp legal
      let cut := run c xs
      let v := place cut b dst
      have same : cut b=P := (run_stationary c b xs idle).trans top
      have distinct : P ≠ dst := same ▸ hr.1.1
      rw [run_append] at free occupied
      change TwoFree (run v ys) at free
      change run v ys i=P at occupied
      by_cases noDst : ∀ i, run v ys i ≠ dst
      · obtain ⟨target,tail,tf,clear⟩ := reflected_suffix cut P dst same hr.1 ys hr.2 free noDst ⟨i,occupied⟩
        have front : Reach c v (xs.length+1) :=
          ⟨xs++[(b,dst)],(legalPath_append ..).mpr ⟨hl,hr.1,trivial⟩,run_append ..,by simp⟩
        have cost := charge_empty metric L (front.trans tail) tf P clear
        simp only [List.length_append,List.length_cons]; omega
      · obtain ⟨j,oj⟩ := Classical.not_forall.mp noDst
        have support := support_of_occupied free distinct i j occupied (Classical.not_not.mp oj)
        have clear (d : Fin b.val) := hr.1.2 (belowIndex b d) (show belowIndex b d < b from d.isLt)
        have off (d : Fin b.val) : belowBoard b cut d ≠ P ∧ belowBoard b cut d ≠ dst :=
          ⟨same ▸ (clear d).1,(clear d).2⟩
        have pre := metric_reach metric L (below_path b c xs hl) P dst distinct off
        have tail := (below_path b v ys hr.2).back
        have ve : belowBoard b v=belowBoard b cut := below_place_dropped b b (Nat.lt_irrefl _) _ _
        rw [ve] at tail
        have extra : weight L n ≤ ys.length+1 := by
          cases n with
          | zero => have h := weight_at L 0 0 (by decide); change weight L 0 = min _ 1 at h; omega
          | succ k =>
            obtain ⟨zs,hz,ez,len⟩ := tail
            have estimate := disjoint_supports metric _ zs hz P dst distinct
              (fun d => support (belowIndex b d)) (ez ▸ off)
            have price := disk_price L (k+1)
            change frameFour (k+3) ≤ _ at estimate
            change 4*weight L (k+1) ≤ frameFour (k+3)+3 at price
            omega
        rw [pile_last,if_pos top]
        change pile L (belowBoard (Fin.last n) c) P n ≤ _ at pre
        simp only [List.length_append,List.length_cons]; omega
    · obtain ⟨hz,ez⟩ := project_below b c ms legal
      have sub := ih (belowBoard b c) (belowMoves b ms) hz (ez ▸ free_restrict free b)
        (fun i h => below_retains_visit (b := b) i (hits (belowIndex b i) h))
      have cost := belowMoves_length_le b ms
      rw [pile_last,if_neg top,Nat.add_zero]
      exact Nat.le_trans sub (Nat.add_le_add_right cost _)


/-- The single-pile specialization (Grosu, Lemma 8) gives the full
four-peg tower lower bound by applying the distance estimate to a
short evacuation obtained from any alleged short transfer. -/
theorem four_tower_of_bousch (metric : BouschDistance) (n : Nat) : TowerLowerBound n 4 (frameFour n) := by
  cases n with
  | zero =>
    have val := four_level 0 0 (by decide); change frameFour 0=0 at val
    intro _ _ _ _ _ _; rw [val]; exact Nat.zero_le _
  | succ n =>
    apply Classical.byContradiction; intro bad
    obtain ⟨A,B,ms,ne,path,short⟩ := short_evacuation_of_tower_failure bad
    obtain ⟨v,k,eq,slot,_⟩ := coordinates n
    have get (L : Nat) : rankSum (weight L) n ≤ ms.length+penalty L := by
      have bound := metric n L (fun _ => A) ms A B path.legal ne path.evacuated
      have sum : rankSum (weight L) n=pile L (fun _ : Fin n => A) A n :=
        sum_congr n (fun i hi => by simp [pegTerm,hi])
      exact sum ▸ bound
    have val := four_level v (k+1) (by omega)
    rw [←Nat.add_assoc,eq] at val
    cases v with
    | zero =>
      have z : k=0 := by omega
      subst k; change 0=n at eq
      subst n; change frameFour 1=1 at val; change 2*ms.length+1 < frameFour 1 at short; omega
    | succ L =>
      rw [costFour_succ] at val
      rw [tri_succ] at eq
      have coord : tri L+(L+1+k)=n := by omega
      have bound := get L
      conv at bound => lhs; rw [←coord,mass_tail]
      rw [Nat.pow_succ,Nat.mul_add,Nat.mul_one] at val
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at bound
      rw [←Nat.mul_assoc L, Nat.mul_right_comm (2^L) 2 k,Nat.mul_comm (2^L) k] at val
      omega

end Hanoi.Grosu
