module

public import HanoiIntervalWindow

@[expose] public section

/-! Local boards. The interfaces L and R need only be proper subsets of
the board. No global assumption on the reappearance of peg names is needed. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}

def Part (D S : Mask p) := ∀ x, D x → S x
def minus (S : Mask p) (x : Fin p) : Mask p := fun i => S i ∧ i ≠ x
def blank : Mask p := fun _ => False
def whole : Mask p := fun _ => True

def points (S : Mask p) := (List.finRange p).filter (fun i => decide (S i))
def num (S : Mask p) := (points S).length

@[simp] theorem has (x : Fin p) : x ∈ points S ↔ S x := by
  simp [points,rank_mem x]

theorem order (S : Mask p) : (points S).Pairwise (· < ·) :=
  (rank_order _).filter _

theorem distinct (i j : Fin (num S))
    (e : (points S).get i = (points S).get j) : i=j := by
  have h := List.pairwise_iff_getElem.mp (order S)
  change Fin (points S).length at i j
  rw [List.get_eq_getElem,List.get_eq_getElem] at e
  by_cases lt : i.val < j.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ i.isLt j.isLt lt)) e)
  by_cases gt : j.val < i.val
  · exact False.elim ((Fin.ne_of_lt (h _ _ j.isLt i.isLt gt)) e.symm)
  omega

theorem num_sub (sx : S x) : num (minus S x)+1 = num S := by
  have nd : (points S).Nodup := (order S).imp (fun h => Fin.ne_of_lt h)
  have eq : points (minus S x) = (points S).erase x := by
    rw [nd.erase_eq_filter]
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : S i <;> by_cases g : i = x <;> simp [minus,h,g]
  have mem : x ∈ points S := (has _).mpr sx
  rw [num,eq,List.length_erase_of_mem mem,num]
  have := List.length_pos_of_mem mem
  omega

theorem part_size (sub : Part D S) : num D ≤ num S := by
  have eq : points D = (points S).filter (fun i => decide (D i)) := by
    unfold points
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : D i
    · simp [h,sub i h]
    · simp [h]
  rw [num,eq]
  exact List.filter_sublist.length_le

@[simp] theorem num_whole : num (whole (p:=p)) = p := by
  have e : points (whole (p:=p)) = List.finRange p := List.filter_eq_self.mpr (by
    simp [whole]; exact fun _ => @decide_eq_true True (propDecidable True) trivial)
  rw [num,e,List.length_finRange]
@[simp] theorem num_blank : num (blank (p:=p)) = 0 := by
  simp [num,points,blank]; exact fun _ => @decide_eq_false False (propDecidable False) (fun h => h)

theorem restrict_num (sx : S x) : ∃ f : Fin p → Fin (num S),
    ∀ i j, S i → S j → f i = f j → i=j := by
  have pos := List.length_pos_of_mem ((has _).mpr sx)
  have ex (i : Fin p) (h : S i) : ∃ j : Fin (num S), (points S).get j = i :=
    List.get_of_mem ((has _).mpr h)
  let f (i : Fin p) : Fin (num S) := if h : S i then (ex i h).choose else ⟨0,pos⟩
  have eq (i) (h : S i) : (points S).get (f i) = i := by
    simpa [f,h] using (ex i h).choose_spec
  exact ⟨f,fun i j a b e => (eq i a).symm.trans
    ((congrArg (points S).get e).trans (eq j b))⟩

def Old (t p : Nat) := ∀ a, a ≤ p → Support a (2^t) (cap t a)

theorem limit_here (old : Old t p) (sx : S x) (part : Part L S) (inS : Within S W) :
    Limit t L W (cap t (num S)) := by
  obtain ⟨f,inj⟩ := restrict_num sx
  have sz : num S ≤ p := by simpa using part_size (S:=whole) (D:=S) (fun _ _ => trivial)
  exact initial_limit (old _ sz) f inj part inS

theorem limit_full (f : Limit t S W b) : (cap t (num S) : Int) ≤ b :=
  absorbed f (points S).get distinct (fun i => (has _).mp (List.get_mem _ i))

theorem limit_nil (f : Limit t L W b) : 0 ≤ b := by
  have h := f [] (by simp [Within]) [] (List.nil_sublist _) 0 0
    ⟨fun i => Fin.elim0 i,[],.done _,fun i => Fin.elim0 i,rfl⟩
  simpa using h

theorem Walk.source (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    S x := by
  obtain ⟨P,z,Q,V,rfl,_,_,_,_⟩ := f.first less
  exact ins (ends x z) (by simp) x (.inl rfl)

theorem mono_cap (t : Nat) {i j : Nat} (h : i ≤ j) : cap t i ≤ cap t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    apply Nat.le_trans ih
    cases t <;> simp [cap] <;> omega

theorem rise (t a : Nat) :
    cap (t+1) (a+1) = cap (t+1) a + 2*cap t (a+1) + a := by rw [cap]

def link (t : Nat) (S : Mask p) : Int := cap (t+1) (num S)
def low (t : Nat) (S : Mask p) : Int := cap t (num S)
def costOf (t : Nat) (S : Mask p) (u : Int) := link t S - 2*low t S + u
def rankOf (S : Mask p) := 3^(num S)

structure Bag (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop where
  left : Part L S
  right : Part R S
  inside : Within S W
  zone : Zone t S L R W u
  tiny : num S = 1 → 0 ≤ u

theorem Bag.turn (b : Bag t L R S W u) : Bag t R L S W.reverse u :=
  ⟨b.right,b.left,by simpa [Within] using b.inside,b.zone.rev,b.tiny⟩

theorem Bag.extendL (b : Bag t L R S W u) (le : Part E L) (prep : Within L P) :
    Bag t E R S (P++W) u := by
  refine ⟨fun x h => b.left x (le x h),b.right,?_,b.zone.absorbLeft le prep,b.tiny⟩
  intro M m x h
  rcases List.mem_append.mp m with z|z
  · exact b.left _ (prep _ z _ h)
  · exact b.inside _ z _ h

theorem Bag.extendR (b : Bag t L R S W u) (le : Part E R) (prep : Within R P) :
    Bag t L E S (W++P) u := by
  simpa using (b.turn.extendL le (P:=P.reverse) (by simpa [Within] using prep)).turn

theorem Bag.empty (b : Bag t L R S [] u) : link t R ≤ costOf t S u := by
  obtain ⟨A,B,C,_,_,⟨x,s,no,_⟩,win⟩ := b.zone
  obtain ⟨_,_,l,r,ineq⟩ := win.gap [] B rfl
  have lb := limit_nil l
  have rb := limit_nil r
  have sz := num_sub s
  have sm := part_size (S:=minus S x) (D:=R)
    (fun y hy => ⟨b.right _ hy,fun eq => no (eq ▸ hy)⟩)
  have m := mono_cap (t+1) sm
  unfold costOf link low
  rw [← sz,rise]
  by_cases pos : num (minus S x) = 0
  · rw [pos,one]
    rw [pos] at m
    have := b.tiny (by omega)
    omega
  · omega

theorem Walk.two_pegs (f : Walk x A X y) (less : X.length < A.length) (ins : Within S A) :
    2 ≤ num S := by
  have s := f.source less ins
  obtain ⟨P,z,Q,V,rfl,_,_,ne,_⟩ := f.first less
  have zS : S z := ins (ends x z) (by simp) z (.inr rfl)
  have zE : minus S x z := ⟨zS,ne.symm⟩
  have pos : 0 < num (minus S x) := List.length_pos_of_mem ((has z).mpr zE)
  have := num_sub s
  omega

/-- The word can be split into two parts, each omitting a private
peg, with one unit of slack between the two replay bounds. -/
def Divide (t : Nat) (L R S : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ x y A C, W = A++C ∧ S x ∧ ¬L x ∧ S y ∧ ¬R y ∧ x ≠ y ∧
    Free x A ∧ Free y C ∧ Bill t L R A C (u+1)

theorem Divide.turn (d : Divide t L R S W u) : Divide t R L S W.reverse u := by
  obtain ⟨x,y,A,C,rfl,s,l,t,r,n,f,g,b⟩ := d
  exact ⟨y,x,C.reverse,A.reverse,by simp,t,r,s,l,n.symm,by simpa [Free] using g,
    by simpa [Free] using f,b.flip⟩

theorem can_pay (solid : ¬Divide t L R S (A++B++C) u)
    (f : Window t L R A B C u) (pin : Pin S R C)
    (l : Walk x (A++B) X i) (r : Walk i C Z y)
    (lc : Earn t S L x g) (req : g ≠ 0 → X.length+Z.length < (A++B).length+C.length ∨ R y) :
    Paid g (A++B) X := by
  by_cases nz : g=0
  · exact .inl nz
  right
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨eq,ex,off⟩ := l.fixed (Nat.le_antisymm l.size bad)
  subst i
  obtain ⟨z,sz,no,free⟩ := pin
  have ne : x ≠ z := by
    rintro rfl
    obtain ⟨rfl,ey⟩ := r.untouched free
    rcases req nz with lt|ry
    · rw [ex,ey] at lt; omega
    · exact no ry
  exact solid ⟨_,_,_,_,rfl,lc.2 nz,(lc.1.resolve_left nz).1,sz,no,ne,off,free,
    by simpa using f.gap B [] (by simp)⟩

def unitCredit (t : Nat) : Int := (2^t : Nat)
def port (t : Nat) (L : Mask p) (x : Fin p) : Int := if L x then unitCredit t else 0

/-- A moving disk has one credit per end, except at a shared peg.
For a stationary disk we account for the difference in interface occupancy. -/
structure Pays (t : Nat) (L R : Mask p) (x y : Fin p) (W U : Request p) (v : Int) : Prop where
  left : port t L x - port t R y ≤ v
  right : port t R y - port t L x ≤ v
  active : U.length < W.length → 2*unitCredit t - port t L x - port t R y ≤ v

theorem credit_exists (ins : Within S W) (l : Part L S) (r : Part R S)
    (w : Walk x W U y) (t : Nat) :
    ∃ g h, Earn t S L x g ∧ Earn t S R y h ∧
      (g ≠ 0 → U.length < W.length ∨ R y) ∧
      (h ≠ 0 → U.length < W.length ∨ L x) ∧ Pays t L R x y W U (g+h) := by
  have pos : 0 ≤ unitCredit t := Int.ofNat_nonneg _
  by_cases act : U.length < W.length
  · have a := w.source act ins
    have c : S y := w.rev.source (by simpa using act) (by simpa [Within] using ins)
    refine ⟨unitCredit t-port t L x,unitCredit t-port t R y,?_,?_,fun _ => .inl act,
      fun _ => .inl act,?_⟩
    · by_cases e : L x
      · exact ⟨.inl (by simp [port,e]),fun _ => a⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => a⟩
    · by_cases e : R y
      · exact ⟨.inl (by simp [port,e]),fun _ => c⟩
      · exact ⟨.inr ⟨e,by simp [port,e,unitCredit]⟩,fun _ => c⟩
    · constructor <;> unfold port <;> split <;> split <;> omega
  obtain ⟨ey,_,_⟩ := w.fixed (by have := w.size; omega)
  subst y
  have z (D : Mask p) : Earn t S D x 0 := ⟨.inl rfl,fun h => False.elim (h rfl)⟩
  by_cases a : L x <;> by_cases b : R x
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩
  · refine ⟨0,unitCredit t,z _,⟨.inr ⟨b,rfl⟩,fun _ => l _ a⟩,by simp,fun _ => .inr a,?_⟩
    constructor <;> simp only [port,if_pos a,if_neg b] <;> omega
  · refine ⟨unitCredit t,0,⟨.inr ⟨a,rfl⟩,fun _ => r _ b⟩,z _,fun _ => .inr b,by simp,?_⟩
    constructor <;> simp only [port,if_neg a,if_pos b] <;> omega
  · exact ⟨0,0,z _,z _,by simp,by simp,by constructor <;> simp [port,a,b,act]⟩

theorem Bag.project (bag : Bag t L R S W u) (w : Walk x W U y)
    (solid : ¬ Divide t L R S W u) :
    ∃ v, Bag t L R S U v ∧ Pays t L R x y W U
      (costOf t S u - costOf t S v + W.length - U.length) := by
  obtain ⟨g,h,lc,rc,lreq,rreq,pay⟩ := credit_exists bag.inside bag.left bag.right w t
  have small : num S = 1 → 0 ≤ debit u g h W U := by
    intro one
    have lt : ¬U.length < W.length := fun h => by have := w.two_pegs h bag.inside; omega
    obtain ⟨e,_,_⟩ := w.fixed (by have := w.size; omega)
    subst y
    have gn : g=0 := by
      by_cases nz : g=0
      · exact nz
      have r := bag.right _ ((lreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (lreq nz).resolve_left lt)
      have mem : minus S z x := ⟨r,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have hn : h=0 := by
      by_cases nz : h=0
      · exact nz
      have l := bag.left _ ((rreq nz).resolve_left lt)
      obtain ⟨_,_,_,_,⟨z,zs,no,_⟩,_⟩ := bag.zone
      have ne : x ≠ z := fun eq => no (eq ▸ (rreq nz).resolve_left lt)
      have mem : minus S z x := ⟨l,ne⟩
      have pos : 0 < num (minus S z) := List.length_pos_of_mem ((has x).mpr mem)
      have := num_sub zs; omega
    have := bag.tiny one
    have := w.size
    unfold debit; omega
  refine ⟨debit u g h W U,⟨bag.left,bag.right,fun M h => bag.inside M (w.sub.subset h),?_,small⟩,?_⟩
  · obtain ⟨A,B,C,eq,left,right,f⟩ := bag.zone
    subst W
    obtain ⟨j,P,Z,e,ab,r⟩ := w.cut
    subst U
    obtain ⟨i,X,Y,e,l,m⟩ := ab.cut
    subst P
    have lp := can_pay solid f right (l.append m) r lc (fun nz => by
      simpa only [List.length_append] using lreq nz)
    have s : ¬Divide t R L S (C.reverse++B.reverse++A.reverse) u := by
      intro d; exact solid (by simpa [List.append_assoc] using d.turn)
    have rp := can_pay s f.rev left.rev (r.rev.append m.rev) l.rev rc (fun nz => by
      simp only [List.length_append,List.length_reverse] at *
      rcases rreq nz with q|q
      · exact .inl (by omega)
      · exact .inr q)
    apply f.delete l m r lc rc left right lp
    simp only [Paid,List.length_append,List.length_reverse] at rp ⊢; omega
  · rw [show costOf t S u - costOf t S (debit u g h W U) + W.length - U.length =
        g+h by unfold costOf debit; omega]
    exact pay

end Hanoi.Replay.AllPegWitness
end
