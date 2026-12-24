module

public import HanoiIntervalWalk

@[expose] public section

/-! A window of possible cuts in a real word. Through a letter the two
bounds must add up to u. Between letters, one unit of slack is allowed. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {i j : Fin p}

def Bill (t : Nat) (L R : Mask p) (A C : Request p) (u : Int) : Prop :=
  ∃ l r, Limit t L A l ∧ Limit t R C.reverse r ∧ l+r ≤ u

def Pin (S L : Mask p) (A : Request p) := ∃ x, S x ∧ ¬ L x ∧ Free x A

structure Window (t : Nat) (L R : Mask p) (A B C : Request p) (u : Int) : Prop where
  gap : ∀ P Q, B = P++Q → Bill t L R (A++P) (Q++C) (u+1)
  atMove : ∀ P M Q, B = P++M::Q → Bill t L R (A++P++[M]) (M::(Q++C)) u

def Zone (t : Nat) (S L R : Mask p) (W : Request p) (u : Int) : Prop :=
  ∃ A B C, W=A++B++C ∧ Pin S L A ∧ Pin S R C ∧ Window t L R A B C u

theorem Bill.flip (f : Bill t L R A C u) : Bill t R L C.reverse A.reverse u := by
  obtain ⟨l,r,a,c,e⟩ := f
  exact ⟨r,l,c,by simpa using a,by omega⟩

theorem Pin.rev (f : Pin S L A) : Pin S L A.reverse := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,by simpa [Free] using g⟩

theorem Pin.shrink (f : Pin S L A) (sub : X.Sublist A) : Pin S L X := by
  obtain ⟨x,s,l,g⟩ := f
  exact ⟨x,s,l,fun M h => g _ (sub.subset h)⟩

theorem Window.rev (f : Window t L R A B C u) :
    Window t R L C.reverse B.reverse A.reverse u := by
  constructor
  · intro P Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse] at r
    simpa using (f.gap _ _ r).flip
  · intro P M Q eq
    have r := congrArg List.reverse eq
    simp only [List.reverse_append,List.reverse_reverse,List.reverse_cons,List.append_assoc,
      List.singleton_append] at r
    simpa [List.reverse_append,List.append_assoc] using (f.atMove _ _ _ r).flip

theorem Zone.rev (f : Zone t S L R W u) : Zone t S R L W.reverse u := by
  obtain ⟨A,B,C,rfl,l,r,z⟩ := f
  exact ⟨_,_,_,by simp [List.append_assoc],r.rev,l.rev,z.rev⟩

theorem Window.trim (f : Window t L R A (P++B) C u) :
    Window t L R (A++P) B C u := by
  constructor
  · intro X Y e
    simpa [List.append_assoc] using f.gap (P++X) Y (by simp [e,List.append_assoc])
  · intro X M Y e
    simpa [List.append_assoc] using f.atMove (P++X) M Y (by simp [e,List.append_assoc])

theorem Window.of_bill (f : Bill t L R (A++B++C) (A++B++C) u) :
    Window t L R A B C u := by
  obtain ⟨l,r,left,right,h⟩ := f
  constructor
  · intro P Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),by omega⟩
    · rw [← List.append_assoc]
      exact (List.sublist_append_left ..).trans (List.sublist_append_left ..)
    · simp only [List.append_assoc]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)
  · intro P M Q e
    subst B
    refine ⟨l,r,weaken left ?_,weaken right (List.Sublist.reverse ?_),h⟩
    · simp [List.append_assoc]
    · simp only [List.append_assoc,List.cons_append]
      exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)

theorem Zone.start (l : Pin S L []) (r : Pin S R [])
    (f : Bill t L R W W u) : Zone t S L R W u :=
  ⟨[],W,[],by simp,l,r,Window.of_bill (by simpa using f)⟩

theorem Zone.absorbLeft (z : Zone t S L R W u) (le : ∀ x, E x → L x)
    (pr : Within L P) : Zone t S E R (P++W) u := by
  obtain ⟨A,B,C,rfl,⟨x,s,no,free⟩,r,f⟩ := z
  have extra : Free x P := fun M mem mx => no (pr M mem x mx)
  refine ⟨P++A,B,C,by simp [List.append_assoc],⟨x,s,fun h => no (le _ h),extra.append free⟩,r,?_⟩
  constructor
  · intro X Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.gap X Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩
  · intro X M Y eq
    obtain ⟨l,d,lo,hi,sum⟩ := f.atMove X M Y eq
    exact ⟨l,d,by simpa [List.append_assoc] using absorb lo le pr,hi,sum⟩

theorem Zone.absorbRight (z : Zone t S L R W u) (le : ∀ x, E x → R x)
    (pr : Within R P) : Zone t S L E (W++P) u := by
  have q := z.rev.absorbLeft le (P:=P.reverse) (by simpa [Within] using pr)
  simpa using q.rev

def Credit (t : Nat) (L : Mask p) (x : Fin p) (g : Int) : Prop :=
  g=0 ∨ (¬L x ∧ g=((2^t : Nat) : Int))
def Paid (g : Int) (A X : Request p) : Prop := g=0 ∨ X.length < A.length

theorem Paid.more (f : Paid g A X) (s : Y.length ≤ B.length) : Paid g (A++B) (X++Y) := by
  simp only [Paid,List.length_append] at *
  omega

theorem Paid.back (f : Paid g C Z) (s : Y.length ≤ B.length) : Paid g (B++C) (Y++Z) := by
  simp only [Paid,List.length_append] at *
  omega

theorem Walk.lower (l : Walk x A X i) (pay : Credit t L x g) (use : Paid g A X)
    (f : Limit t L A b) : Limit t L X (b-g+(A.length : Int)-X.length) := by
  by_cases zero : g=0
  · have lim := weaken f l.sub
    intro a w u s n k e
    have := lim a w u s n k e
    have sz := l.size
    omega
  obtain ⟨no,rfl⟩ := pay.resolve_left zero
  exact l.collect (use.resolve_left zero) no f

theorem Bill.delete (f : Bill t L R A C u) (l : Walk x A X i) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z)
    (eq : u-g-h+(A.length : Int)-X.length+C.length-Z.length=b) :
    Bill t L R X Z b := by
  obtain ⟨a,d,lo,hi,sum⟩ := f
  have rev : Paid h C.reverse Z.reverse := by simpa [Paid] using rp
  refine ⟨_,_,l.lower lc lp lo,r.rev.lower rc rev hi,?_⟩
  simp only [List.length_reverse]
  omega


theorem Walk.gap (m : Walk i B (P++Q) j) :
    ∃ a U V, B = U++V ∧ Walk i U P a ∧ Walk a V Q j := by
  cases Q with
  | nil =>
    rw [List.append_nil] at m
    exact ⟨_,_,[],(List.append_nil _).symm,m,.nil _⟩
  | cons z zs =>
    obtain ⟨a,U,V,rfl,l,f,r⟩ := m.kept
    exact ⟨a,U,_,rfl,l,.see f r⟩

def debit (u g h : Int) (W U : Request p) := u-g-h+(W.length : Int)-U.length

theorem Window.project (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Credit t L x g) (rc : Credit t R y h) (lp : Paid g A X) (rp : Paid h C Z) :
    Window t L R X Y Z (debit u g h (A++B++C) (X++Y++Z)) := by
  constructor
  · intro P Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,right⟩ := m.gap
    apply (f.gap U V rfl).delete (l.append left) (right.append r) lc rc
      (lp.more left.size) (rp.back right.size)
    simp only [debit,List.length_append]; omega
  · intro P M Q e
    subst Y
    obtain ⟨a,U,V,rfl,left,no,right⟩ := m.kept
    have one : Walk a [M] [M] a := .see no (.nil _)
    apply (f.atMove U M V rfl).delete ((l.append left).append one)
      (.see no (right.append r)) lc rc ((lp.more left.size).more one.size) _
    · simp only [debit,List.length_append,List.length_cons,List.length_nil]; omega
    · exact rp.back (B:=M::V) (Y:=M::Q) (by
        simp only [List.length_cons]; have := right.size; omega)

theorem Window.empty (f : Bill t L R A C (u+1)) : Window t L R A [] C u := by
  constructor
  · intro P Q eq
    simp only [eq_comm,List.append_eq_nil_iff] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simpa using f
  · intro P M Q eq; simp at eq

def Earn (t : Nat) (S L : Mask p) (x : Fin p) (g : Int) :=
  Credit t L x g ∧ (g ≠ 0 → S x)

def Ready (t : Nat) (S L R : Mask p) (x y : Fin p) (g h u : Int) (C Z : Request p) : Prop :=
  ∀ {A B X Y : Request p} {i j : Fin p},
    Window t L R A B C u →
    Walk x A X i → Walk i B Y j → Walk j C Z y →
    Pin S L X → Pin S R Z → Paid g A X → Paid h (B++C) (Y++Z) →
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z))

theorem trimLeft (lc : Earn t S L x g) (rc : Earn t S R y h)
    (next : Ready t S L R x y g h u C Z)
    (f : Window t L R A B C u) (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (pin : Pin S L X) (endpin : Pin S R Z)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  by_cases done : Paid g A X
  · exact next f l m r pin endpin done rp
  have nz : g ≠ 0 := fun e => done (.inl e)
  have eq : X.length = A.length := by have := l.size; unfold Paid at done; omega
  obtain ⟨ei,ex,free⟩ := l.fixed eq
  subst i X
  have lt : Y.length < B.length := by
    simp only [Paid,List.length_append] at lp; omega
  obtain ⟨P,z,Q,V,rfl,rfl,ok,ne,w⟩ := m.first lt
  let T := ends x z
  have segment : Walk x (P++[T]) P z := by
    simpa using (Walk.idle ok).append (.go ne (.nil _))
  have left := l.append segment
  have paid : Paid g (A++(P++[T])) (A++P) := .inr (by simp)
  have newpin : Pin S L (A++P) :=
    ⟨x,lc.2 nz,(lc.1.resolve_left nz).1,free.append ok⟩
  by_cases more : Paid h (Q++C) (V++Z)
  · have win : Window t L R (A++(P++[T])) Q C u := by
      apply Window.trim
      simpa [T] using f
    simpa only [T,List.append_assoc,List.singleton_append] using
      next win left w r newpin endpin paid more
  have nr : h ≠ 0 := fun e => more (.inl e)
  have tail := w.append r
  have equal : (V++Z).length = (Q++C).length := by
    have := tail.size; unfold Paid at more; omega
  obtain ⟨ey,back,idle⟩ := tail.fixed equal
  subst z
  have newend : Pin S R (V++Z) :=
    ⟨_,rc.2 nr,(rc.1.resolve_left nr).1,by rwa [back]⟩
  have right : Walk x (T::(Q++C)) (V++Z) y := .go ne tail
  have core := f.atMove P T Q rfl
  refine ⟨A++P,[],V++Z,by simp [List.append_assoc],newpin,newend,Window.empty ?_⟩
  rw [List.append_assoc A P [T]] at core
  apply core.delete left right lc.1 rc.1 paid (.inr (by simp [equal]))
  simp only [debit,List.length_append,List.length_cons,List.length_nil] at *
  omega

theorem Window.delete (f : Window t L R A B C u)
    (l : Walk x A X i) (m : Walk i B Y j) (r : Walk j C Z y)
    (lc : Earn t S L x g) (rc : Earn t S R y h)
    (pin : Pin S L A) (endpin : Pin S R C)
    (lp : Paid g (A++B) (X++Y)) (rp : Paid h (B++C) (Y++Z)) :
    Zone t S L R (X++Y++Z) (debit u g h (A++B++C) (X++Y++Z)) := by
  apply trimLeft lc rc _ f l m r (pin.shrink l.sub) (endpin.shrink r.sub) lp rp
  intro A B X Y i j win l m r lpin rpin left right
  have e : debit u g h (A++B++C) (X++Y++Z) =
      debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse) := by
    simp only [debit,List.length_append,List.length_reverse]
    omega
  rw [e]
  suffices q : Zone t S R L (Z.reverse++Y.reverse++X.reverse)
      (debit u h g (C.reverse++B.reverse++A.reverse) (Z.reverse++Y.reverse++X.reverse)) by
    simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc] using q.rev
  apply trimLeft rc lc _ win.rev r.rev m.rev l.rev rpin.rev lpin.rev
  · simp only [Paid,List.length_append,List.length_reverse] at right ⊢; omega
  · exact (show Paid g A.reverse X.reverse by simpa [Paid] using left).back m.rev.size
  intro D F I J a b w d q s pd ps paid _
  exact ⟨I,J,_,rfl,pd,ps,w.project d q s rc.1 lc.1 paid (by simpa [Paid] using left)⟩

end Hanoi.Replay.AllPegWitness
