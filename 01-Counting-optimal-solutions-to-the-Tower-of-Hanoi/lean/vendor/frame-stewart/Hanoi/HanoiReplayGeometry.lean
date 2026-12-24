module

public import HanoiReplayClip
public import HanoiReplayPrefix

@[expose] public section

/-! Reducing a possible failure on five pegs to two ordered exterior disks. -/
namespace Hanoi.Replay
open Essential

variable {m t : Nat} {c : Board m 5} {xs ys : List (Move m 5)} {P Q : Fin 5}

structure Arms (c : Board m 5) (xs ys : List (Move m 5)) (P Q : Fin 5) : Prop where
  ne : P ≠ Q
  left : LegalPath c xs
  right : LegalPath c ys
  offL : Avoids P (word c xs)
  offR : Avoids Q (word c ys)
  cover : ∀ i, Visits xs i ∨ Visits ys i

theorem Arms.swap (h : Arms c xs ys P Q) : Arms c ys xs Q P :=
  ⟨h.ne.symm,h.right,h.left,h.offR,h.offL,fun i => (h.cover i).symm⟩

theorem Arms.leftFree (h : Arms c xs ys P Q) (t : Nat) :
    Free t (count (Visits xs)) (word c xs) :=
  freeFourOff t (active c xs h.left) h.offL

theorem Arms.rightTower (h : Arms c xs ys P Q) (t : Nat) {A : Fin 5}
    (tower : Tower (count (fun i => ¬Visits xs i)) A (word c ys)) :
    Paid t m (word c xs) (word c ys) :=
  Paid.combine (h.leftFree t) (towerFourOff t tower h.offR) (Nat.le_of_eq (count_compl _).symm)

theorem Arms.rightStack (h : Arms c xs ys P Q) (t : Nat) (A : Fin 5)
    (stacked : ∀ i, ¬Visits xs i → c i = A) : Paid t m (word c xs) (word c ys) := by
  apply h.rightTower t (A := A)
  exact towerGroup _ _ _ h.right (fun i hi => (h.cover i).resolve_left hi) A
    (fun i hi ne => False.elim (ne (stacked i hi)))

/-- No peg holds exclusive disks of opposite arms. -/
theorem Arms.separate (h : Arms c xs ys P Q) {i j : Fin m}
    (x : ¬Visits ys i) (y : ¬Visits xs j) : c i ≠ c j := by
  have xi := (h.cover i).resolve_right x
  have yj := (h.cover j).resolve_left y
  by_cases lt : i < j
  · exact fun eq => (barrier i j lt c ys h.right x).1 eq.symm yj
  by_cases eq : i = j
  · subst i; exact False.elim (y xi)
  exact fun e => (barrier j i (by omega) c xs h.left y).1 e xi

private theorem fourCover (a b d e x : Fin 4) (ab : a ≠ b) (ad : a ≠ d) (ae : a ≠ e)
    (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e) (xb : x ≠ b) (xd : x ≠ d) :
    x = a ∨ x = e := by omega

theorem fiveCover {A B D E F x : Fin 5}
    (ab : A ≠ B) (ad : A ≠ D) (ae : A ≠ E) (af : A ≠ F)
    (bd : B ≠ D) (be : B ≠ E) (bf : B ≠ F)
    (de : D ≠ E) (df : D ≠ F) (ef : E ≠ F)
    (xb : x ≠ B) (xd : x ≠ D) (xf : x ≠ F) : x = A ∨ x = E := by
  have ne {i j : Fin 5} (a : i ≠ F) (b : j ≠ F) (h : i ≠ j) :
      omitPeg F i ≠ omitPeg F j := fun eq => h (omit_inj a b eq)
  exact (fourCover _ _ _ _ _ (ne af bf ab) (ne af df ad) (ne af ef ae) (ne bf df bd)
    (ne bf ef be) (ne df ef de) (ne xf bf xb) (ne xf df xd)).imp
    (omit_inj xf af) (omit_inj xf ef)

def Exterior (c : Board m 5) (ys : List (Move m 5)) (Q : Fin 5) (i : Fin m) :=
  ¬Visits ys i ∧ c i ≠ Q

theorem Arms.firstExterior (h : Arms c xs ys P Q)
    (fails : ¬Paid t m (word c xs) (word c ys)) :
    ∃ f, Exterior c ys Q f ∧ ∀ i, Exterior c ys Q i → f ≤ i := by
  have ex : ∃ i, Exterior c ys Q i := by
    apply Classical.byContradiction
    intro no
    exact fails (h.swap.rightStack t Q (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩))).swap
  obtain ⟨i,hi⟩ := ex
  have nn : ∃ k, ∃ j, Exterior c ys Q j ∧ j.val = k := ⟨_,i,hi,rfl⟩
  obtain ⟨_,⟨f,hf,rfl⟩,least⟩ := least_witness nn
  exact ⟨f,hf,fun j hj => least _ ⟨j,hj,rfl⟩⟩

/-- A second exterior blocker earlier than g leaves only P and c g
available to the largest exclusive disks on the right. -/
theorem twoBlocked_tower (ne : P ≠ Q) (right : LegalPath c ys)
    (offR : Avoids Q (word c ys)) (startL : ∀ {i}, Visits xs i → c i ≠ P)
    (cover : ∀ i, Visits xs i ∨ Visits ys i) {f j g : Fin m}
    (ef : Exterior c ys Q f) (ej : Exterior c ys Q j)
    (eg : Exterior c xs P g) (first : ∀ i, Exterior c xs P i → g ≤ i)
    (fg : f < g) (jg : j < g) (apart : c j ≠ c f) :
    Tower (count (fun i => ¬Visits xs i)) P (word c ys) := by
  have fp := startL ((cover f).resolve_right ef.1)
  have jp := startL ((cover j).resolve_right ej.1)
  have gq := offR.start ((cover g).resolve_left eg.1)
  have diff {i} (lt : i < g) (fixed : ¬Visits ys i) : c i ≠ c g :=
    fun e => (barrier i g lt c ys right fixed).1 e.symm ((cover g).resolve_left eg.1)
  have only {x} (xq : x ≠ Q) (xf : x ≠ c f) (xj : x ≠ c j) : x = P ∨ x = c g :=
    fiveCover ne fp.symm eg.2.symm jp.symm ef.2.symm gq.symm ej.2.symm
      (diff fg ef.1) apart.symm (diff jg ej.1).symm xq xf xj
  apply towerGroup _ _ _ right (fun i hi => (cover i).resolve_left hi)
  intro i ni ne
  have ge := first i ⟨ni,ne⟩
  have hi := high_sub i.val c ys
  have offF := locked f (show f.val ≤ i.val by omega) c ys right ef.1
  have offJ := locked j (show j.val ≤ i.val by omega) c ys right ej.1
  have offQ := offR.sub hi
  refine ⟨c g,?_⟩
  rintro ⟨a,b⟩ v
  have ab : a < b := proper _ _ right _ (hi.subset v)
  have ha : a = P ∨ a = c g := only (offQ _ v).1 (offF _ v).1 (offJ _ v).1
  have hb : b = P ∨ b = c g := only (offQ _ v).2 (offF _ v).2 (offJ _ v).2
  unfold edge; split <;> congr 1 <;> omega

theorem Arms.twoBlocked (h : Arms c xs ys P Q) (t : Nat) {f j g : Fin m}
    (ef : Exterior c ys Q f) (ej : Exterior c ys Q j)
    (eg : Exterior c xs P g) (first : ∀ i, Exterior c xs P i → g ≤ i)
    (fg : f < g) (jg : j < g) (apart : c j ≠ c f) :
    Paid t m (word c xs) (word c ys) :=
  h.rightTower t (twoBlocked_tower h.ne h.right h.offR (fun v => h.offL.start v)
    h.cover ef ej eg first fg jg apart)

/-- The unresolved geometry after choosing the earlier of the two
smallest exterior exclusive disks. -/
structure OrderedArms (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop extends Arms c xs ys P Q where
  sizes : Remaining t m (count (Visits xs)) (count (Visits ys))
    (count (fun i => Visits xs i ∧ Visits ys i))
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f
  spreadL : ∀ A, ∃ i, ¬Visits ys i ∧ c i ≠ A
  spreadR : ∀ A, ∃ i, ¬Visits xs i ∧ c i ≠ A

theorem Arms.orderIf (h : Arms c xs ys P Q) (fails : ¬Paid t m (word c xs) (word c ys))
    {f g : Fin m} (ef : Exterior c ys Q f) (eg : Exterior c xs P g)
    (lf : ∀ i, Exterior c ys Q i → f ≤ i) (lg : ∀ i, Exterior c xs P i → g ≤ i)
    (lt : f < g) : OrderedArms t c xs ys P Q f g := by
  refine ⟨h,remaining (active c xs h.left) (active c ys h.right) h.offL h.offR
    (count_union h.cover) fails,ef,eg,lf,lg,lt,?_,?_,?_⟩
  · intro j jg ej
    exact Classical.byContradiction (fun ne => fails (h.twoBlocked t ef ej eg lg lt jg ne))
  · intro A
    apply Classical.byContradiction
    intro no
    exact fails (h.swap.rightStack t A (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩))).swap
  · intro A
    apply Classical.byContradiction
    intro no
    exact fails (h.rightStack t A (fun i ni =>
      Classical.byContradiction (fun ne => no ⟨i,ni,ne⟩)))

def OrderedFive : Prop :=
  ∀ {t m : Nat} {c : Board m 5} {xs ys : List (Move m 5)} {P Q : Fin 5} {f g : Fin m},
    OrderedArms t c xs ys P Q f g → Paid t m (word c xs) (word c ys)

theorem OrderedFive.sufficesForQ (proof : OrderedFive) : QFive := by
  apply RemainingFive.sufficesForQ
  intro t n c xs ys P Q ne lx ly ax ay both _
  have h : Arms c xs ys P Q := ⟨ne,lx,ly,ax,ay,both⟩
  apply Classical.byContradiction
  intro fail
  have rev : ¬Paid t n (word c ys) (word c xs) := fun x => fail x.swap
  obtain ⟨f,ef,lf⟩ := h.firstExterior fail
  obtain ⟨g,eg,lg⟩ := h.swap.firstExterior rev
  have sep := h.separate ef.1 eg.1
  have different : f ≠ g := fun e => sep (congrArg c e)
  by_cases lt : f < g
  · exact fail (proof (h.orderIf fail ef eg lf lg lt))
  · exact rev (proof (h.swap.orderIf rev eg ef lg lf (by omega)))

/-- Geometry seen by a four-peg arm. Only the active set of xs is
used. Its original trajectory can live on more pegs. -/
structure RightData (t : Nat) (c : Board m 5) (xs ys : List (Move m 5))
    (P Q : Fin 5) (f g : Fin m) : Prop where
  ne : P ≠ Q
  right : LegalPath c ys
  offR : Avoids Q (word c ys)
  startL : ∀ {i}, Visits xs i → c i ≠ P
  cover : ∀ i, Visits xs i ∨ Visits ys i
  few : count (fun i => Visits xs i ∧ Visits ys i) ≤ t+2
  outerL : Exterior c ys Q f
  outerR : Exterior c xs P g
  firstL : ∀ i, Exterior c ys Q i → f ≤ i
  firstR : ∀ i, Exterior c xs P i → g ≤ i
  order : f < g
  early : ∀ j, j < g → Exterior c ys Q j → c j = c f

theorem OrderedArms.data {f g : Fin m} (h : OrderedArms t c xs ys P Q f g) :
    RightData t c xs ys P Q f g :=
  ⟨h.ne,h.right,h.offR,fun v => h.offL.start v,h.cover,h.sizes.few,
    h.outerL,h.outerR,h.firstL,h.firstR,h.order,h.early⟩

theorem RightData.separate {f g : Fin m} (h : RightData t c xs ys P Q f g) :
    c f ≠ c g := fun e =>
  (barrier _ _ h.order c ys h.right h.outerL.1).1 e.symm
    ((h.cover g).resolve_left h.outerR.1)

end Hanoi.Replay
