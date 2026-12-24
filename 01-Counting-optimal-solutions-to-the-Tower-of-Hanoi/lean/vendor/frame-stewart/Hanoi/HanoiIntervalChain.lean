module

public import HanoiIntervalBag

@[expose] public section

/-! A chain is assembled at shared interfaces. A failing local deletion
reduces the rank in any enclosing closed chain. End caps model empty contexts. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}

@[simp] theorem link_blank : link t (blank (p:=p)) = 0 := by simp [link,cap]

inductive Chain (t : Nat) : Mask p → Mask p → Request p → Nat → Int → Prop
  | single {L R S : Mask p} {W : Request p} {u : Int} (b : Bag t L R S W u) :
      Chain t L R W (rankOf S) (costOf t S u)
  | glue {L D R : Mask p} {A B : Request p} {i j : Nat} {c d : Int}
      (l : Chain t L D A i c) (r : Chain t D R B j d) :
      Chain t L R (A++B) (i+j) (c+d-link t D)

theorem Chain.turn (q : Chain t L R W k c) : Chain t R L W.reverse k c := by
  induction q with
  | single b => exact .single b.turn
  | @glue _ _ _ _ _ i j u v _ _ l r =>
    rw [List.reverse_append,Nat.add_comm i j,Int.add_comm u v]
    exact .glue r l

theorem Chain.extendR (q : Chain t L R W k c) (sub : Part E R) (prep : Within R P) :
    Chain t L E (W++P) k c := by
  induction q with
  | single b => exact .single (b.extendR sub prep)
  | glue l _ _ ih =>
    rw [List.append_assoc]
    exact .glue l (ih sub prep)

theorem Chain.empty (q : Chain t L R [] k c) : link t R ≤ c := by
  generalize eq : ([] : Request p) = W at q
  induction q with
  | @single _ _ _ V _ b =>
    subst V
    exact b.empty
  | glue _ _ l r =>
    rw [eq_comm,List.append_eq_nil_iff] at eq
    have := l eq.1.symm
    have := r eq.2.symm
    omega

/-- A surrounding chain can be absent only at the free boundary. -/
def Side (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  Chain t L R W k c ∨ (L=blank ∧ R=blank ∧ W=[] ∧ k=0 ∧ c=0)

theorem Side.turn (q : Side t L R W k c) : Side t R L W.reverse k c := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .inl w.turn
  · exact .inr ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Side.join (q : Side t L D A r₁ c) (r : Chain t D R B r₂ d) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue w r
  · simpa using r

theorem Side.before (q : Side t D R B r₂ d) (l : Chain t L D A r₁ c) :
    Chain t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  rcases q with w|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .glue l w
  · simpa using l

def Reduce (t : Nat) (L R : Mask p) (W : Request p) (k : Nat) (c : Int) : Prop :=
  ∀ {P Q i j l r}, Side t blank L P i l → Side t R blank Q j r →
    ∃ k' b, Chain t blank blank (P++W++Q) k' b ∧
      k' < i+k+j ∧ b ≤ l+c+r-link t L-link t R

theorem Reduce.left (red : Reduce t L D A r₁ c) (b : Chain t D R B r₂ d) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red pre (.inl (post.before b))
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩

theorem Reduce.right (red : Reduce t D R B r₂ d) (a : Chain t L D A r₁ c) :
    Reduce t L R (A++B) (r₁+r₂) (c+d-link t D) := by
  intro P Q i j l r pre post
  obtain ⟨k,u,net,lt,le⟩ := red (.inl (pre.join a)) post
  exact ⟨k,u,by simpa [List.append_assoc] using net,by omega,by omega⟩

theorem full_or_pin (sub : Part L S) : L=S ∨ Pin S L [] := by
  by_cases h : ∀ i, S i → L i
  · exact .inl (by funext i; exact propext ⟨sub i,h i⟩)
  simp only [Classical.not_forall,not_imp] at h
  obtain ⟨i,s,no⟩ := h
  exact .inr ⟨i,s,no,by simp [Free]⟩

/-- Attach an outer half to its left context. With no private peg it is
absorbed into the context instead, with the same inner interface. -/
theorem attach (old : Old t p) (pre : Side t blank L P k c)
    (outside : Part L E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t L A b) :
    ∃ i l, Chain t blank D (P++A) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t L := by
  obtain ⟨x,s,no,f⟩ := privatePeg
  have privatePeg : Pin E D [] := ⟨x,s,no,f⟩
  rcases full_or_pin outside with eq|priv
  · subst L
    have lower : low t E ≤ b := limit_full bound
    rcases pre with net|⟨_,e,_⟩
    · exact ⟨_,_,net.extendR inner inside,by omega,by omega⟩
    · subst E; exact False.elim s
  · have right := limit_here old s inner (W:=A.reverse) (by simpa [Within] using inside)
    have bag : Bag t L D E A (b+low t E) := by
      refine ⟨outside,inner,inside,Zone.start priv privatePeg ⟨b,low t E,bound,right,by omega⟩,?_⟩
      intro _
      have := limit_nil bound
      have h : 0 ≤ low t E := Int.ofNat_nonneg _
      omega
    exact ⟨_,_,pre.join (.single bag),by omega,by unfold costOf; omega⟩

theorem attachRight (old : Old t p) (post : Side t R blank Q k c)
    (outside : Part R E) (inner : Part D E) (privatePeg : Pin E D [])
    (inside : Within E A) (bound : Limit t R A.reverse b) :
    ∃ i l, Chain t D blank (A++Q) i l ∧ i ≤ k+rankOf E ∧
      l ≤ c + (link t E-low t E+b) - link t R := by
  obtain ⟨i,l,net,h,e⟩ := attach old post.turn outside inner privatePeg
    (A:=A.reverse) (by simpa [Within] using inside) bound
  exact ⟨i,l,by simpa using net.turn,h,e⟩

theorem balance (e : num E+1=num S) (f : num D+1=num S)
    (i : num L+1=num E) (t : Nat) (sum : g+h ≤ u+1) :
    rankOf E + rankOf D < rankOf S ∧
    (link t E-low t E+g) + (link t D-low t D+h) - link t L ≤ costOf t S u := by
  have d : num D=num L+1 := by omega
  have s : num S=num L+2 := by omega
  constructor
  · unfold rankOf
    rw [← i,d,s,Nat.pow_succ 3 (num L+1)]
    have := Nat.pow_pos (show 0 < 3 by decide) (n:=num L+1)
    omega
  · unfold costOf link low
    rw [← i,d,s]
    have := second t (num L)
    omega

theorem Divide.reduce (div : Divide t L R S W u) (bag : Bag t L R S W u)
    (old : Old t p) : Reduce t L R W (rankOf S) (costOf t S u) := by
  obtain ⟨x,y,A,B,rfl,sx,nl,sy,nr,ne,fa,fb,l,r,bl,br,sum⟩ := div
  let E := minus S x
  let F := minus S y
  let I := minus E y
  have e : Part L E := fun z h => ⟨bag.left z h,fun eq => nl (eq ▸ h)⟩
  have f : Part R F := fun z h => ⟨bag.right z h,fun eq => nr (eq ▸ h)⟩
  have ie : Part I E := fun _ h => h.1
  have jf : Part I F := fun _ h => ⟨h.1.1,h.2⟩
  have ey : E y := ⟨sy,ne.symm⟩
  have fx : F x := ⟨sx,ne⟩
  have privE : Pin E I [] := ⟨y,ey,fun h => h.2 rfl,by simp [Free]⟩
  have privF : Pin F I [] := ⟨x,fx,fun h => h.1.2 rfl,by simp [Free]⟩
  have iA : Within E A := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_left _ m) _ h,fun eq => fa M m (eq ▸ h)⟩
  have iB : Within F B := by
    intro M m z h
    exact ⟨bag.inside M (List.mem_append_right _ m) _ h,fun eq => fb M m (eq ▸ h)⟩
  intro P Q k j b d pre post
  obtain ⟨r₁,c₁,left,h₁,b₁⟩ := attach old pre e ie privE iA bl
  obtain ⟨r₂,c₂,right,h₂,b₂⟩ := attachRight old post f jf privF iB br
  obtain ⟨rank,pay⟩ := balance (E:=E) (D:=F) (L:=I) (num_sub sx) (num_sub sy)
    (num_sub ey) t sum
  refine ⟨r₁+r₂,c₁+c₂-link t I,?_,?_,?_⟩
  · simpa only [List.append_assoc] using left.glue right
  · omega
  · omega

theorem Pays.join (a : Pays t L D x z A X g) (b : Pays t D R z y B Y h)
    (l : X.length ≤ A.length) (_r : Y.length ≤ B.length) :
    Pays t L R x y (A++B) (X++Y) (g+h) := by
  obtain ⟨p,q,e⟩ := a
  obtain ⟨s,d,f⟩ := b
  refine ⟨by omega,by omega,?_⟩
  simp only [List.length_append]
  intro lt
  by_cases yes : X.length < A.length
  · have := e yes; omega
  · have := f (by omega); omega

theorem Chain.step (net : Chain t L R W k c) (old : Old t p) (walk : Walk x W U y) :
    Reduce t L R W k c ∨
      ∃ b, Chain t L R U k b ∧ Pays t L R x y W U (c-b+W.length-U.length) := by
  induction net generalizing x y U with
  | @single L R S W u bag =>
    by_cases div : Divide t L R S W u
    · exact .inl (div.reduce bag old)
    · obtain ⟨v,newBag,pay⟩ := bag.project walk div
      exact .inr ⟨_,.single newBag,pay⟩
  | @glue L D R A B i j a b left right ihL ihR =>
    obtain ⟨z,X,Y,rfl,l,r⟩ := walk.cut
    rcases ihL l with red|⟨c,nl,pl⟩
    · exact .inl (red.left right)
    rcases ihR r with red|⟨d,nr,pr⟩
    · exact .inl (red.right left)
    refine .inr ⟨_,nl.glue nr,?_⟩
    have e : a+b-link t D-(c+d-link t D) + (A++B).length - (X++Y).length =
        (a-c+A.length-X.length)+(b-d+B.length-Y.length) := by
      simp only [List.length_append]; omega
    rw [e]
    exact pl.join pr l.size r.size

end Hanoi.Replay.AllPegWitness
end
