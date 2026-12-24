module

public import HanoiReplaySupport

@[expose] public section

/-! Exact rank splitting with a word of simultaneous peg clearances.
An event is either a move or a set of pegs observed empty. The emitted
word remembers the old observations and the two endpoints of each move. -/
namespace Hanoi.Replay.Gates
open Essential

abbrev Mask (p : Nat) := Fin p → Prop
abbrev Request (p : Nat) := List (Mask p)
variable {n m p : Nat}

def ends (x y : Fin p) : Mask p := fun z => z = x ∨ z = y

inductive Reads : Board n p → List (Move n p) → Request p → Request p → Prop
  | done (c) : Reads c [] [] []
  | move {c xs W U i b} (leg : Legal c (i,b)) (rest : Reads (place c i b) xs W U) :
      Reads c ((i,b)::xs) W (ends (c i) b :: U)
  | see {c xs W U} {A : Mask p} (free : ∀ i, ¬ A (c i)) (rest : Reads c xs W U) :
      Reads c xs (A::W) (A::U)

variable {c : Board n p} {d : Board m p} {xs : List (Move n p)}
    {ys : List (Move m p)} {U V W : Request p}

theorem Reads.legal (h : Reads c xs W U) : LegalPath c xs := by
  induction h with
  | done => trivial
  | move leg _ ih => exact ⟨leg,ih⟩
  | see _ _ ih => exact ih

theorem Reads.length (h : Reads c xs W U) : U.length = W.length + xs.length := by
  induction h <;> simp only [List.length_nil, List.length_cons] <;> omega

theorem no_requests (c : Board n p) (xs : List (Move n p)) :
    (∃ U, Reads c xs [] U) ↔ LegalPath c xs := by
  constructor
  · rintro ⟨_,h⟩
    exact h.legal
  · intro h
    induction xs generalizing c with
    | nil => exact ⟨_,.done c⟩
    | cons a xs ih =>
      obtain ⟨i,b⟩ := a
      obtain ⟨_,tail⟩ := ih _ h.2
      exact ⟨_,.move h.1 tail⟩

def Joined (xs : List (Move n p)) (ys : List (Move m p))
    (zs : List (Move (n+m) p)) : Prop :=
  zs.length = xs.length + ys.length ∧
  (∀ i : Fin n, Visits zs (i.castAdd m) ↔ Visits xs i) ∧
  (∀ i : Fin m, Visits zs (Fin.natAdd n i) ↔ Visits ys i)

variable {zs : List (Move (n+m) p)}

theorem Joined.left (j : Joined xs ys zs) (i : Fin n) (b : Fin p) :
    Joined ((i,b)::xs) ys ((i.castAdd m,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.succ_add],?_,?_⟩
  · intro t
    rw [visits_cons,visits_cons,l]
    simp [Fin.ext_iff]
  · intro t
    rw [visits_cons,r]
    simp [Fin.ext_iff]; omega

theorem Joined.right (j : Joined xs ys zs) (i : Fin m) (b : Fin p) :
    Joined xs ((i,b)::ys) ((Fin.natAdd n i,b)::zs) := by
  obtain ⟨len,l,r⟩ := j
  refine ⟨by simp [len,Nat.add_assoc],?_,?_⟩
  · intro t
    rw [visits_cons,l]
    simp [Fin.ext_iff]; omega
  · intro t
    rw [visits_cons,visits_cons,r]
    simp [Fin.ext_iff]

/-- Lower disks read exactly the word emitted by the larger disks. -/
theorem merge (lo : Reads c xs U V) (hi : Reads d ys W U) :
    ∃ zs, Reads (stack c d) zs W V ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction lo generalizing d ys W with
  | done c =>
    cases hi
    exact ⟨[],.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | @move c xs W U i b leg _ ih =>
    obtain ⟨z,zok,j,final⟩ := ih hi
    refine ⟨(i.castAdd m,b)::z,?_,j.left i b,?_⟩
    · rw [← stack_left c d i]
      exact .move ((legal_left ..).mpr leg) (by rw [place_left]; exact zok)
    · simpa only [run,place_left] using final
  | @see c xs W U A free _ ih =>
    cases hi with
    | @move d ys R _ i b leg tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨(Fin.natAdd n i,b)::z,?_,j.right i b,?_⟩
      · rw [← stack_right c d i]
        apply Reads.move
        · exact (legal_right ..).mpr ⟨leg,fun a => by simpa [ends] using free a⟩
        · rw [place_right]
          exact zok
      · simpa only [run,place_right] using final
    | see clear tail =>
      obtain ⟨z,zok,j,final⟩ := ih tail
      refine ⟨z,.see ?_ zok,j,final⟩
      intro i
      induction i using Fin.addCases with
      | left i => simpa using free i
      | right i => simpa using clear i

/-- The converse retains both observed words and both endpoint boards. -/
theorem splitAt (h : Reads (stack c d) zs W V) :
    ∃ xs ys U, Reads c xs U V ∧ Reads d ys W U ∧ Joined xs ys zs ∧
      run (stack c d) zs = stack (run c xs) (run d ys) := by
  induction V generalizing c d zs W with
  | nil =>
    cases h
    exact ⟨[],[],[],.done _,.done _,⟨rfl,by simp [Visits],by simp [Visits]⟩,rfl⟩
  | cons A V ih =>
    cases h with
    | @move _ z R _ i b leg tail =>
      induction i using Fin.addCases with
      | left i =>
        rw [place_left] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        refine ⟨(i,b)::x,y,T,?_,hy,j.left i b,?_⟩
        · rw [stack_left]
          exact .move ((legal_left ..).mp leg) hx
        · simpa only [run,place_left] using final
      | right i =>
        rw [place_right] at tail
        obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
        obtain ⟨legal,clear⟩ := (legal_right ..).mp leg
        refine ⟨x,(i,b)::y,ends (d i) b::T,?_,.move legal hy,j.right i b,?_⟩
        · rw [stack_right]
          exact .see (fun a => by simpa [ends] using clear a) hx
        · simpa only [run,place_right] using final
    | see free tail =>
      obtain ⟨x,y,T,hx,hy,j,final⟩ := ih tail
      exact ⟨x,y,A::T,.see (fun i => by simpa using free (i.castAdd m)) hx,
        .see (fun i => by simpa using free (Fin.natAdd n i)) hy,j,final⟩

def Emits (r : Nat) (W U : Request p) (cost : Nat) : Prop :=
  ∃ (c : Board r p) (xs : List (Move r p)), Reads c xs W U ∧ (∀ i, Visits xs i) ∧ xs.length = cost

def Feasible (r : Nat) (W : Request p) (cost : Nat) : Prop :=
  ∃ U, Emits r W U cost

/-- Exact convolution, also when either component is empty. -/
theorem convolution (n m : Nat) (W : Request p) (t : Nat) :
    Feasible (n+m) W t ↔
    ∃ U a b, Feasible n U a ∧ Emits m W U b ∧ a+b=t := by
  constructor
  · rintro ⟨V,c,z,h,all,rfl⟩
    rw [← stack_lower_upper (r:=n) (m:=m) c] at h
    obtain ⟨x,y,U,hx,hy,⟨len,l,r⟩,_⟩ := splitAt h
    exact ⟨U,x.length,y.length,⟨V,_,x,hx,fun i => (l i).mp (all _),rfl⟩,
      ⟨_,y,hy,fun i => (r i).mp (all _),rfl⟩,len.symm⟩
  · rintro ⟨U,a,b,⟨V,c,x,hx,vx,rfl⟩,⟨d,y,hy,vy,rfl⟩,rfl⟩
    obtain ⟨z,hz,⟨len,l,r⟩,_⟩ := merge hx hy
    refine ⟨V,_,z,hz,?_,len⟩
    intro i
    induction i using Fin.addCases with
    | left i => exact (l i).mpr (vx i)
    | right i => exact (r i).mpr (vy i)

/-- A bound on the savings after a fixed observation word. -/
def Bound (μ : Nat) (W : Request p) (k : Nat) : Prop :=
  ∀ n a, Feasible n W a → μ*n ≤ a+k

/-- A single transition inserts just one larger disk. -/
def Price (μ : Nat) (P : Request p → Nat) : Prop :=
  ∀ W U b, Emits 1 W U b → μ + P U ≤ b + P W

theorem Price.bound {μ : Nat} {P : Request p → Nat} (h : Price μ P) (W : Request p) :
    Bound μ W (P W) := by
  intro r t f
  induction r generalizing W t with
  | zero => simp
  | succ n ih =>
    obtain ⟨U,a,b,lo,hi,rfl⟩ := (convolution n 1 W t).mp f
    have small := ih U a lo
    have big := h W U b hi
    rw [Nat.mul_succ]
    omega

theorem empty_feasible (W : Request p) : Feasible 0 W 0 := by
  let c : Board 0 p := fun i => Fin.elim0 i
  have h : Reads c [] W W := by
    induction W with
    | nil => exact .done _
    | cons A W ih => exact .see (fun i => Fin.elim0 i) ih
  exact ⟨_,c,[],h,fun i => Fin.elim0 i,rfl⟩

/-- Every global line admits a pointwise least certificate. -/
theorem least_price {μ K : Nat} (s : Support p μ K) :
    ∃ P : Request p → Nat, Price μ P ∧ P [] ≤ K ∧
      ∀ W k, Bound μ W k → P W ≤ k := by
  have exists_min (W : Request p) : ∃ k, Bound μ W k ∧ ∀ r, Bound μ W r → k ≤ r := by
    apply Hanoi.least_witness
    refine ⟨K,?_⟩
    rintro r a ⟨_,c,x,h,v,rfl⟩
    exact s c x h.legal v
  let P := fun W => Classical.choose (exists_min W)
  have spec (W : Request p) : Bound μ W (P W) ∧ ∀ k, Bound μ W k → P W ≤ k :=
    Classical.choose_spec (exists_min W)
  refine ⟨P,?_,(spec []).2 K ?_,fun W => (spec W).2⟩
  · intro W U b hi
    have add (n a : Nat) (lo : Feasible n U a) : μ*(n+1) ≤ a+b+P W :=
      (spec W).1 _ _ ((convolution n 1 W (a+b)).mpr ⟨U,a,b,lo,hi,rfl⟩)
    have nonneg := add 0 0 (empty_feasible U)
    simp only [Nat.zero_add,Nat.mul_one] at nonneg
    have cap : Bound μ U (b+P W-μ) := by
      intro n a lo
      have h := add n a lo
      rw [Nat.mul_succ] at h
      omega
    have := (spec U).2 _ cap
    omega
  · rintro r a ⟨_,c,x,h,v,rfl⟩
    exact s c x h.legal v

theorem support_iff (p μ K : Nat) :
    Support p μ K ↔ ∃ P : Request p → Nat, Price μ P ∧ P [] ≤ K := by
  constructor
  · intro s
    obtain ⟨P,h,k,_⟩ := least_price s
    exact ⟨P,h,k⟩
  · rintro ⟨P,h,k⟩ n c x leg all
    obtain ⟨U,read⟩ := (no_requests c x).mpr leg
    exact Nat.le_trans (h.bound [] n _ ⟨U,c,x,read,all,rfl⟩) (Nat.add_le_add_left k _)

namespace Example

/-- A four-peg word, embedded on any four distinct pegs. -/
def before (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends c d, ends a d, ends a c, ends b c,
   ends b d, ends c d, ends b c, ends a b, ends a d]

def after (a b c d : Fin p) : Request p :=
  [ends a b, ends b c, ends d b, ends c d, ends a d, ends a c,
   ends b a, ends b c, ends b d, ends c d, ends b c, ends a c, ends a b, ends a d]

theorem insert_three (a b c d : Fin p) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Emits 1 (before a b c d) (after a b c d) 3 := by
  have single (i : Fin 1) : i = 0 := by omega
  refine ⟨fun _ => d, [(0,b),(0,a),(0,c)],?_,?_,rfl⟩
  · unfold before after
    repeat' first | apply Reads.see | apply Reads.move | apply Reads.done
    all_goals simp [Legal,ends,place,single,ab,ac,ad,bc,bd,cd,
      Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]
  · intro i
    exact ⟨(0,b),by simp,(single i).symm⟩

theorem price_gap (a b c d : Fin p) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {P : Request p → Nat} (h : Price 4 P) :
    P (after a b c d) + 1 ≤ P (before a b c d) := by
  have := h _ _ _ (insert_three a b c d ab ac ad bc bd cd)
  omega

end Example

end Hanoi.Replay.Gates
