module

public import HanoiAllPegWitness

@[expose] public section

/-! Project one disk out of a word of peg pairs. The transparent steps are the
remaining word. Walk can be cut either before or after projection. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}

def Free (x : Fin p) (A : Request p) := ∀ M ∈ A, ¬ M x

theorem Free.append (h : Free x A) (g : Free x B) : Free x (A++B) := by
  intro M m
  exact (List.mem_append.mp m).elim (h M) (g M)

inductive Walk : Fin p → Request p → Request p → Fin p → Prop
  | nil (x : Fin p) : Walk x [] [] x
  | see {x y : Fin p} {A B : Request p} {M : Mask p} (clear : ¬ M x) (rest : Walk x A B y) :
      Walk x (M::A) (M::B) y
  | go {x z y : Fin p} {A B : Request p} (ne : x ≠ z) (rest : Walk z A B y) :
      Walk x (ends x z::A) B y

namespace Walk

theorem append (h : Walk x A B y) (g : Walk y U V z) :
    Walk x (A++U) (B++V) z := by
  induction h with
  | nil => exact g
  | see ok _ ih => exact .see ok (ih g)
  | go ne _ ih => exact .go ne (ih g)

theorem rev (h : Walk x A B y) : Walk y A.reverse B.reverse x := by
  induction h with
  | nil => exact .nil _
  | see ok _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.see ok (.nil _))
  | @go a b _ _ _ ne _ ih =>
    have eq : ends a b = ends b a := by funext i; simp [ends,or_comm]
    rw [List.reverse_cons,eq]
    simpa using ih.append (.go ne.symm (.nil _))

theorem sub (h : Walk x A B y) : B.Sublist A := by
  induction h with
  | nil => exact .refl _
  | see _ _ ih => exact ih.cons₂ _
  | go _ _ ih => exact ih.cons _

theorem size (h : Walk x A B y) : B.length ≤ A.length := h.sub.length_le

theorem fixed (h : Walk x A B y) (eq : B.length = A.length) :
    x = y ∧ B = A ∧ Free x A := by
  induction h with
  | nil => exact ⟨rfl,rfl,by simp [Free]⟩
  | see ok _ ih =>
    obtain ⟨rfl,rfl,f⟩ := ih (by simpa using eq)
    exact ⟨rfl,rfl,by simpa [Free] using And.intro ok f⟩
  | go _ h _ =>
    have := h.size
    simp only [List.length_cons] at eq
    omega

theorem untouched (h : Walk x A B y) (free : Free x A) : x = y ∧ B = A := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | see _ _ ih =>
    obtain ⟨rfl,rfl⟩ := ih (fun M hm => free M (List.mem_cons_of_mem _ hm))
    exact ⟨rfl,rfl⟩
  | go _ _ _ => exact False.elim (free _ List.mem_cons_self (.inl rfl))

theorem cut (h : Walk x (A++B) U y) :
    ∃ z X Y, U = X++Y ∧ Walk x A X z ∧ Walk z B Y y := by
  induction A generalizing x U with
  | nil => exact ⟨_,[],_,rfl,.nil _,h⟩
  | cons m A ih =>
    rw [List.cons_append] at h
    cases h with
    | see ok g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,m::X,Y,rfl,.see ok l,r⟩
    | go ne g =>
      obtain ⟨z,X,Y,rfl,l,r⟩ := ih g
      exact ⟨z,X,Y,rfl,.go ne l,r⟩

theorem first (h : Walk x A B y) (lt : B.length < A.length) :
    ∃ P z Q V, A = P ++ ends x z :: Q ∧ B = P ++ V ∧ Free x P ∧ x ≠ z ∧ Walk z Q V y := by
  induction h with
  | nil => simp at lt
  | @see _ _ _ _ m ok _ ih =>
    obtain ⟨P,z,Q,V,rfl,rfl,f,n,g⟩ := ih (by simpa using lt)
    refine ⟨m::P,z,Q,V,rfl,rfl,?_,n,g⟩
    exact (List.forall_mem_cons.mpr ⟨ok,f⟩)
  | go ne h _ => exact ⟨[],_,_,_,rfl,rfl,by simp [Free],ne,h⟩

theorem idle (f : Free x A) : Walk x A A x := by
  induction A with
  | nil => exact .nil _
  | cons m A ih =>
    exact .see (f _ List.mem_cons_self)
      (ih fun M hm => f _ (List.mem_cons_of_mem _ hm))

/-- A surviving letter is observed, with the same disk location on both sides. -/
theorem kept (h : Walk x W (P++M::Q) y) :
    ∃ a A B, W = A++M::B ∧ Walk x A P a ∧ ¬ M a ∧ Walk a B Q y := by
  generalize eq : P++M::Q = Z at h
  induction h generalizing P with
  | nil => simp at eq
  | @see _ _ _ _ m ok g ih =>
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨_,[],_,rfl,.nil _,ok,g⟩
    | cons p ps =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨rfl,ep⟩ := eq
      obtain ⟨a,A,B,rfl,l,f,r⟩ := ih ep
      exact ⟨a,p::A,B,rfl,.see ok l,f,r⟩
  | @go x z _ _ _ ne _ ih =>
    obtain ⟨a,A,B,rfl,l,f,r⟩ := ih eq
    exact ⟨a,ends x z::A,B,rfl,.go ne l,f,r⟩

theorem read (h : Walk x A B y) :
    ∃ xs : List (Move 1 p), Reads (fun _ => x) xs B A ∧ run (fun _ => x) xs = (fun _ => y) ∧
      A.length = B.length + xs.length := by
  induction h with
  | nil => exact ⟨[],.done _,rfl,rfl⟩
  | see ok _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    exact ⟨xs,.see (fun _ => ok) h,e,by simp [l,Nat.succ_add]⟩
  | @go a z y A B ne _ ih =>
    obtain ⟨xs,h,e,l⟩ := ih
    have put : place (fun _ : Fin 1 => a) 0 z = (fun _ => z) := by
      funext i; simp [place,show i=0 by omega]
    refine ⟨(0,z)::xs,.move ⟨ne,fun i lt => by omega⟩ (by rwa [put]),?_,?_⟩
    · simpa only [run,put] using e
    · simp [l,Nat.add_assoc]

/-- Project the smallest disk, preserving the actual pairs used by larger disks. -/
theorem of_reads {c : Board 1 p} {xs : List (Move 1 p)}
    (rd : Reads c xs B A) : Walk (c 0) A B (run c xs 0) := by
  induction rd with
  | done => exact .nil _
  | see f _ ih => exact .see (f _) ih
  | @move c xs W U i b leg _ ih =>
    have h : i = 0 := by omega
    subst i
    rw [show place c 0 b 0 = b by simp [place]] at ih
    exact .go leg.1 ih

theorem collect (h : Walk x A B y) (lt : B.length < A.length)
    (start : ¬ D x) (bound : Limit t D A b) :
    Limit t D B (b - ((2^t : Nat) : Int) + (A.length : Int) - B.length) := by
  obtain ⟨xs,rd,_,len⟩ := h.read
  have all : ∀ i, Visits xs i := by
    cases xs with
    | nil => simp at len; omega
    | cons m xs => exact fun i => ⟨_,List.mem_cons_self,by omega⟩
  have pay := split_limit bound rd (.refl _) (fun _ => start) all
  rw [Nat.mul_one] at pay
  rw [show b - ((2^t : Nat) : Int) + (A.length : Int) - B.length =
    b - ((2^t : Nat) : Int) + xs.length by omega]
  exact pay

end Walk
end Hanoi.Replay.AllPegWitness
