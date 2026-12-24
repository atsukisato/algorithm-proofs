module
public import Hanoi.FourStructureMotion

/-! Ordered observations of two-peg configurations. Adjacent labels differ.
The last four observations, when present, include a return to the final
outside peg before the last observation. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu IntervalBound FrameLevels

variable {n : Nat} {Y A B D : Fin 4} {c : Board n 4} {xs ys zs : List (Move n 4)}
  {ls : List (Fin 4)}

inductive Spots (Y : Fin 4) : Board n 4 → List (Move n 4) → List (Fin 4) → Prop
  | nil {c ms} : Spots Y c ms []
  | see {c ms a labels} : Supported c Y a → Spots Y c ms labels → Spots Y c ms (a::labels)
  | go {c i a ms labels} : Spots Y (place c i a) ms labels → Spots Y c ((i,a)::ms) labels

theorem Spots.prepend (xs : List (Move n 4)) (h : Spots Y (run c xs) ys ls) :
    Spots Y c (xs ++ ys) ls := by
  induction xs generalizing c with
  | nil => exact h
  | cons m xs ih =>
    obtain ⟨i,a⟩ := m
    exact .go (ih (c := place c i a) h)

theorem Spots.take (h : Spots Y c xs (A::ls)) :
    ∃ us vs, xs=us++vs ∧ Supported (run c us) Y A ∧ Spots Y (run c us) vs ls := by
  induction xs generalizing c with
  | nil => cases h with | see a b => exact ⟨[],[],rfl,a,b⟩
  | cons m xs ih =>
    cases h with
    | see a b => exact ⟨[],_,rfl,a,b⟩
    | @go _ i a _ _ h =>
      obtain ⟨us,vs,e,s,t⟩ := ih h
      exact ⟨(i,a)::us,vs,by simp [e],s,t⟩

theorem Spots.skip {as : List (Fin 4)} (h : Spots Y c xs (as++ls)) : Spots Y c xs ls := by
  induction as generalizing c xs with
  | nil => exact h
  | cons a as ih =>
    obtain ⟨us,vs,e,_,t⟩ := h.take
    rw [e]
    exact (ih t).prepend us

theorem Spots.project (b : Fin n) (h : Spots Y c xs ls) :
    Spots Y (belowBoard b c) (belowMoves b xs) ls := by
  induction h with
  | nil => exact .nil
  | see supp _ ih => exact .see (fun i => supp (belowIndex b i)) ih
  | @go c i a ms labels _ ih =>
    rw [belowMoves]
    split
    · rename_i lt
      apply Spots.go
      have e : belowBoard b (place c i a) = place (belowBoard b c) ⟨i.val,lt⟩ a := by
        funext j
        simp [belowBoard,place,belowIndex,Fin.ext_iff]
      rw [e] at ih
      exact ih
    · rename_i lt
      rw [below_place_dropped b i lt] at ih
      exact ih

def Separated (Y : Fin 4) : List (Fin 4) → Prop
  | [] => True
  | a::xs => a ≠ Y ∧ (∀ b bs, xs=b::bs → a ≠ b) ∧ Separated Y xs

def Returns (D : Fin 4) (ls : List (Fin 4)) : Prop :=
  ∀ as bs, ls = as ++ bs → 4 ≤ bs.length →
    ∃ cs B ds, bs = cs ++ D::B::ds ∧ D ≠ B

theorem Returns.tail (h : Returns D (A::ls)) : Returns D ls := by
  intro as bs e le
  exact h (A::as) bs (by simp [e]) le

theorem Tight.high_at (b : Fin n) (h : Tight Y c (xs ++ (ys ++ zs)))
    (first : ∀ i, b < i → run c xs i=Y)
    (last : ∀ i, b < i → run c (xs ++ (ys ++ zs)) i=Y) :
    ∀ i, b < i → run c (xs ++ ys) i=Y := by
  have fix := h.pin b first last
  intro i hi
  rw [run_append,run_stationary _ i ys (fun m hm e =>
    fix m (List.mem_append_left _ hm) (e.symm ▸ hi))]
  exact first i hi

private theorem arrival {b : Fin n} (move : c b ≠ D) (stop : run c xs b=D) :
    ∃ us vs, xs=us++(b,D)::vs := by
  induction xs generalizing c with
  | nil => exact False.elim (move stop)
  | cons m xs ih =>
    obtain ⟨i,a⟩ := m
    by_cases eq : place c i a b=D
    · have ib : b=i := by
        apply Classical.byContradiction; intro h; exact move (by simpa [place,h] using eq)
      subst i
      have : a=D := by simpa [place] using eq
      subst a; exact ⟨[],xs,rfl⟩
    · obtain ⟨us,vs,e⟩ := ih eq stop
      exact ⟨(i,a)::us,vs,by simp [e]⟩

/-- A disk already on Y at a mark cannot return to the final outside
peg if that peg is the label of the mark, or the disk has rank below 3. -/
theorem Tight.no_rise (b : Fin n) (h : Tight Y c (xs ++ ys))
    (last : Outside Y (run c (xs ++ ys)) b) (dst : run c (xs ++ ys) b=D)
    (first : ∀ i, b ≤ i → run c xs i=Y)
    (label : Supported (run c xs) Y D ∨ b.val < 3) : False := by
  have dy : D ≠ Y := dst ▸ last.1
  have src : run c xs b ≠ D := by rw [first b (Fin.le_refl _)]; exact dy.symm
  obtain ⟨us,vs,e⟩ := arrival src (by rwa [← run_append] : run (run c xs) ys b=D)
  rw [e] at h last
  have high := h.high_at b (fun i hi => first i (Fin.le_of_lt hi)) last.2
  rw [← List.append_assoc] at h last
  have base := (h.largest_step b high).resolve_right dy
  exact h.rise b last first base label

/-- With no larger disk outside Y, the final outside disk cannot
occur on a peg at a mark and be forced off it by the next mark. -/
theorem Tight.no_fall (b : Fin n) (h : Tight Y c (xs ++ ys))
    (last : Outside Y (run c (xs ++ ys)) b)
    (mark : Supported (run c xs) Y A) (ay : A ≠ Y) (ab : A ≠ B)
    (rest : Spots Y (run c xs) ys (B::ls))
    (first : Outside Y (run c xs) b) : False := by
  obtain ⟨as,bs,split,next,_⟩ := rest.take
  have start := (mark b).resolve_left first.1
  have hit : ∃ m ∈ as, m.1=b := by
    apply Classical.byContradiction
    intro no
    have fixed := (run_stationary (run c xs) b as (fun m hm e => no ⟨m,hm,e⟩)).trans start
    exact (next b).elim (fun i => ay (fixed.symm.trans i)) (fun i => ab (fixed.symm.trans i))
  obtain ⟨us,a,vs,e,idle⟩ := first_disk_move b as hit
  rw [e,List.append_assoc,List.cons_append] at split
  rw [split] at h last
  have high := h.high_at b first.2 last.2
  rw [← List.append_assoc] at h last
  have base : run c (xs ++ us) b=A := by
    rw [run_append,run_stationary _ _ _ idle]; exact start
  have dest := (h.largest_step b high).resolve_left (by rw [base]; exact ay)
  subst a
  exact last.1 (h.fall b mark ay first last.2 base).2.1

theorem Tight.return_block (b : Fin n) (h : Tight Y c (xs ++ ys))
    (last : Outside Y (run c (xs ++ ys)) b) (dst : run c (xs ++ ys) b=D)
    (large : 4 ≤ ls.length) (more : Returns D ls)
    (spots : Spots Y (run c xs) ys ls)
    (high : ∀ i, b < i → run c xs i=Y) : False := by
  obtain ⟨as,B,bs,e,diff⟩ := more [] ls rfl large
  rw [e] at spots
  obtain ⟨us,vs,split,mark,next⟩ := (spots.skip (as := as)).take
  have dy : D ≠ Y := dst ▸ last.1
  rw [split] at h last dst
  have fixed := h.high_at b high last.2
  rw [← List.append_assoc] at h last dst
  rw [← run_append] at mark next
  by_cases e : run c (xs ++ us) b = Y
  · exact h.no_rise b last dst (fun i le => by
      by_cases eq : i=b
      · rwa [eq]
      · exact fixed i (by omega)) (.inl mark)
  · exact h.no_fall b last mark dy diff next ⟨e,fixed⟩

/-- An equality path admits at most ν(n) observations. -/
theorem marks_bound {D : Fin 4} {ls : List (Fin 4)} (h : Tight Y c xs)
    (endPeg : ∃ b, Outside Y (run c xs) b ∧ run c xs b=D)
    (spots : Spots Y c xs ls) (sep : Separated Y ls) (back : Returns D ls) :
    ls.length ≤ active n+1 := by
  induction n using Nat.strongRecOn generalizing ls with
  | ind n ih =>
    apply Nat.le_of_not_lt
    intro tooMany
    obtain ⟨r,last,dst⟩ := endPeg
    obtain ⟨A,B,ls',e⟩ : ∃ A B ls', ls=A::B::ls' := by
      cases ls with
      | nil => simp at tooMany
      | cons a ls =>
        cases ls with
        | nil => simp at tooMany
        | cons b ls => exact ⟨a,b,ls,rfl⟩
    subst ls
    obtain ⟨ay,adj,sep'⟩ := sep
    have ab := adj B ls' rfl
    obtain ⟨as,bs,e,mark,next⟩ := spots.take
    subst xs
    obtain ⟨b,first⟩ := outside_exists _ _ (h.prefix_outside last)
    have rb : r < b := by
      apply Nat.lt_of_not_ge
      intro le
      have high (i) (hi : r < i) : run c as i=Y := first.2 i (by omega)
      by_cases e : run c as r=Y
      · by_cases large : 4 ≤ (A::B::ls').length
        · exact h.return_block r last dst large back (.see mark next) high
        have small := h.cutoff r last.1
        have k : active n+1 ≤ 2 := by omega
        have ht : tri (active n+1) ≤ 3 := tri_mono k
        exact h.no_rise r last dst (fun i hi => by
          by_cases eq : i=r
          · rwa [eq]
          · exact high i (by omega)) (.inr (by omega))
      · exact h.no_fall r last mark ay ab next ⟨e,high⟩
    obtain ⟨us,vs,cut,second,rest⟩ := next.take
    have start := (mark b).resolve_left first.1
    have hit : ∃ m ∈ us, m.1=b := by
      apply Classical.byContradiction
      intro no
      have fixed := (run_stationary (run c as) b us (fun m hm e => no ⟨m,hm,e⟩)).trans start
      exact (second b).elim (fun i => ay (fixed.symm.trans i)) (fun i => ab (fixed.symm.trans i))
    obtain ⟨pre,a,post,e,idle⟩ := first_disk_move b us hit
    rw [e,List.append_assoc,List.cons_append] at cut
    rw [cut] at h last dst
    have high := h.high_at b first.2 (fun i hi => last.2 i (Fin.lt_trans rb hi))
    rw [← List.append_assoc] at h last dst
    have base : run c (as ++ pre) b=A := by
      rw [run_append,run_stationary _ _ _ idle]; exact start
    have dest := (h.largest_step b high).resolve_left (by rw [base]; exact ay)
    subst a
    obtain ⟨head,_,tail,eq⟩ :=
      h.fall b mark ay first (fun i hi => last.2 i (Fin.lt_trans rb hi)) base
    let initial := belowBoard b (run c (as ++ pre))
    have spotTail : Spots Y initial (belowMoves b (post ++ vs)) (B::ls') := by
      have sp : Spots Y (place (run c (as ++ pre)) b Y) (post ++ vs) (B::ls') := by
        rw [e,run_append,run,← run_append] at rest second
        exact (Spots.see second rest).prepend post
      have pr := sp.project b
      rw [below_place_dropped b b (Nat.lt_irrefl _)] at pr
      exact pr
    have tight := ih _ b.isLt tail (by
      rw [eq]
      let j : Fin b.val := ⟨r.val,rb⟩
      refine ⟨j,⟨last.1,?_⟩,dst⟩
      exact fun i hi => last.2 (belowIndex b i) hi) spotTail sep' back.tail
    have limit := head.cutoff b first.1
    have low := (active_bounds (show 0 < b.val by omega)).1
    have dec : active b.val+1 < active n+1 := by
      apply Nat.lt_of_not_ge
      intro ge
      exact Nat.not_le_of_lt limit (Nat.le_trans (tri_mono ge) low)
    simp only [List.length_cons] at tooMany tight
    omega

end Hanoi.FourStructure
end
