module
public import Hanoi.MergeChoices
public import Hanoi.MergeVisibility
public import Hanoi.MergeHalf
public import Hanoi.FourStructureTower

/-!
# Counting the pairs of projected transfers

Each half is observed through its initial interval. At intermediate
times no pair of pegs supports the full board. The central tower
distinguishes all choices of split and auxiliary peg.
-/

@[expose] public section
namespace Hanoi.Merge

variable {n b : Nat} {s d y z : Fin 4}

private theorem gap_add (i j : Nat) (x : MarkRow) :
    List.replicate (i+j) x = List.replicate i x ++ List.replicate j x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

private theorem join_gaps (L R : Timeline) {i j t : Nat}
    (hl : L.length ≤ i+1) (hr : R.length ≤ j+1) (ht : FourTable.steps t = i+j+1) :
    (L ++ List.replicate (i+1-L.length) (fun _ => false)) ++
    (R ++ List.replicate (j+1-R.length) (fun _ => false)).reverse = combine t L R := by
  have size : FourTable.steps t + 1 - (L.length+R.length) =
      (i+1-L.length)+(j+1-R.length) := by omega
  simp only [combine,size,List.reverse_append,List.reverse_replicate,
    gap_add,List.append_assoc]

private theorem halfView_bound (cut : Fin n) (s : Fin 4) (xs : List (Move n 4)) :
    (halfView cut s xs).length ≤ xs.length+1 := by
  rw [halfView,view_length]
  apply Nat.succ_le_succ
  let f := fun m : Move n 4 => decide (m.1 < cut)
  have h : xs.takeWhile f ++ xs.dropWhile f = xs := List.takeWhile_append_dropWhile
  have := congrArg List.length h
  rw [List.length_append] at this
  exact Nat.le.intro this

private theorem value {cut : Fin (n+1)} (small : 0 < cut.val) (large : 2 ≤ n+1-cut.val)
    (q : Quad s d y z) (split : Split (n+1) (n+1-cut.val))
    (xs ys : List (Move (n+1) 4)) (l : Half cut s d y z xs) (r : Half cut d s y z ys) :
    combine (n+1) (halfView cut s xs) (halfView cut d ys) = view s (glue d xs ys) := by
  rw [glue_view q l r,visibility l q small large,visibility r (reverse_quad q) small large]
  symm
  apply join_gaps _ _ (halfView_bound ..) (halfView_bound ..)
  rw [FourTable.steps_spec,← (glue_spec q l r split).1.2.2,glue,List.length_append,
    List.length_cons,(retrace_spec _ _ r.1).2.2]
  omega

private theorem list_pairs {cut : Fin (n+1)} (small : 0 < cut.val) (large : 2 ≤ n+1-cut.val)
    (q : Quad s d y z) (split : Split (n+1) (n+1-cut.val)) :
    Lists (assembled (n+1) (n+1-cut.val) s d y z) (Group (n+1) (n+1-cut.val) s d y) (view s) := by
  have L := half_lists cut small s d y z q
  have R := half_lists cut small d s y z (reverse_quad q)
  have prod := L.bind (k:=fun t => (halves cut.val (n+1-cut.val) d s y z).map (combine (n+1) t))
    (Q:=fun _ => Half cut d s y z)
    (g:=fun u v => combine (n+1) (halfView cut s u) (halfView cut d v))
    (fun x _ => R.map (combine (n+1) (halfView cut s x)))
  rw [assembled,Nat.sub_sub_self (Nat.le_of_lt cut.isLt)]
  apply prod.image (fun p => glue d p.1 p.2)
  · intro ms
    constructor
    · rintro ⟨opt,i,_,hi,mid⟩
      have eq : i = cut := by omega
      subst i
      obtain ⟨xs,ys,l,r,e⟩ := unglue q small opt mid
      exact ⟨(xs,ys),⟨l,r⟩,e⟩
    · rintro ⟨⟨xs,ys⟩,⟨l,r⟩,rfl⟩
      obtain ⟨opt,mid⟩ := glue_spec q l r split
      exact ⟨opt,cut,small,rfl,mid⟩
  · rintro ⟨xs,ys⟩ ⟨l,r⟩ ⟨xs',ys'⟩ ⟨l',r'⟩ eq
    obtain ⟨e,f⟩ := glue_inj q l r l' r' eq
    exact Prod.ext e f
  · rintro ⟨xs,ys⟩ ⟨l,r⟩
    exact value small large q split xs ys l r

def EitherPeg (n b : Nat) (s d y z : Fin 4) (ms : List (Move n 4)) : Prop :=
  Group n b s d y ms ∨ Group n b s d z ms

theorem both_lists (hn : 10 ≤ n) (hb : Choice n b) (q : Quad s d y z) :
    Lists (bothPegs n b s d y z) (EitherPeg n b s d y z) (view s) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨lo,hi,h⟩ := choice_data hn hb
    let cut : Fin (n+1) := ⟨n+1-b,by omega⟩
    have eq : n+1-cut.val = b := by simp [cut]; omega
    have other : Quad s d z y := by unfold Quad at *; omega
    have aux {a e : Fin 4} (qq : Quad s d a e) :
        Lists (assembled (n+1) b s d a e) (Group (n+1) b s d a) (view s) := by
      have proof := list_pairs (cut:=cut) hi (by omega) qq (by rwa [eq])
      rwa [eq] at proof
    exact (aux q).append (aux other) (fun _ g f => by
      have := (group_unique g f).2
      unfold Quad at q
      omega)

theorem either_unique {e : Nat} {ms : List (Move n 4)}
    (l : EitherPeg n b s d y z ms) (r : EitherPeg n e s d y z ms) : b = e := by
  rcases l with l|l <;> rcases r with r|r <;> exact (group_unique l r).1

theorem all_lists (hn : 10 ≤ n) (q : Quad s d y z) :
    let k := (FourTable.cell n).1
    Lists (bothPegs n k s d y z ++
      if n = triangle k then [] else bothPegs n (k+1) s d y z)
      (fun ms => ∃ b, Choice n b ∧ EitherPeg n b s d y z ms) (view s) := by
  intro k
  have L := both_lists hn (b:=k) (Or.inl rfl) q
  by_cases eq : n = triangle k
  · rw [ite_eq_left eq,List.append_nil]
    apply L.congr (List.Perm.refl _) _ (fun _ _ => rfl)
    intro ms
    constructor
    · exact fun h => ⟨k,Or.inl rfl,h⟩
    · rintro ⟨b,(rfl|⟨bad,_⟩),hb⟩
      · exact hb
      · exact False.elim (bad eq)
  · rw [ite_eq_right eq]
    have R := both_lists hn (b:=k+1) (Or.inr ⟨eq,rfl⟩) q
    have LR := L.append R (fun _ l r => Nat.ne_of_lt (Nat.lt_succ_self k) (either_unique l r))
    apply LR.congr (List.Perm.refl _) _ (fun _ _ => rfl)
    intro ms
    constructor
    · rintro (h|h)
      · exact ⟨k,Or.inl rfl,h⟩
      · exact ⟨k+1,Or.inr ⟨eq,rfl⟩,h⟩
    · rintro ⟨b,(rfl|⟨_,rfl⟩),hb⟩
      · exact Or.inl hb
      · exact Or.inr hb

theorem group_iff (hn : 10 ≤ n) (q : Quad s d y z)
    (ms : List (Move n 4)) :
    (∃ b, Choice n b ∧ EitherPeg n b s d y z ms) ↔ OptimalTransfer s d ms := by
  constructor
  · rintro ⟨_,_,h|h⟩ <;> exact h.1
  intro opt
  cases n with
  | zero => omega
  | succ n =>
    unfold Quad at q
    have sd : s ≠ d := by omega
    obtain ⟨a,j,sa,da,mid⟩ := FourStructure.central_four hn sd opt
    have split := (optimal_transfer_at_pivot (i:=0) sd sa da opt j mid).1
    have cut : Split (n+1) (n+1-j.succ.val) := by
      rw [Split,Nat.sub_sub_self (Nat.le_of_lt j.succ.isLt)]
      exact split
    refine ⟨_,choice_of_split hn (Nat.sub_le ..) cut,?_⟩
    have g : Group (n+1) (n+1-j.succ.val) s d a ms := ⟨opt,j.succ,by simp,rfl,mid⟩
    have aux : a = y ∨ a = z := by omega
    rcases aux with rfl|rfl
    · exact Or.inl g
    · exact Or.inr g

theorem decomposition : FourDecomposition := by
  intro n hn s d y z h
  let S : Fin 4 := ⟨s,h.1⟩
  let D : Fin 4 := ⟨d,h.2.1⟩
  let Y : Fin 4 := ⟨y,h.2.2.1⟩
  let Z : Fin 4 := ⟨z,h.2.2.2.1⟩
  have Q : Quad S D Y Z := h
  have real := trace_lists (n:=n) (by omega) S D (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
  have params := all_lists (s:=S) (d:=D) (y:=Y) (z:=Z) hn Q
  exact real.perm (params.congr (List.Perm.refl _) (group_iff (s:=S) (d:=D) (y:=Y) (z:=Z) hn Q) (fun _ _ => rfl))

end Hanoi.Merge
end
