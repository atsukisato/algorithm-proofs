module
public import Hanoi.FourStructureSpots

/-! An outside rank above the cap could be erased without changing
the lower bound. Two differently labelled observations ensure that every
outside rank actually moved, so erasing such a rank is impossible. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu FrameLevels IntervalBound

variable {n : Nat} {Y u D : Fin 4} {c : Board n 4} {xs : List (Move n 4)}

private def skipRank (b : Fin n) (i : Fin (n-1)) : Fin n :=
  ⟨if i.val < b.val then i.val else i.val+1,by split <;> omega⟩

private theorem skipRank_pile {b : Fin n} {l : Nat} (high : tri l ≤ b.val) (off : c b ≠ Y) :
    pile l (c ∘ skipRank b) Y (n-1) = pile l c Y n := by
  have front : pile l (c ∘ skipRank b) Y b.val = pile l c Y b.val := by
    apply sum_congr
    intro i hi
    have hn : i<n := by omega
    have hs : i<n-1 := by omega
    simp [pegTerm,hn,hs,skipRank,hi]
  have tail : ∀ j, b.val ≤ j → j < n →
      pile l (c ∘ skipRank b) Y j = pile l c Y (j+1) := by
    intro j le jn
    induction le with
    | refl => rw [pile_succ,ite_eq_right off,Nat.add_zero,front]
    | @step j le ih =>
      let i : Fin (n-1) := ⟨j,by omega⟩
      let r : Fin n := ⟨j+1,jn⟩
      have eq : skipRank b i = r := by
        simp [skipRank,i,r,show b.val ≤ j from le]
      change pile l (c ∘ skipRank b) Y (i.val+1) = pile l c Y (r.val+1)
      rw [pile_succ,pile_succ,Function.comp_apply,eq]
      rw [cap_weight l (show tri l ≤ i.val from Nat.le_trans high le),
          cap_weight l (show tri l ≤ r.val from Nat.le_trans high (Nat.le_succ_of_le le))]
      exact congrArg (fun x => x + if c r=Y then 2^l else 0) (ih (by omega))
  simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using tail (n-1) (by omega) (by omega)

private theorem outside_moved {ls : List (Fin 4)}
    (spots : Spots Y c xs ls) (sep : Separated Y ls) (many : 2 ≤ ls.length)
    (b : Fin n) (off : run c xs b ≠ Y) : Essential.Visits xs b := by
  apply Classical.byContradiction
  intro no
  have fixed : ∀ m ∈ xs, m.1 ≠ b := fun m hm e => no ⟨m,hm,e⟩
  have last := run_stationary c b xs fixed
  obtain ⟨A,B,ws,e⟩ : ∃ A B ws, ls=A::B::ws := by
    cases ls with
    | nil => simp at many
    | cons a ls =>
      cases ls with
      | nil => simp at many
      | cons b ls => exact ⟨a,b,ls,rfl⟩
  subst ls
  have diff := sep.2.1 B ws rfl
  obtain ⟨us,vs,e,a,t⟩ := spots.take
  obtain ⟨rs,ss,g,d,_⟩ := t.take
  have pre := run_stationary c b us
    (fun m hm => fixed m (by rw [e]; exact List.mem_append_left _ hm))
  have mid := run_stationary (run c us) b rs
    (fun m hm => fixed m (by rw [e,g]; exact List.mem_append_right _ (List.mem_append_left _ hm)))
  have neq : run c us b ≠ Y := fun eq => off (last.trans (pre.symm.trans eq))
  have same := (a b).resolve_left neq
  have same' := (d b).resolve_left (fun e => neq (mid.symm.trans e))
  exact diff (same.symm.trans (mid.symm.trans same'))

private theorem low_of_price {l : Nat} (uy : u ≠ Y) (leg : LegalPath c xs)
    (free : ∀ i, c i ≠ u ∧ c i ≠ Y) (price : xs.length+penalty l ≤ pile l (run c xs) Y n)
    (b : Fin n) (off : run c xs b ≠ Y) (moved : Essential.Visits xs b) :
    b.val < tri l := by
  apply Nat.lt_of_not_ge
  intro high
  have ord (i j : Fin (n-1)) (lt : i<j) : skipRank b i < skipRank b j := by
    unfold skipRank; simp only [Fin.lt_def]; split <;> split <;> omega
  have sel (i : Fin (n-1)) : decide (skipRank b i ≠ b) = true := by
    apply decide_eq_true; unfold skipRank; split <;> intro eq <;> have h := congrArg Fin.val eq <;>
      simp only at h <;> omega
  have inv : Throughout (fun _ => True) c xs :=
    throughout_of_prefixes _ _ (fun _ _ _ => trivial)
  obtain ⟨us,ok,stop,len,_⟩ := project_selected_throughout (skipRank b) ord
    (fun i => decide (i ≠ b)) sel _ _ leg (fun _ => True) inv
  obtain ⟨back,lb,eb,nb⟩ := path_backwards _ _ ok
  have cost := bousch_distance _ l _ _ Y u lb uy.symm
    (fun i => by rw [eb]; exact (free (skipRank b i)).symm)
  rw [stop,skipRank_pile high off,nb] at cost
  obtain ⟨m,hm,r⟩ := moved
  obtain ⟨as,bs,e⟩ := List.mem_iff_append.mp hm
  have short : xs.countP (fun m => decide (m.1 ≠ b)) < xs.length := by
    have := List.countP_le_length (p := fun m : Move n 4 => decide (m.1 ≠ b)) (l := as)
    have := List.countP_le_length (p := fun m : Move n 4 => decide (m.1 ≠ b)) (l := bs)
    rw [e,List.countP_append,List.countP_cons,List.length_append,List.length_cons,r]
    simp only [ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false] at *; omega
  omega

private theorem raw_below {i l : Nat} (lt : i < tri l) : weight l i = raw i := by
  obtain ⟨v,e,rfl,fit,_⟩ := coordinates i
  have low : v ≤ l := by
    apply Nat.le_of_not_gt
    intro h
    have := tri_mono (Nat.le_of_lt h)
    omega
  rw [weight_at _ _ _ fit,raw_level _ _ fit,Nat.min_eq_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) low)]

theorem tight_of_price {ls : List (Fin 4)} (uy : u ≠ Y)
    (leg : LegalPath c xs) (free : ∀ i, c i ≠ u ∧ c i ≠ Y)
    (spots : Spots Y c xs ls) (sep : Separated Y ls) (many : 2 ≤ ls.length)
    (price : xs.length+penalty (active n) ≤ pile (active n) (run c xs) Y n) :
    Tight Y c xs := by
  let l := active n
  let v := run c xs
  have exactMass : ∀ k, k ≤ n → pile l v Y k + missing v Y k = rankSum (weight l) k := by
    intro k kn
    induction k with
    | zero => rfl
    | succ k ih =>
      let b : Fin n := ⟨k,by omega⟩
      change pile l v Y (b.val+1) + missing v Y (b.val+1) =
        rankSum (weight l) b.val + weight l b.val
      rw [pile_succ,missing_succ]
      have before : pile l v Y b.val + missing v Y b.val = rankSum (weight l) b.val :=
        ih (by omega)
      by_cases e : v b=Y
      · rw [ite_eq_left e,ite_eq_left e]; omega
      · have low : b.val < tri l := low_of_price uy leg free price b e
          (outside_moved spots sep many b e)
        rw [ite_eq_right e,ite_eq_right e,raw_below low]; omega
  have a := exactMass n (Nat.le_refl _)
  unfold v l at a
  have := half_mass n
  have := deficit uy free leg
  exact ⟨leg,⟨u,uy,free⟩,by omega⟩

end Hanoi.FourStructure
end
