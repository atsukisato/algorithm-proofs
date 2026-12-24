module
public import Hanoi.MergeDomain
public import Hanoi.Timing

/-!
# Reassembling two legal half paths

The large disks in each half end on the spare peg, apart from the
largest disk. Its move joins the two halves. The length fixes the
cut in the move list, so reversal recovers both inputs.
-/

@[expose] public section
namespace Hanoi.Merge

variable {n : Nat} {s d y z : Fin 4}

theorem reverse_quad (q : Quad s d y z) : Quad d s y z := by unfold Quad at *; omega

theorem reduced_quad (q : Quad s d y z) :
    omitPeg y s ≠ omitPeg y d ∧ omitPeg y s ≠ omitPeg y z ∧ omitPeg y d ≠ omitPeg y z := by
  unfold Quad at q
  exact ⟨fun e => (show s ≠ d by omega) (omit_inj (by omega) (by omega) e),
    fun e => (show s ≠ z by omega) (omit_inj (by omega) (by omega) e),
    fun e => (show d ≠ z by omega) (omit_inj (by omega) (by omega) e)⟩

theorem reverse_twice {p : Nat} (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) :
    retrace (run c xs) (retrace c xs) = xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨i,t⟩ := a
    rw [run,retrace,Timing.back_append,(retrace_spec _ _ leg.2).2.1,ih _ leg.2]
    simp [retrace,place]

private theorem front_data (q : Quad s d y z) (b : Nat) (hb : 0 < b) :
    2*(front b s d y z).length+1 = frameStewart 3 b ∧
    ∀ i : Fin b, run (fun _ => omitPeg y s) (front b s d y z) i =
      if i.val+1 = b then omitPeg y s else omitPeg y z := by
  obtain ⟨sd,sz,dz⟩ := reduced_quad q
  cases b with
  | zero => omega
  | succ b =>
    obtain ⟨ms,leg,done,len⟩ := (frame_stewart_exact 3 (b+1) (by decide) _ _ sd).1
    have opt : OptimalTransfer (omitPeg y s) (omitPeg y d) ms := ⟨leg,done,len⟩
    have moves := (moves_of_optimal sd sz dz opt).1
    obtain ⟨l,r,rfl,hl,hr⟩ := optimal_three_halves sd sz dz opt
    have same := hl.2.2.trans hr.2.2.symm
    have half : front (b+1) s d y z = l.map extendThree := by
      unfold front
      rw [← moves]
      have mid : (l.map extendThree ++ (Fin.last b,omitPeg y d)::r.map extendThree).length / 2 =
          (l.map extendThree).length := by
        simp only [List.length_append,List.length_cons,List.length_map]; omega
      simp only [mid,List.take_left]
    rw [half]
    constructor
    · simp only [List.length_append,List.length_cons,List.length_map] at len ⊢
      omega
    · have base : withBase (n:=b) (fun _ => omitPeg y s) (omitPeg y s) = fun _ => omitPeg y s := by
        funext i
        exact Fin.lastCases (by simp [withBase]) (fun _ => by simp [withBase]) i
      rw [← base,(lift_three_data ..).1,hl.2.1]
      intro i
      induction i using Fin.lastCases with
      | last => simp [withBase]
      | cast i => simp [withBase,show i.val ≠ b by omega]

def Mid (cut : Fin n) (s y : Fin 4) (ms : List (Move n 4)) : Prop :=
  ∀ j, run (fun _ => s) (ms.take (ms.length / 2)) j = y ↔ j.val < cut.val

def Split (n b : Nat) : Prop :=
  frameStewart 4 n = 2 * frameStewart 4 (n-b) + frameStewart 3 b

theorem approach {b : Fin (n+1)} {xs : List (Move (n+1) 4)}
    (q : Quad s d y z) (h : Half b s d y z xs) :
    2*xs.length + 1 = 2*frameStewart 4 b.val + frameStewart 3 (n+1-b.val) ∧
    ∀ j, run (fun _ => s) xs j = if j.val < b.val then y else
      if j = Fin.last n then s else z := by
  obtain ⟨sz,endZ⟩ := front_data q (n+1-b.val) (by omega)
  have size := projection_partition b y xs
  rw [h.2.2.2,h.2.2.1.2.2] at size
  refine ⟨by omega,?_⟩
  intro j
  by_cases lt : j.val < b.val
  · rw [ite_eq_left lt]
    have parked := (project_below b _ _ h.1).2.symm.trans h.2.2.1.2.1
    exact congrFun parked ⟨j.val,lt⟩
  · rw [ite_eq_right lt]
    have big := (large_projection b y h.1 h.2.1).2
    rw [h.2.2.2] at big
    let i : Fin (n+1-b.val) := ⟨j.val-b.val,by omega⟩
    have peg := (congrFun big.symm i).trans (endZ i)
    have eq : (⟨b.val+i.val,by omega⟩ : Fin (n+1)) = j := Fin.ext (Nat.add_sub_of_le (by omega))
    simp only [largeBoard,eq] at peg
    have off := h.2.1.finish j (by omega)
    have iff : i.val+1 = n+1-b.val ↔ j = Fin.last n := by
      simp [i,Fin.ext_iff]; omega
    simp only [iff] at peg
    unfold Quad at q
    split at peg <;> rename_i branch
    · rw [ite_eq_left branch]; exact omit_inj off (by omega) peg
    · rw [ite_eq_right branch]; exact omit_inj off (by omega) peg

def glue (d : Fin 4) (xs ys : List (Move (n+1) 4)) :=
  xs ++ (Fin.last n,d) :: retrace (fun _ => d) ys

theorem join_middle {b : Fin (n+1)} {xs ys : List (Move (n+1) 4)}
    (q : Quad s d y z) (x : Half b s d y z xs) (w : Half b d s y z ys) :
    Legal (run (fun _ => s) xs) (Fin.last n,d) ∧
    place (run (fun _ => s) xs) (Fin.last n) d = run (fun _ => d) ys := by
  have l := (approach q x).2
  have r := (approach (reverse_quad q) w).2
  have big : ¬(Fin.last n).val < b.val := by simp; omega
  unfold Quad at q
  constructor
  · refine ⟨?_,?_⟩
    · change run (fun _ => s) xs (Fin.last n) ≠ d
      rw [l,ite_eq_right big,ite_eq_left rfl]; omega
    · intro j hj
      change j < Fin.last n at hj
      change run (fun _ => s) xs j ≠ run (fun _ => s) xs (Fin.last n) ∧
        run (fun _ => s) xs j ≠ d
      rw [l,l,ite_eq_right big,ite_eq_left rfl]
      split <;> (try split) <;> omega
  · funext j
    by_cases e : j = Fin.last n
    · subst j; rw [r,ite_eq_right big]; simp [place]
    · simp [place,e,l,r]

theorem glue_spec {b : Fin (n+1)} {xs ys : List (Move (n+1) 4)}
    (q : Quad s d y z) (x : Half b s d y z xs) (w : Half b d s y z ys)
    (split : Split (n+1) (n+1-b.val)) :
    OptimalTransfer s d (glue d xs ys) ∧ Mid b s y (glue d xs ys) := by
  obtain ⟨step,join⟩ := join_middle q x w
  obtain ⟨leg,last,len⟩ := retrace_spec _ _ w.1
  have l := (approach q x).1
  have r := (approach (reverse_quad q) w).1
  unfold Split at split
  rw [Nat.sub_sub_self (Nat.le_of_lt b.isLt)] at split
  have size : (glue d xs ys).length = 2 * xs.length+1 := by
    rw [glue,List.length_append,List.length_cons,len]; omega
  refine ⟨⟨(legalPath_append ..).mpr ⟨x.1,step,by rwa [join]⟩,?_,by omega⟩,?_⟩
  · rw [glue,run_append,run,join,last]
  · intro j
    rw [show (glue d xs ys).length / 2 = xs.length by omega,glue,List.take_left,
      (approach q x).2]
    unfold Quad at q
    split <;> (try split) <;> omega

private theorem half_recover {b : Fin (n+1)} {xs ys : List (Move (n+1) 4)}
    (q : Quad s d y z) (x : Half b s d y z xs) (w : Half b d s y z ys) :
    let ms := glue d xs ys
    ms.take (ms.length / 2) = xs ∧
    retrace (place (run (fun _ => s) xs) (Fin.last n) d) (ms.drop (ms.length/2+1)) = ys := by
  have l := (approach q x).1
  have r := (approach (reverse_quad q) w).1
  have len := (retrace_spec _ _ w.1).2.2
  have size : (glue d xs ys).length / 2 = xs.length := by
    rw [glue,List.length_append,List.length_cons,len]; omega
  dsimp only
  rw [size,glue,List.take_left,(join_middle q x w).2]
  simp [List.drop_append,List.drop_eq_nil_of_le (Nat.le_succ xs.length),reverse_twice _ _ w.1]

theorem glue_inj {b : Fin (n+1)} (q : Quad s d y z) {xs ys xs' ys' : List (Move (n+1) 4)}
    (x : Half b s d y z xs) (w : Half b d s y z ys)
    (x' : Half b s d y z xs') (w' : Half b d s y z ys')
    (e : glue d xs ys = glue d xs' ys') : xs = xs' ∧ ys = ys' := by
  have A := half_recover q x w
  have B := half_recover q x' w'
  rw [e] at A
  have ex := A.1.symm.trans B.1
  subst xs'
  exact ⟨rfl,A.2.symm.trans B.2⟩

end Hanoi.Merge
end
