module

public import HanoiReplayBalance

@[expose] public section

/-! Charging the gathering on the right arm. A missing smallest disk
can be reinserted with at most one move per retained letter and one
final move. -/
namespace Hanoi.Replay
open Essential

variable {n p : Nat} {S B : Fin n → Prop} {P Q I : Fin 5} {c d : Board n 5}
  {xs : List (Move n 5)}


theorem work_append (S : Fin n → Prop) (xs ys : List (Move n p)) :
    work S (xs++ys) = work S xs + work S ys := by
  simp [work]

theorem work_mono {A C : Fin n → Prop} (sub : ∀ i, A i → C i) (ms : List (Move n p)) :
    work A ms ≤ work C ms := by
  classical
  induction ms with
  | nil => exact Nat.le_refl _
  | cons a ms ih =>
    by_cases h : A a.1
    · simpa [work,List.countP_cons,h,sub _ h] using ih
    · by_cases m : C a.1 <;> simp [work,List.countP_cons,h,m] at ih ⊢ <;> omega

structure InitialPart (B S : Fin n → Prop) : Prop where
  sub : ∀ i, B i → S i
  low : ∀ i, B i → ∀ j, S j → ¬B j → i < j

theorem InitialPart.free (init : InitialPart B S) (h : FreeGroup S c P Q) : FreeGroup B c P Q := by
  refine ⟨fun i hB => h.out _ (init.sub i hB),?_⟩
  intro i hi j lt no
  exact h.smaller _ (init.sub i hi) _ lt (fun s => by have := init.low i hi j s no; omega)

def Remainder (S B : Fin n → Prop) (i : Fin n) := S i ∧ ¬B i

theorem shadow_gather (first : InitialPart B S) (target : Outside P Q I)
    (path : LegalPath c xs)
    (avoids : ∀ i, Remainder S B i → ∀ A, AtPeg c xs i A → Outside P Q A)
    (finish : ∀ i, Remainder S B i → run c xs i = I)
    (free : FreeGroup S d P Q) (matchPos : ∀ i, Remainder S B i → d i = c i) :
    ∃ ys, Gather S d P Q I ys ∧ ys.length+1 ≤ 2^(count B)*(work (Remainder S B) xs+1) := by
  classical
  induction xs generalizing c d with
  | nil =>
    obtain ⟨ys,hy,len⟩ := gather_bound (first.free free) target
    refine ⟨ys,⟨hy.legal,fun a ha => ⟨first.sub _ (hy.moves a ha).1,(hy.moves a ha).2⟩,?_⟩,?_⟩
    · intro i hi
      by_cases hb : B i
      · exact hy.finish _ hb
      · rw [hy.fixed hb,matchPos _ ⟨hi,hb⟩]; exact finish _ ⟨hi,hb⟩
    · simpa [work] using! len
  | cons a xs ih =>
    have tail (i) (hi : Remainder S B i) (A) (v : AtPeg (place c a.1 a.2) xs i A) :
        Outside P Q A := avoids i hi _ (AtPeg.suffix (xs := [a]) (c := c) v)
    by_cases keep : Remainder S B a.1
    · have dst := tail _ keep a.2 ⟨[],xs,rfl,by simp [run,place]⟩
      obtain ⟨R,orr,rs,rt⟩ := thirdOutside P Q (c a.1) a.2
      obtain ⟨us,hu,len⟩ := gather_bound (first.free free) orr
      have ok (i) (hi : Remainder S B i) : run d us i = c i :=
        (hu.fixed hi.2).trans (matchPos i hi)
      have step : Legal (run d us) a := by
        rw [Legal,ok _ keep]
        refine ⟨path.1.1,?_⟩
        intro i hi
        by_cases hb : B i
        · rw [hu.finish i hb]; exact ⟨rs,rt⟩
        by_cases hs : S i
        · rw [ok _ ⟨hs,hb⟩]; exact path.1.2 i hi
        have outside := free.smaller _ keep.1 i hi hs
        have src : Outside P Q (c a.1) := matchPos _ keep ▸ free.out _ keep.1
        rw [hu.fixed hb]
        unfold Outside at src dst
        omega
      let pre := us++[a]
      have moves (b) (m : b ∈ pre) : S b.1 ∧ Outside P Q b.2 := by
        rcases List.mem_append.mp m with v | v
        · exact ⟨first.sub _ (hu.moves _ v).1,(hu.moves _ v).2⟩
        · rw [List.mem_singleton.mp v]; exact ⟨keep.1,dst⟩
      have post (i) (hi : Remainder S B i) : run d pre i = place c a.1 a.2 i := by
        simp only [pre,run_append,run,place,ok i hi]
      obtain ⟨ys,hy,pay⟩ := ih path.2 tail finish (free.after moves) post
      refine ⟨pre++ys,⟨(legalPath_append ..).mpr ⟨?_,hy.legal⟩,?_,?_⟩,?_⟩
      · exact (legalPath_append ..).mpr ⟨hu.legal,step,trivial⟩
      · intro b m
        exact (List.mem_append.mp m).elim (moves b) (hy.moves b)
      · rw [run_append]; exact hy.finish
      · simp only [pre,List.length_append,List.length_cons,List.length_nil]
        have add : work (Remainder S B) (a::xs) = work (Remainder S B) xs + 1 := by
          simp [work,List.countP_cons,keep]
        rw [add,Nat.mul_add _ _ 1,Nat.mul_one]
        omega
    · have eq (i) (hi : Remainder S B i) : d i = place c a.1 a.2 i := by
        have ne : i ≠ a.1 := fun e => keep (e ▸ hi)
        simp [place,ne,matchPos i hi]
      have rest := ih path.2 tail finish free eq
      simpa [work,List.countP_cons,keep] using rest

theorem Avoids.stays {c : Board n p} {xs : List (Move n p)} {P : Fin p}
    (off : Avoids P (word c xs)) {i : Fin n} (start : c i ≠ P) : ¬AtPeg c xs i P := by
  rintro ⟨us,vs,rfl,atP⟩
  rw [word_append] at off
  have clear := off.sub (List.sublist_append_left ..)
  clear off
  induction us generalizing c with
  | nil => exact start atP
  | cons a us ih =>
    rw [word] at clear
    apply ih _ atP clear.step.2
    by_cases e : i = a.1
    · simpa [place,e] using clear.step.1.2
    · simpa [place,e] using start

variable {ys us vs : List (Move n 5)} {f g : Fin n} {t H : Nat}

def Qualifies (c : Board n 5) (us : List (Move n 5)) (P I : Fin 5) (i : Fin n) :=
  AtPeg c us i P ∨ run c us i ≠ I

/-- Select up to two additional disks. With one qualifying disk, an
additional smaller disk on I is also eligible. -/
structure Eligible (B S : Fin n → Prop) (c : Board n 5) (us : List (Move n 5))
    (P I : Fin 5) : Prop where
  sub : ∀ i, B i → S i
  size : count B ≤ 2
  good : ∀ i, B i → Qualifies c us P I i ∨
    ∃ j, B j ∧ i < j ∧ Qualifies c us P I j

theorem RightData.gatherCost_bound (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H)
    (first : InitialPart B (Shared xs ys))
    (rest : ∀ i, Remainder (Shared xs ys) B i → ¬ Qualifies c us P (c f) i) :
    H+1 ≤ 2^(count B)*(work (Remainder (Shared xs ys) B) ys+1) := by
  have off := h.offR
  rw [cut,word_append] at off
  have keep := off.sub (List.sublist_append_left ..)
  have legal := h.right
  rw [cut] at legal
  have avoid (i) (hi : Remainder (Shared xs ys) B i) (A) (v : AtPeg c us i A) :
      Outside P Q A := by
    refine ⟨fun eq => rest i hi (.inl (eq ▸ v)),fun eq => ?_⟩
    exact keep.stays (h.offR.start hi.1.2) (eq ▸ v)
  have finish (i) (hi : Remainder (Shared xs ys) B i) : run c us i = c f :=
    Classical.byContradiction (fun ne => rest i hi (.inr ne))
  obtain ⟨zs,hz,pay⟩ := shadow_gather first h.leftOut ((legalPath_append ..).mp legal).1
    avoid finish (h.sharedFree small) (fun _ _ => rfl)
  have bound := cost.2 _ hz
  apply Nat.le_trans (Nat.le_trans (Nat.add_le_add_right bound 1) pay)
  apply Nat.mul_le_mul_left
  have l : work (Remainder (Shared xs ys) B) us ≤ work (Remainder (Shared xs ys) B) ys := by
    generalize Remainder (Shared xs ys) B = C
    rw [cut,work_append]; omega
  omega

theorem GatherCost_bound (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H)
    (first : InitialPart B (Shared xs ys))
    (rest : ∀ i, Remainder (Shared xs ys) B i → ¬ Qualifies c us P (c f) i) :
    H+1 ≤ 2^(count B)*(work (Remainder (Shared xs ys) B) ys+1) :=
  h.data.gatherCost_bound small cut cost first rest

theorem count_none (n : Nat) : count (fun _ : Fin n => False) = 0 := by
  have e : ranks (fun _ : Fin n => False) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp
  rw [count,e]; rfl

theorem count_two {i j : Fin n} (ne : i ≠ j) :
    count (fun d => d = i ∨ d = j) = 2 := by
  rw [count_add (A := fun d => d = i) (B := fun d => d = j)
    (fun _ a b => ne (a.symm.trans b)),count_one,count_one]

/-- At any observation the gathering bill is covered by at most two
additional disks and the moves of the remaining shared disks. -/
theorem RightData.recover (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys := by
  let S := Shared xs ys
  let C := Qualifies c us P (c f)
  have cap : H < 2^(t+1)*2 := by
    rw [← Nat.pow_succ]
    exact Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  by_cases ex : ∃ i, S i ∧ C i
  · obtain ⟨i,si,ci⟩ := ex
    by_cases second : ∃ j, S j ∧ i ≠ j ∧ (C j ∨ j < i)
    · obtain ⟨j,sj,ne,cj⟩ := second
      refine ⟨fun d => d = i ∨ d = j,⟨?_,by rw [count_two ne]; exact Nat.le_refl _,?_⟩,?_⟩
      · rintro d (rfl|rfl)
        · exact si
        · exact sj
      · rintro d (rfl|rfl)
        · exact .inl ci
        · exact cj.elim Or.inl (fun lt => .inr ⟨i,.inl rfl,lt,ci⟩)
      · rw [count_two ne]; omega
    · let B := fun d => d = i
      have first : InitialPart B S := by
        refine ⟨fun d e => (show d=i from e).symm ▸ si,?_⟩
        intro d hd j sj nj
        change d = i at hd
        change j ≠ i at nj
        exact Nat.lt_of_not_ge (fun ge => second ⟨j,sj,nj.symm,.inr (by omega)⟩)
      have rest (j) (hj : Remainder S B j) : ¬ C j :=
        fun q => second ⟨j,hj.1,Ne.symm hj.2,.inl q⟩
      have bound := h.gatherCost_bound small cut cost first rest
      have one : count B = 1 := count_one i
      refine ⟨B,⟨first.sub,by omega,?_⟩,?_⟩
      · intro d eq; change d=i at eq; subst d; exact .inl ci
      · rw [one,Nat.pow_one] at bound
        rw [one,Nat.mul_one]; omega
  · let B := fun _ : Fin n => False
    have first : InitialPart B S :=
      ⟨fun _ e => False.elim e,fun _ e => False.elim e⟩
    have rest (j) (hj : Remainder S B j) : ¬ C j :=
      fun q => ex ⟨j,hj.1,q⟩
    have bound := h.gatherCost_bound small cut cost first rest
    have zero : count B = 0 := count_none n
    refine ⟨B,⟨first.sub,by omega,fun _ e => False.elim e⟩,?_⟩
    rw [zero,Nat.pow_zero,Nat.one_mul] at bound
    omega

theorem recover (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys))) :
    ∃ B, Eligible B (Shared xs ys) c us P (c f) ∧
      H ≤ 2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys :=
  h.data.recover small cut cost short

/-- An estimate with the additional disks and omitted moves is enough
for every gathering cost. -/
theorem repay_of_selected (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f) (cut : ys = us++vs)
    (cost : GatheringCost c xs ys P Q (c f) H) (short : H < 2^(count (Shared xs ys)))
    (price : ∀ B, Eligible B (Shared xs ys) c us P (c f) →
      Repay t (count (fun i => ¬Visits xs i))
        (2^(t+1)*count B + work (Remainder (Shared xs ys) B) ys) (word c ys)) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  obtain ⟨B,ok,bound⟩ := recover h small cut cost short
  exact Score.weaken (price B ok) (by omega)

end Hanoi.Replay
