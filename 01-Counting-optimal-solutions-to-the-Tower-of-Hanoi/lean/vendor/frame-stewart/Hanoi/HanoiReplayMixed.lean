module

public import HanoiReplayFocus

@[expose] public section

/-! Single-arm goal with three pegs available to the high disks and
four pegs available to all disks. The unused fifth peg is retained
so all words still use their original names. -/
namespace Hanoi.Replay
open Essential

variable {m n t r : Nat} {c : Board n 5} {xs ys us vs : List (Move n 5)}
  {P Q I : Fin 5} {B S : Fin n → Prop} {f g : Fin n}

def FirstEvent (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P I : Fin 5) :=
  ∃ us a vs, ys = us++a::vs ∧ r ≤ a.1.val ∧ high r c us = [] ∧
    Eligible B (fun _ => True) c us P I

structure Mixed (c : Board n 5) (ys : List (Move n 5)) (r : Nat)
    (B : Fin n → Prop) (P Q I : Fin 5) : Prop where
  ne : P ≠ Q
  out : Outside P Q I
  legal : LegalPath c ys
  all : ∀ i, Visits ys i
  off : Avoids Q (word c ys)
  locked : Avoids I (high r c ys)
  tower : ∀ i : Fin n, i.val < r → ¬B i → c i = P
  low : ∀ i : Fin n, B i → i.val < r
  extraAway : ∀ i, B i → c i ≠ P
  event : FirstEvent c ys r B P I

def credit (t b : Nat) := min (2^(t+1)*b) (2^(t+2)-1)

def MixedPrice : Prop :=
  ∀ {n r : Nat} {c : Board n 5} {ys : List (Move n 5)} {B : Fin n → Prop} {P Q I : Fin 5},
    Mixed c ys r B P Q I → ∀ t : Nat, Repay t (n-count B) (credit t (count B)) (word c ys)

theorem first_empty (big : r < n) (all : ∀ i, Visits ys i) :
    FirstEvent c ys r (fun _ => False) P I := by
  obtain ⟨us,a,vs,eq,ge,off⟩ := firstHigh r ys ⟨⟨r,big⟩,Nat.le_refl _,all _⟩
  exact ⟨us,a,vs,eq,ge,high_idle _ _ _ off,fun _ _ => trivial,
    by rw [count_none]; omega,fun _ bad => False.elim bad⟩

theorem RightData.onP (h : RightData t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P := by
  apply Classical.byContradiction
  intro ne
  have := h.firstR i ⟨right,ne⟩
  have := h.order
  omega

theorem OrderedArms.onP (h : OrderedArms t c xs ys P Q f g) (i : Fin n)
    (lo : i.val < f.val) (right : ¬ Visits xs i) : c i = P :=
  h.data.onP i lo right

theorem Focus.eligible {zs : List (Move (ranks S).length 5)} {X : Fin n → Prop}
    (u : Focus S (ranks S).get c us zs) (inside : ∀ i, B i → S i)
    (eligible : Eligible B X c us P I) :
    Eligible (B ∘ (ranks S).get) (fun _ => True) (c ∘ (ranks S).get) zs P I := by
  let F := (ranks S).get
  have ord := order_get _ (ranks_sorted S)
  have qual (i) (q : Qualifies c us P I (F i)) : Qualifies (c ∘ F) zs P I i := by
    rcases q with seen | neq
    · exact .inl ((u.obs i P).mp seen)
    · right; rw [u.last]; exact neq
  refine ⟨fun _ _ => trivial,by rw [count_focus inside]; exact eligible.size,?_⟩
  intro i bi
  rcases eligible.good (F i) bi with q | ⟨j,bj,lt,q⟩
  · exact .inl (qual i q)
  · obtain ⟨k,rfl⟩ := (members S _).mp (inside j bj)
    refine .inr ⟨k,bj,?_,qual k q⟩
    have le := ord k i
    unfold F at lt
    by_cases e : i = k
    · subst k; omega
    · omega

/-- Add one shared disk above f and omit every other shared disk. -/
theorem MixedPrice.large_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) := by
  obtain ⟨i,si,fi⟩ := big
  let S := fun j => ¬Visits xs j ∨ j = i
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+1 := by
    change count S = _
    rw [← count_one i]
    exact count_add (fun j miss eq => miss ((show j=i from eq).symm ▸ si.1))
  obtain ⟨zs,z⟩ := focusRanks S h.right
  obtain ⟨r,hr,cut⟩ := rankCut S f.val ⟨i,.inr rfl,by omega⟩
  have all (j) : Visits zs j := by
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact z.hit j (mem.elim (h.cover _).resolve_left (fun eq => eq.symm ▸ si.2))
  have mix : Mixed (c ∘ (ranks S).get) zs r (fun _ => False) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,z.legal,all,h.offR.sub z.letters,
      off.sub (z.upper _ _ (fun j ge => (cut j).mp ge)),?_,fun _ bad => False.elim bad,fun _ bad => False.elim bad,
      first_empty hr all⟩
    intro j lo _
    have lt := Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo))
    have mem : S ((ranks S).get j) := (members _ _).mpr ⟨j,rfl⟩
    exact h.onP _ lt (mem.resolve_right (fun e => by omega))
  have pay := proof mix t
  rw [count_none,Nat.sub_zero,credit,Nat.mul_zero,Nat.zero_min] at pay
  unfold Repay at pay
  have result := pay.mono z.letters
  rw [sz,Nat.mul_add _ _ 1,Nat.mul_one] at result
  exact result.weaken (by omega)

theorem MixedPrice.large (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (big : ∃ i, Shared xs ys i ∧ f < i) :
    Strong t (count (fun i => ¬Visits xs i)) (word c ys) :=
  proof.large_right h.data big

theorem MixedPrice.small_right (proof : MixedPrice) (h : RightData t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) := by
  have fg := h.order
  obtain ⟨us,a,vs,eq,highA,prior⟩ := firstHigh f.val ys
    ⟨g,by omega,(h.cover g).resolve_left h.outerR.1⟩
  obtain ⟨B,eligible,budget⟩ := h.recover small eq cost short
  let S := fun i => ¬Visits xs i ∨ B i
  let F := (ranks S).get
  have inside (i) (hi : B i) : S i := .inr hi
  have extra (i) (hi : B i) : i < f := small i (eligible.sub _ hi)
  have sz : (ranks S).length = count (fun j => ¬Visits xs j)+count B :=
    count_add (fun i miss bi => miss (eligible.sub i bi).1)
  have keep : S a.1 := by
    left
    intro va
    have vy : Visits ys a.1 := by
      rw [eq,visits_append]; exact .inr ⟨a,List.mem_cons_self,rfl⟩
    have := small _ ⟨va,vy⟩
    omega
  obtain ⟨r,_,cut⟩ := rankCut S f.val ⟨_,keep,highA⟩
  have leg := h.right
  rw [eq] at leg
  obtain ⟨ls,b,rs,head,first,full⟩ := focusAt (order_get _ (ranks_sorted S)) (members S) leg keep
  rw [← eq] at full
  have mix : Mixed (c ∘ F) (ls++b::rs) r (B ∘ F) P Q (c f) := by
    have off := locked f (Nat.le_refl _) _ _ h.right h.outerL.1
    refine ⟨h.ne,h.leftOut,full.legal,?_,h.offR.sub full.letters,
      off.sub (full.upper _ _ (fun j ge => (cut j).mp ge)),?_,?_,
      fun j bj => h.startL (eligible.sub (F j) bj).1,?_⟩
    · intro j
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact full.hit j (mem.elim (h.cover _).resolve_left (fun bi => (eligible.sub _ bi).2))
    · intro j lo notB
      have mem : S (F j) := (members S _).mpr ⟨j,rfl⟩
      exact h.onP _ (Nat.lt_of_not_le (mt (cut j).mpr (Nat.not_le_of_lt lo)))
        (mem.resolve_right notB)
    · intro j bj
      have lt := extra _ bj
      exact Nat.lt_of_not_le (fun ge => (Nat.not_le_of_lt lt) ((cut j).mp ge))
    · refine ⟨ls,b,rs,rfl,(cut b.1).mpr (by rwa [head]),?_,first.eligible inside eligible⟩
      have sub := first.upper f.val r (fun j ge => (cut j).mp ge)
      rw [high_idle _ _ _ prior] at sub
      exact List.sublist_nil.mp sub
  have pay := proof mix t
  unfold F at pay
  rw [count_focus inside] at pay
  have size : (ranks S).length - count B = count (fun j => ¬Visits xs j) := by omega
  rw [size] at pay
  have residues : work S ys + work (Remainder (Shared xs ys) B) ys = ys.length := by
    apply work_split
    · intro i hi r
      exact hi.elim (fun no => no r.1.1) r.2
    · intro i vi
      by_cases b : B i
      · exact .inl (.inr b)
      by_cases v : Visits xs i
      · exact .inr ⟨⟨v,vi⟩,b⟩
      · exact .inl (.inl v)
  have cap : H < 2^(t+2) :=
    Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h.few)
  apply Score.sub pay full.letters
  rw [length_word,length_word,full.len,credit]
  omega

theorem MixedPrice.small (proof : MixedPrice) (h : OrderedArms t c xs ys P Q f g)
    (small : ∀ i, Shared xs ys i → i < f)
    (H : Nat) (cost : GatheringCost c xs ys P Q (c f) H)
    (short : H < 2^(count (Shared xs ys))) :
    Repay t (count (fun i => ¬Visits xs i)) H (word c ys) :=
  proof.small_right h.data small H cost short

theorem MixedPrice.rightPrice (proof : MixedPrice) : RightPrice := by
  intro t n c xs ys P Q f g h
  exact ⟨proof.large h,proof.small h⟩

theorem MixedPrice.frame_stewart (proof : MixedPrice) (n : Nat) :
    TowerLowerBound n 5 (frameFive n) ∧
    ∀ a b : Fin 5, Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) :=
  RightPrice.frame_stewart (rightPrice proof) n

end Hanoi.Replay
