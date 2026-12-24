module
public import Hanoi.StructureRepair

/-! Projection of each interval to the outside pegs. Disjoint move
charges are preserved under concatenation, including partial intervals. -/

@[expose] public section
namespace Hanoi.Structure

variable {q n j h x y R R₀ U : Nat}

def big (b : Fin n) : List (Fin n) :=
  List.ofFn (fun i : Fin (n-(b.val+1)) => ⟨b.val+1+i.val,by omega⟩)

theorem big_len (b : Fin n) : (big b).length = n-(b.val+1) := by simp [big]

theorem mem_big {b i : Fin n} : i ∈ big b ↔ b < i := by
  constructor
  · intro mem
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp mem
    rw [← eq]
    change b.val < b.val+1+j.val
    omega
  · intro lt
    exact List.mem_ofFn.mpr ⟨⟨i.val-(b.val+1),by omega⟩,Fin.ext (by simp; omega)⟩

theorem big_sorted (b : Fin n) : (big b).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  simp [big,Fin.lt_def,ij]

theorem big_away {b : Fin n} {Y : Fin (q+2)} {c : Board n (q+2)}
    {ms : List (Move n (q+2))} (h : Throughout (LargerAvoid b Y) c ms) :
    Throughout (OffPeg Y (big b)) c ms :=
  h.mono (fun _ off i mem => off i (mem_big.mp mem))

def Outer (Y : Fin (q+2)) (b : Fin n) (j : Nat)
    (c d : Board n (q+2)) (budget : Nat) : Prop :=
  ∀ a z : Board j (q+1),
    Reach (joinRanks a (onRemaining Y (big b) c)) (joinRanks z (onRemaining Y (big b) d)) budget

variable {Y : Fin (q+2)} {b : Fin n} {c d e : Board n (q+2)}

theorem Outer.trans (left : Outer Y b j c d x) (right : Outer Y b j d e y) :
    Outer Y b j c e (x+y) :=
  fun a z => (left a (fun _ => 0)).trans (right _ z)

theorem Outer.weaken (left : Outer Y b j c d x) (le : x ≤ y) : Outer Y b j c d y :=
  fun a z => (left a z).weaken le

theorem Outer.of_replay {a z : Board j (q+1)} (hq : 3 ≤ q+1) (hj : j ≤ h)
    (r : Reach (joinRanks a (onRemaining Y (big b) c))
      (joinRanks z (onRemaining Y (big b) d)) x) :
    Outer Y b j c d (x + 4 * gatherCost (q+1) h) := by
  intro l t
  have left := (rearrange hq hj l a).above_fixed (onRemaining Y (big b) c)
  have right := (rearrange hq hj z t).above_fixed (onRemaining Y (big b) d)
  exact ((left.trans r).trans right).weaken (by omega)

def Joint (Y : Fin (q+2)) (b : Fin n) (j : Nat)
    (c d : Board n (q+2)) (budget : Nat) : Prop :=
  ∃ u v, Reach (belowBoard b c) (belowBoard b d) u ∧ Outer Y b j c d v ∧ u+v ≤ budget

theorem Joint.join {t : Nat} (left : Joint Y b j c d x) (right : Joint Y b j d e y)
    (le : x+y ≤ t) : Joint Y b j c e t := by
  obtain ⟨u,v,lo,hi,charge⟩ := left
  obtain ⟨r,s,lo',hi',charge'⟩ := right
  exact ⟨_,_,lo.trans lo',hi.trans hi',by omega⟩

theorem parked_free {i : Fin n} {ms : List (Move n (q+2))}
    (legal : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (low : i ≤ b) (outside : c i ≠ Y) (fix : ¬ Essential.Visits ms i) :
    EveryStep (ParkingFree Y (omitPeg Y (c i)) (big b)) c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨j,t⟩ := m
    have ne : i ≠ j := fun eq => fix ⟨(j,t),List.mem_cons_self,eq.symm⟩
    have still : place c j t i = c i := by simp [place,ne]
    constructor
    · intro mem
      have large : b < j := mem_big.mp mem
      have step := legal.1.2 i (show i < j by omega)
      have endOff : t ≠ Y := by simpa [place] using at_start off.2 j large
      exact ⟨fun eq => step.1 (omit_inj outside (off.1 j large) eq),
        fun eq => step.2 (omit_inj outside endOff eq)⟩
    · have tail := ih legal.2 off.2 (still ▸ outside)
        (fun ⟨m,hm,eq⟩ => fix ⟨m,List.mem_cons_of_mem _ hm,eq⟩)
      rwa [still] at tail

private theorem disjoint_cost {p : Nat} (b : Fin n) (r : Nat) (V : List (Fin n))
    (hr : r ≤ b.val) (mid : ∀ i ∈ V, r ≤ i.val ∧ i ≤ b) (ms : List (Move n p)) :
    lowWork r ms + movesOf V ms + movesOf (big b) ms ≤ ms.length := by
  induction ms with
  | nil => simp [lowWork,movesOf]
  | cons m ms ih =>
    simp only [lowWork,movesOf,List.countP_cons,List.length_cons,mem_big] at ih ⊢
    by_cases h : m.1 ∈ V
    · have := mid m.1 h
      simp [h,Nat.not_lt_of_ge this.1,show ¬ b < m.1 by omega]
      omega
    · simp [h]; split <;> split <;> omega

theorem parked_joint {ms : List (Move n (q+2))} (hq : 3 ≤ q+1) (hj : j ≤ h)
    (legal : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (park : Parked Y b c ms) :
    Joint Y b j c (run c ms) (ms.length + 4 * gatherCost (q+1) h) := by
  obtain ⟨i,low,ne,fix⟩ := park
  have free := parked_free legal off low ne fix
  have outside := replay_parked (j := j) Y _ (big b) (big_sorted b) c ms legal
    (big_away off) free
  have charge := disjoint_cost b b.val [] (Nat.le_refl _) (by simp) ms
  have empty : movesOf [] ms = 0 := by simp [movesOf]
  exact ⟨_,_,project_below_work b legal,Outer.of_replay hq hj outside,by omega⟩

theorem selected_joint {ms : List (Move n (q+2))} (hq : 3 ≤ q+1) (hj : j ≤ h)
    (hr₀ : R₀ ≤ R) (hr : R ≤ b.val) (legal : LegalPath c ms)
    (off : Throughout (LargerAvoid b Y) c ms)
    (sel : Selected Y b R R₀ U c ms) (enough : j ≤ (band Y b R c).length) :
    Joint Y b j c (run c ms) (ms.length + repairCost (q+1) R₀ U + 4 * gatherCost (q+1) h) := by
  let V := (band Y b R c).take j
  have len : V.length = j := by simp [V,Nat.min_eq_left enough]
  have hv (i : Fin n) (mem : i ∈ V) : R ≤ i.val ∧ i ≤ b ∧ c i ≠ Y :=
    mem_band.mp (List.mem_of_mem_take mem)
  have cross : ∀ i ∈ V, ∀ t ∈ big b, i < t :=
    fun i hi _ ht => Fin.lt_of_le_of_lt (hv i hi).2.1 (mem_big.mp ht)
  have both : Throughout (OffPeg Y (V ++ big b)) c ms := by
    apply throughout_of_prefixes
    intro xs ys eq i hi
    rcases List.mem_append.mp hi with hv' | large
    · have stable := held_stable legal sel.1 i (hv i hv').1
      rw [eq,throughout_split] at stable
      exact fun e => (hv i hv').2.2 (stable.1.finish.mp e)
    · rw [eq,throughout_split] at off
      exact off.1.finish i (mem_big.mp large)
  have outside := replay_middle Y V (big b) (band_sorted Y b R c).take
    (big_sorted b) cross c ms legal both
  have outer := Outer.of_replay hq (show V.length ≤ h by omega) outside
  rw [len] at outer
  have charge := disjoint_cost b R V hr (fun i hi => ⟨(hv i hi).1,(hv i hi).2.1⟩) ms
  exact ⟨_,_,selected_repair hq hr₀ hr legal sel,outer,by omega⟩

def Supply (Y : Fin (q+2)) (b : Fin n) (R R₀ U j : Nat) (c : Board n (q+2)) : Prop :=
  Held Y R c → (band Y b R₀ c).length ≤ U → j ≤ (band Y b R c).length

noncomputable def intervalCost (q h R₀ U a z : Nat) :=
  a * repairCost q R₀ U + (a+z) * (4 * gatherCost q h)

theorem Partition.joint {ms : List (Move n (q+2))} {a z : Nat}
    (parts : Partition Y b R R₀ U c ms a z)
    (hq : 3 ≤ q+1) (hj : j ≤ h) (hr₀ : R₀ ≤ R) (hr : R ≤ b.val)
    (legal : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (supply : Throughout (Supply Y b R R₀ U j) c ms) :
    Joint Y b j c (run c ms) (ms.length + intervalCost (q+1) h R₀ U a z) := by
  induction parts with
  | @parked c ms a z park pos =>
    obtain ⟨x,y,r,o,budget⟩ := parked_joint hq hj legal off park
    have l := Nat.mul_le_mul_right (4 * gatherCost (q+1) h) (show 1 ≤ a+z by omega)
    rw [Nat.one_mul] at l
    exact ⟨x,y,r,o,by unfold intervalCost; omega⟩
  | @selected c ms a z sel pos =>
    have enough : j ≤ (band Y b R c).length := by
      obtain ⟨xs,ys,eq,few⟩ := sel.2
      have stable := band_stable legal sel.1 b
      have held := sel.1
      rw [eq,throughout_split] at stable held supply
      have e := supply.1.finish held.1.finish few
      rwa [stable.1.finish] at e
    obtain ⟨x,y,r,o,budget⟩ := selected_joint hq hj hr₀ hr legal off sel enough
    have l := Nat.mul_le_mul_right (4 * gatherCost (q+1) h) (show 1 ≤ a+z by omega)
    have m := Nat.mul_le_mul_right (repairCost (q+1) R₀ U) pos
    rw [Nat.one_mul] at l m
    exact ⟨x,y,r,o,by unfold intervalCost; omega⟩
  | @append c xs ys a₁ z₁ a₂ z₂ a z l r la lz ih₁ ih₂ =>
    rw [legalPath_append] at legal
    rw [throughout_split] at off supply
    rw [run_append,List.length_append]
    apply Joint.join (ih₁ legal.1 off.1 supply.1) (ih₂ legal.2 off.2 supply.2)
    have l := Nat.mul_le_mul_right (4 * gatherCost (q+1) h) (Nat.add_le_add la lz)
    have m := Nat.mul_le_mul_right (repairCost (q+1) R₀ U) la
    simp only [intervalCost,Nat.add_mul] at l m ⊢
    omega

end Hanoi.Structure
end
