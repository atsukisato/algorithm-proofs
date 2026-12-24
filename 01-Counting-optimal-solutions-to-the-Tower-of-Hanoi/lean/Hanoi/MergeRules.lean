module
public import Hanoi.MergeSchedule

/-! Legality and uniqueness of the next move from its two projections. -/
@[expose] public section
namespace Hanoi.Merge

variable {n : Nat}

def insertPeg (y : Fin 4) (a : Fin 3) : Fin 4 :=
  if a.val < y.val then ⟨a.val,by omega⟩ else ⟨a.val+1,by omega⟩

theorem insert_spec : ∀ y : Fin 4, ∀ a : Fin 3,
    insertPeg y a ≠ y ∧ omitPeg y (insertPeg y a) = a := by decide +kernel

theorem insert_omit (y a : Fin 4) (h : a ≠ y) : insertPeg y (omitPeg y a) = a :=
  omit_inj (insert_spec ..).1 h (insert_spec ..).2

def word (y : Fin 4) (c : Board n 3) (xs : List (Move n 3)) : MarkWord :=
  ((omittedPegs c xs).map (fun a => (insertPeg y a).val)).map (letter y)

private theorem omit_take (c : Board n 3) (xs : List (Move n 3)) (k : Nat) :
    omittedPegs c (xs.take k) = (omittedPegs c xs).take k := by
  induction xs generalizing c k with
  | nil => simp [omittedPegs]
  | cons m ms ih =>
    obtain ⟨i,a⟩ := m
    cases k <;> simp [omittedPegs,ih]

theorem front_spec (b : Nat) (s d y z : Fin 4) (q : Quad s d y z) :
    LegalPath (fun _ => omitPeg y s) (front b s d y z) ∧
    word y (fun _ => omitPeg y s) (front b s d y z) = transferWord b s d y z := by
  obtain ⟨_,_,_,_,h1,h2,h3,h4,h5,h6⟩ := q
  have sd : s ≠ d := mt (congrArg Fin.val) h1
  have sy : s ≠ y := mt (congrArg Fin.val) h2
  have sz : s ≠ z := mt (congrArg Fin.val) h3
  have dy : d ≠ y := mt (congrArg Fin.val) h4
  have dz : d ≠ z := mt (congrArg Fin.val) h5
  have zy : z ≠ y := Ne.symm (mt (congrArg Fin.val) h6)
  have sd' := mt (omit_inj sy dy) sd
  have sz' := mt (omit_inj sy zy) sz
  have dz' := mt (omit_inj dy zy) dz
  have opt : OptimalTransfer (omitPeg y s) (omitPeg y d)
      (threeMoves b (omitPeg y s) (omitPeg y d) (omitPeg y z)) := by
    obtain ⟨ms,leg,fin,len⟩ := (frame_stewart_exact 3 b (by decide) _ _ sd').1
    have h : OptimalTransfer (omitPeg y s) (omitPeg y d) ms := ⟨leg,fin,len⟩
    rw [← (moves_of_optimal sd' sz' dz' h).1]
    exact h
  constructor
  · have take (ms : List (Move b 3)) (h : LegalPath (fun _ => omitPeg y s) ms) (i : Nat) :
        LegalPath (fun _ => omitPeg y s) (ms.take i) :=
      ((legalPath_append _ (ms.take i) (ms.drop i)).mp (by simpa using h)).1
    exact take _ opt.1 _
  · unfold word front transferWord
    dsimp only
    rw [omit_take, optimal_three_prefix sd' sz' dz' opt,
      optimal_three_prefix (z := 2) (by decide) (by decide) (by decide) (three_moves_optimal b),
      insert_omit y s sy,insert_omit y d dy,insert_omit y z zy]
    rfl

def avoid (b : Fin n) (y : Fin 4) (c : Board n 4) := ∀ j, b ≤ j → c j ≠ y

def small (b : Fin n) (m : Move b.val 4) : Move n 4 := (belowIndex b m.1,m.2)
def up (b : Fin n) (i : Fin (n-b.val)) : Fin n := ⟨b.val + i.val,by omega⟩
def big (b : Fin n) (y : Fin 4) (m : Move (n-b.val) 3) : Move n 4 :=
  (up b m.1, insertPeg y m.2)

def after (c : Board n 4) (m : Move n 4) := place c m.1 m.2
def atLarge (b : Fin n) (y : Fin 4) (c : Board n 4) (m : Move (n-b.val) 3) :=
  letter y (insertPeg y (thirdPeg (largeBoard b y c m.1) m.2))

variable {b : Fin n} {y : Fin 4} {c : Board n 4}

theorem small_step (ok : avoid b y c) (m : Move b.val 4)
    (h : Legal (belowBoard b c) m) :
    Legal c (small b m) ∧ avoid b y (after c (small b m)) ∧
    belowBoard b (after c (small b m)) = after (belowBoard b c) m ∧
    largeBoard b y (after c (small b m)) = largeBoard b y c := by
  obtain ⟨i,a⟩ := m
  have lt : (belowIndex b i).val < b.val := i.isLt
  refine ⟨⟨h.1,?_⟩,?_,?_,?_⟩
  · intro j hj
    change j < belowIndex b i at hj
    exact h.2 ⟨j.val,by omega⟩ hj
  · intro j hj
    have ne : j ≠ belowIndex b i := by omega
    simpa [after,small,place,ne] using ok j hj
  · funext j
    have eq : belowIndex b j = belowIndex b i ↔ j = i := by simp [belowIndex,Fin.ext_iff]
    simp [belowBoard,after,small,place,eq]
  · funext j
    have ne : up b j ≠ belowIndex b i := by simp [up,Fin.ext_iff]; omega
    change omitPeg y (place c (belowIndex b i) a (up b j)) = _
    rw [place,ite_eq_right ne]
    rfl

theorem big_step (ok : avoid b y c) (m : Move (n-b.val) 3)
    (h : Legal (largeBoard b y c) m) :
    (Legal c (big b y m) ↔ row (belowBoard b c) (atLarge b y c m) = true) ∧
    avoid b y (after c (big b y m)) ∧
    belowBoard b (after c (big b y m)) = belowBoard b c ∧
    largeBoard b y (after c (big b y m)) =
      place (largeBoard b y c) m.1 m.2 := by
  obtain ⟨i,a⟩ := m
  have ge : b ≤ up b i := by simp [up,Fin.le_def]
  have im := insert_spec y a
  have src : largeBoard b y c i = omitPeg y (c (up b i)) := rfl
  have allowed (t : Fin 4) :
      hasPeg t.val (atLarge b y c (i,a)) = true ↔
        t ≠ c (up b i) ∧ t ≠ insertPeg y a := by
    let z := thirdPeg (largeBoard b y c i) a
    have valid := (thirdPeg_spec _ _ z h.1).mp rfl
    have test : ∀ y s d z t : Fin 4, s ≠ y → d ≠ y → z ≠ y →
        s ≠ d → z ≠ s → z ≠ d →
        (hasPeg t.val (letter y z) = true ↔ t ≠ s ∧ t ≠ d) := by
      intro y s d z t sy dy zy sd zs zd
      simp only [hasPeg,letter,Bool.or_eq_true,beq_iff_eq,ne_eq,Fin.ext_iff]
      omega
    apply test y _ _ (insertPeg y z) _ (ok _ ge) im.1 (insert_spec ..).1
    · intro e
      exact h.1 (src.trans ((congrArg _ e).trans im.2))
    · intro e
      exact valid.1 ((insert_spec y z).2.symm.trans ((congrArg _ e).trans src.symm))
    · intro e
      exact valid.2 ((insert_spec y z).2.symm.trans ((congrArg _ e).trans im.2))
  refine ⟨?_,?_,below_place_dropped b _ (Nat.not_lt_of_ge ge) _ _,?_⟩
  · rw [row,decide_eq_true_iff]
    constructor
    · intro leg j
      have lt : (belowIndex b j).val < b.val := j.isLt
      exact (allowed _).mpr (leg.2 (belowIndex b j) (by change belowIndex b j < up b i; omega))
    · intro test
      refine ⟨fun e => h.1 (src.trans ((congrArg _ e).trans im.2)),?_⟩
      intro j hj
      change j < up b i at hj
      by_cases e : j.val < b.val
      · exact (allowed _).mp (test ⟨j.val,e⟩)
      · let k : Fin (n-b.val) := ⟨j.val-b.val,by omega⟩
        have idx : j = up b k := by simp [up,k,Fin.ext_iff]; omega
        have lt : k < i := by simp [up,Fin.lt_def] at hj; simp [k,Fin.lt_def]; omega
        obtain ⟨l,r⟩ := h.2 k lt
        rw [idx]
        exact ⟨fun he => l (congrArg (omitPeg y) he),
          fun he => r ((congrArg (omitPeg y) he).trans im.2)⟩
  · intro j hj
    by_cases e : j = up b i
    · simpa [after,big,place,e] using im.1
    · simpa [after,big,place,e] using ok j hj
  · funext j
    change omitPeg y (place c (up b i) (insertPeg y a) (up b j)) = _
    have eq : up b j = up b i ↔ j = i := by simp [up,Fin.ext_iff]
    rw [place,place]
    simp only [eq]
    split
    · exact im.2
    · rfl

end Hanoi.Merge
end
