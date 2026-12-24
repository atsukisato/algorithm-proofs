module

public import HanoiEssential

@[expose] public section

/-! Cuts in paths with arbitrary initial and final boards. -/
namespace Hanoi.GrosuCut
open Essential

variable {n p : Nat}

/-- The lowest b disks have all moved. The disk of index b is excluded. -/
def Covers (b : Nat) (ms : List (Move n p)) : Prop :=
  ∀ i : Fin n, i.val < b → Visits ms i

def Twice (b : Nat) (ms : List (Move n p)) : Prop :=
  ∃ xs ys, ms = xs ++ ys ∧ Covers b xs ∧ Covers b ys

private theorem completion {b : Nat} (xs ys : List (Move n p))
    (missing : ¬ Covers b xs) (full : Covers b (xs ++ ys)) :
    ∃ us m vs, xs ++ ys = us ++ m :: vs ∧ m.1.val < b ∧
      ¬ Visits us m.1 ∧ Covers b (us ++ [m]) := by
  induction ys generalizing xs with
  | nil => exact False.elim (missing (by simpa using full))
  | cons a ys ih =>
    by_cases done : Covers b (xs ++ [a])
    · have need : a.1.val < b ∧ ¬ Visits xs a.1 := by
        apply Classical.byContradiction
        intro no
        apply missing
        intro i hi
        obtain ⟨m,hm,eq⟩ := done i hi
        rcases List.mem_append.mp hm with old | new
        · exact ⟨m,old,eq⟩
        · have e := List.mem_singleton.mp new
          subst m
          subst i
          exact Classical.byContradiction (fun h => no ⟨hi,h⟩)
      exact ⟨xs,a,ys,rfl,need.1,need.2,done⟩
    · simpa using ih (xs ++ [a]) done (by simpa using full)

/-- Removing the move that first completes a set leaves one peg blocked
on each side. The two pegs differ even if the two blockers differ. -/
theorem two_blockers (c : Board n p) (ms : List (Move n p)) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) (no : ¬ Twice (b.val+1) ms) :
    ∃ xs m ys d, ms = xs ++ m :: ys ∧ m.1 ≤ b ∧ d ≤ b ∧ ¬ Visits xs m.1 ∧
      ¬ Visits ys d ∧ c m.1 ≠ run c (xs ++ [m]) d ∧ Covers (b.val+1) (xs ++ [m]) := by
  have start : ¬ Covers (b.val+1) ([] : List (Move n p)) := by
    intro h
    simpa [Visits] using h b (by omega)
  obtain ⟨xs,m,ys,eq,low,station,done⟩ := completion [] ms start (fun i _ => all i)
  rw [List.nil_append] at eq
  subst ms
  have bad : ¬ Covers (b.val+1) ys := fun h => no ⟨xs ++ [m],ys,by simp,done,h⟩
  unfold Covers at bad
  obtain ⟨d,hh⟩ := Classical.not_forall.mp bad
  have hd : d ≤ b := by
    by_cases h : d.val < b.val+1
    · omega
    · exact False.elim (hh (fun l => False.elim (h l)))
  refine ⟨xs,m,ys,d,rfl,by omega,hd,station,fun v => hh (fun _ => v),?_,done⟩
  have fixed : ∀ a ∈ xs, a.1 ≠ m.1 := fun a ha e => station ⟨a,ha,e⟩
  have ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  have keep := run_stationary c m.1 xs fixed
  rw [run_append]
  change c m.1 ≠ place (run c xs) m.1 m.2 d
  by_cases same : d = m.1
  · simpa [place,same,keep] using lr.1.1
  rw [show place (run c xs) m.1 m.2 d = run c xs d by simp [place,same]]
  by_cases lt : d < m.1
  · exact fun e => (lr.1.2 d lt).1 (e.symm.trans keep.symm)
  obtain ⟨a,ha,ea⟩ := done d (by omega)
  have visit : Visits xs d := by
    rcases List.mem_append.mp ha with h | h
    · exact ⟨a,h,ea⟩
    · exact False.elim (same ((List.mem_singleton.mp h) ▸ ea.symm))
  have off := barrier m.1 d (by omega) c xs lx station
  exact ((off.2 (fun e => off.1 e visit)).finish).symm

/-- The cost of a projected essential path is paid by the selected disks. -/
private theorem sum_counts (ds : List (Fin n)) (ms : List (Move n p)) (nd : ds.Nodup) :
    (ds.map (fun d => movesOf [d] ms)).sum = movesOf ds ms := by
  induction ds with
  | nil => simp [movesOf]
  | cons d ds ih =>
    rw [movesOf_cons ms d ds nd, List.map_cons, List.sum_cons, ih (List.nodup_cons.mp nd).2]

private theorem fixed_price (s : Fin n) (ds : List (Fin n))
    (sorted : ds.Pairwise (· < ·)) (larger : ∀ d ∈ ds, s < d)
    (c : Board n (p+2)) (ms : List (Move n (p+2))) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (vis : ∀ d ∈ ds, Visits ms d)
    {G : Nat} (bound : EssentialLowerBound ds.length (p+1) G) :
    G ≤ movesOf ds ms := by
  have off (i : Fin ds.length) := barrier s (ds.get i) (larger _ (List.get_mem _ i)) c ms legal fixed
  have safe := throughout_all (fun i => (off i).2 (fun eq => (off i).1 eq (vis _ (List.get_mem _ i))))
  obtain ⟨ys,hy,_,_,counts⟩ := replay_counts ds.get (order_get ds sorted) (· ≠ c s)
    (omitPeg (c s)) (fun _ _ => omit_inj) c ms legal safe
  have hit (i : Fin ds.length) : Visits ys i := by
    obtain ⟨m,hm,eq⟩ := vis _ (List.get_mem ds i)
    have pos : 0 < movesOf [ds.get i] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
    rw [← counts] at pos
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
    exact ⟨a,ha,by simpa using e⟩
  have rng (i : Fin ds.length) : i ∈ List.finRange ds.length :=
    List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
  have map : (List.finRange ds.length).map ds.get = ds := by
    apply List.ext_getElem
    · simp
    · intro i h h'; simp
  have nd : (List.finRange ds.length).Nodup := by
    have ord : (List.finRange ds.length).Pairwise (· < ·) := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt; simpa [Fin.lt_def] using lt
    exact ord.imp (fun h => Fin.ne_of_lt h)
  have eq := sum_counts _ ys nd
  simp only [counts] at eq
  have len : movesOf (List.finRange ds.length) ys = ys.length := by simp [movesOf,rng]
  rw [← sum_counts _ ms (sorted.imp (fun h => Fin.ne_of_lt h))]
  have remap := congrArg (fun l : List (Fin n) => (l.map (fun i => movesOf [i] ms)).sum) map
  simp only [List.map_map, Function.comp_def] at remap
  exact Nat.le_trans (bound _ ys hy hit) (Nat.le_of_eq (len.symm.trans (eq.symm.trans remap)))

private theorem side_price (b : Fin n) (ds : List (Fin n)) (above : ∀ i ∈ ds, b < i)
    (ms : List (Move n p)) :
    movesOf ds ms + (belowMoves b ms).length + movesOf [b] ms ≤ ms.length := by
  induction ms with
  | nil => simp [movesOf,belowMoves]
  | cons m ms ih =>
    by_cases h : m.1 ∈ ds
    · have := above _ h
      simp [movesOf,belowMoves,h,show ¬ m.1.val < b.val by omega,
        show m.1 ≠ b by omega,List.countP_cons] at ih ⊢
      omega
    · by_cases e : m.1=b
      · simp [movesOf,belowMoves,h,e,List.countP_cons,show b ∉ ds from e ▸ h] at ih ⊢
        omega
      · simp [movesOf,belowMoves,h,e,List.countP_cons] at ih ⊢
        split <;> try simp only [List.length_cons]
        all_goals omega

private theorem below_length (b : Fin n) (l r : List (Move n p)) : (belowMoves b (l++r)).length =
    (belowMoves b l).length + (belowMoves b r).length := by
  induction l with
  | nil => simp [belowMoves]
  | cons m l ih => simp only [List.cons_append,belowMoves]; split <;> simp [ih,Nat.add_right_comm]

private theorem twice_price {ms : List (Move n p)} {c : Board n p}
    (b : Fin n) (leg : LegalPath c ms) (twice : Twice b.val ms)
    {g : Nat} (bound : EssentialLowerBound b.val p g) :
    2*g ≤ (belowMoves b ms).length := by
  obtain ⟨xs,ys,rfl,a,z⟩ := twice
  have ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  have cost {u : Board n p} {ks} (lk : LegalPath u ks) (m : Covers b.val ks) :=
    bound _ _ (project_below b _ _ lk).1 (fun i => below_retains_visit i (m _ i.isLt))
  rw [below_length]
  have := cost lx a
  have := cost ly z
  omega

/-- An essential path covers the lowest b disks twice but cannot do so
for b+1. Partition all disks above b by which side of the completion
move pays for their projection. No assertion about the endpoints is used. -/
theorem two_side_price (c : Board n (p+2)) (ms : List (Move n (p+2))) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i)
    (twice : Twice b.val ms) (no : ¬ Twice (b.val+1) ms)
    {g : Nat} (small : EssentialLowerBound b.val (p+2) g)
    (f : Nat → Nat) (lower : ∀ j, EssentialLowerBound j (p+1) (f j)) :
    ∃ u v, b.val + 1 + u + v = n ∧ 2*g + 1 + f u + f v ≤ ms.length := by
  classical
  have sg := twice_price b leg twice small
  have pos : 0 < movesOf [b] ms := by
    obtain ⟨m,h,e⟩ := all b
    exact List.countP_pos_iff.mpr ⟨m,h,by simp [e]⟩
  obtain ⟨xs,m,ys,d,rfl,hb,hd,fix₁,fix₂,_,_⟩ := two_blockers c ms b leg all no
  obtain ⟨lx,lr⟩ := (legalPath_append ..).mp leg
  let j := n-(b.val+1)
  let index : Fin j → Fin n := fun i => ⟨b.val+1+i.val,by have := i.isLt; dsimp [j] at *; omega⟩
  let ds := (List.finRange j).map index
  have sorted : ds.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i k hi hk lt; simpa [ds,index,Fin.lt_def] using lt
  have above (i) (h : i ∈ ds) : b < i := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    change b.val < b.val+1+u.val; omega
  let hit := fun i : Fin n => decide (Visits xs i)
  let left := ds.filter hit
  let right := ds.filter fun i => !hit i
  have high₁ (i) (h : i ∈ left) := above i (List.mem_filter.mp h).1
  have high₂ (i) (h : i ∈ right) := above i (List.mem_filter.mp h).1
  have a := fixed_price m.1 left (sorted.filter _) (fun i h => by have := high₁ i h; omega)
    c xs lx fix₁ (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) (lower _)
  have z := fixed_price d right (sorted.filter _) (fun i h => by have := high₂ i h; omega)
    _ ys lr.2 fix₂ (by
      intro i h
      have absent : ¬ Visits xs i := by simpa [hit] using (List.mem_filter.mp h).2
      obtain ⟨u,hu,e⟩ := all i
      rcases List.mem_append.mp hu with old | new
      · exact False.elim (absent ⟨u,old,e⟩)
      rcases List.mem_cons.mp new with eq | tail
      · subst u; have := high₂ i h; omega
      · exact ⟨u,tail,e⟩) (lower _)
  refine ⟨left.length,right.length,?_,?_⟩
  · have part := List.length_eq_countP_add_countP hit (l := ds)
    simp only [List.countP_eq_length_filter] at part
    have flip : (fun i => decide (¬ hit i = true)) = (fun i => !hit i) := by
      funext i; cases hit i <;> rfl
    rw [flip] at part
    change ds.length=left.length+right.length at part
    have len : ds.length=j := by simp [ds]
    dsimp [j] at len; omega
  · have px := side_price b left high₁ xs
    have py := side_price b right high₂ ys
    rw [below_length] at sg
    rw [movesOf_append] at pos
    simp only [List.length_append,List.length_cons]
    by_cases e : m.1 = b
    · simp [belowMoves,e] at sg
      omega
    · simp [belowMoves,show m.1.val < b.val by omega] at sg
      have nz : movesOf [b] (m::ys)=movesOf [b] ys := by simp [movesOf,List.countP_cons,e]
      omega

open FrameLevels IntervalBound

/-- Distinct disks that move in this segment, in increasing order. -/
noncomputable def active (ms : List (Move n p)) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (Visits ms i))

private theorem active_price (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) {g : Nat}
    (lb : EssentialLowerBound (active ms).length p g) : g ≤ ms.length := by
  classical
  have sorted : (active ms).Pairwise (· < ·) := by
    unfold active
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [Fin.lt_def] using lt
  obtain ⟨ys,hy,_,cost,hit⟩ := replay (active ms).get (order_get _ sorted)
    (fun _ => True) id (fun _ _ _ _ e => e) _ _ leg (everywhere _ _ (fun _ _ => trivial))
  apply Nat.le_trans _ cost
  apply lb _ _ hy
  intro i
  apply hit
  have mem := List.get_mem (active ms) i
  unfold active at mem
  exact of_decide_eq_true (List.mem_filter.mp mem).2

private theorem active_lt (ms : List (Move n p)) (miss : ∃ i, ¬ Visits ms i) :
    (active ms).length < n := by
  classical
  obtain ⟨i,hi⟩ := miss
  have mem : i ∈ List.finRange n := List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp⟩
  have sub : (active ms).Sublist (List.finRange n) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro h
  have eq := sub.eq_of_length_le (by simpa using h)
  rw [← eq] at mem
  exact hi (of_decide_eq_true (List.mem_filter.mp mem).2)

/-- Use the supporting line even when a side contains fewer than four disks. -/
private theorem segment_bound (j : Nat) (hj : 4 ≤ j)
    (c : Board n 5) (ms : List (Move n 5)) (leg : LegalPath c ms)
    (miss : ∃ i, ¬ Visits ms i)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4)) :
    costFive j + 9 + 2^j * (active ms).length ≤ 4*ms.length + 2^j*tet j := by
  by_cases big : 4 ≤ (active ms).length
  · have a := active_price c ms leg (ih _ big (active_lt ms miss))
    have b := five_support j (active ms).length
    omega
  · have room : 1 + tri (j-1) + (active ms).length + 1 ≤ tet j := by
      have := tet_mono (show 3 ≤ j-1 by omega)
      have triEq := tri_succ (j-1)
      have jump : tet j = tet (j-1) + tri j := by
        cases j with | zero => omega | succ _ => rfl
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at triEq
      have t : tet 3 = 10 := by decide
      omega
    have mult := Nat.mul_le_mul_right (2^j) room
    have pow : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ j by omega)
    have cf := costFive_succ (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at cf
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, ← cf, Nat.mul_comm (active ms).length,
      Nat.mul_comm (tet j)] at mult
    omega

/-- At EVERY proper cut of a shortest essential path below the proposed
value, at least 2*tri(j)+3 disks move on just one side (level j+1).
The two counts of missing disks are disjoint since the path is essential. -/
theorem exclusive_lower (j e : Nat) (hj : 4 ≤ j) (size : n = tet (j+1)+e)
    (offset : e ≤ tri (j+2)) (c : Board n 5) (xs ys : List (Move n 5))
    (leg : LegalPath c (xs++ys)) (_all : ∀ i, Visits (xs++ys) i)
    (minimal : ∀ v : Board n 5, ∀ ms, LegalPath v ms → (∀ i, Visits ms i) →
      (xs++ys).length ≤ ms.length)
    (left : xs ≠ []) (right : ys ≠ [])
    (short : 4*(xs++ys).length < frameFive n + 9)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4)) :
    2 * tri j + 3 ≤ (n - (active xs).length) + (n - (active ys).length) := by
  have ⟨lx,ly⟩ := (legalPath_append ..).mp leg
  have miss₁ : ∃ i, ¬ Visits xs i := by
    apply Classical.byContradiction
    intro h
    have m := minimal c xs lx (fun i => Classical.byContradiction (fun no => h ⟨i,no⟩))
    have := List.length_pos_iff.mpr right
    rw [List.length_append] at m
    omega
  have miss₂ : ∃ i, ¬ Visits ys i := by
    apply Classical.byContradiction
    intro h
    have m := minimal _ ys ly (fun i => Classical.byContradiction (fun no => h ⟨i,no⟩))
    have := List.length_pos_iff.mpr left
    rw [List.length_append] at m
    omega
  have a := segment_bound j hj c xs lx miss₁ ih
  have b := segment_bound j hj _ ys ly miss₂ ih
  have eq : frameFive n = 2*costFive j + (j*2^(j+1)+1) + 2^(j+1)*e := by
    rw [size, five_level (j+1) e offset, costFive, costFour_succ]
  have ns : n = tet j + (tri j+j+1)+e := by rw [size, tet, tri_succ]
  have len := List.length_append (as := xs) (bs := ys)
  apply Classical.byContradiction
  intro bad
  have many : 2 * (tet j + j + e) ≤ (active xs).length + (active ys).length := by omega
  have p := Nat.mul_le_mul_left (2^j) many
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, Nat.mul_add, Nat.mul_add,
    Nat.mul_add] at p
  rw [Nat.mul_add (2^j) (active xs).length] at p
  rw [Nat.pow_succ, Nat.mul_comm j, Nat.mul_comm (2^j) 2, Nat.mul_assoc,
    Nat.mul_assoc] at eq
  omega

/-- Disks absent on each side are disjoint and outside the common prefix. -/
theorem exclusive_upper (b : Fin n) (xs ys : List (Move n p))
    (all : ∀ i, Visits (xs++ys) i) (left : Covers b.val xs) (right : Covers b.val ys) :
    (n - (active xs).length) + (n - (active ys).length) ≤ n-b.val := by
  classical
  let f := fun i : Fin n => decide (Visits xs i)
  let g := fun i : Fin n => decide (Visits ys i)
  let low := fun i : Fin n => decide (i.val < b.val)
  have cover (ds : List (Fin n)) :
      ds.length + (ds.filter low).length ≤ (ds.filter f).length + (ds.filter g).length := by
    induction ds with
    | nil => simp
    | cons i ds h =>
      have atLeast : Visits xs i ∨ Visits ys i := by
        obtain ⟨m,hm,e⟩ := all i
        rcases List.mem_append.mp hm with a|a
        · exact Or.inl ⟨m,a,e⟩
        · exact Or.inr ⟨m,a,e⟩
      by_cases hi : i.val < b.val
      · simp [List.filter_cons,low,f,g,hi,left i hi,right i hi] at h ⊢
        omega
      · rcases atLeast with l|r
        · simp [List.filter_cons,low,f,g,hi,l] at h ⊢
          split <;> first | omega | (rw [List.length_cons]; omega)
        · simp [List.filter_cons,low,f,g,hi,r] at h ⊢
          split <;> first | omega | (rw [List.length_cons]; omega)
  have incl : ((List.finRange b.val).map (belowIndex b)).Sublist ((List.finRange n).filter low) := by
    have take : (List.finRange n).take b.val = (List.finRange b.val).map (belowIndex b) := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left (Nat.le_of_lt b.isLt)]
      · intro i hi hj
        apply Fin.ext
        simp [belowIndex]
    have s := (List.take_sublist b.val (List.finRange n)).filter low
    rw [take] at s
    have equal : ((List.finRange b.val).map (belowIndex b)).filter low =
        (List.finRange b.val).map (belowIndex b) := List.filter_eq_self.mpr (by
        intro i hi
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
        exact decide_eq_true a.isLt)
    rwa [equal] at s
  have small := incl.length_le
  simp only [List.length_map,List.length_finRange] at small
  have bound := cover (List.finRange n)
  simp only [List.length_finRange] at bound
  have ax : (active xs).length ≤ n := by
    simpa using! (List.filter_sublist (p := f) (l := List.finRange n)).length_le
  have ay : (active ys).length ≤ n := by
    simpa using! (List.filter_sublist (p := g) (l := List.finRange n)).length_le
  change n + _ ≤ (active xs).length + (active ys).length at bound
  omega

theorem large_group_lower (j e : Nat) (hj : 4 ≤ j) (size : n = tet (j+1)+e)
    (offset : e ≤ tri (j+2)) (c : Board n 5) (ms : List (Move n 5)) (b : Fin n)
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i)
    (minimal : ∀ v : Board n 5, ∀ ks, LegalPath v ks → (∀ i, Visits ks i) →
      ms.length ≤ ks.length)
    (short : 4*ms.length < frameFive n + 9)
    (ih : ∀ t, 4 ≤ t → t < n → EssentialLowerBound t 5 ((frameFive t + 9 + 3) / 4))
    (twice : Twice b.val ms) (positive : 0 < b.val) :
    2 * tri j + 3 ≤ n - b.val := by
  obtain ⟨xs,ys,rfl,a,z⟩ := twice
  have proper (u : List (Move n 5)) (h : Covers b.val u) : u ≠ [] := by
    intro eq
    subst u
    simpa [Visits] using h ⟨0,by omega⟩ positive
  have lo := exclusive_lower j e hj size offset c xs ys leg all minimal
    (proper xs a) (proper ys z) short ih
  exact Nat.le_trans lo (exclusive_upper b xs ys all a z)

/-- Move the extra smallest disk to a specified peg, if needed. -/
private theorem prepareSmallest (v : Board (n+1) 3) (Q : Fin 3) :
    ∃ xs, LegalPath v xs ∧ xs.length ≤ 1 ∧ run v xs 0 = Q ∧
      ∀ i : Fin n, run v xs i.succ = v i.succ := by
  by_cases h : v 0 = Q
  · exact ⟨[],trivial,by simp,h,fun _ => rfl⟩
  refine ⟨[(0,Q)],⟨⟨h,fun i hi => ?_⟩,trivial⟩,by simp,?_,?_⟩
  · exact absurd hi (Fin.not_lt_zero _)
  · simp [run,place]
  · intro i
    simp [run,place,Fin.succ_ne_zero]

/-- A three-peg path lifts through deletion of the smallest disk with at most
one move per original step and one final placement of the extra disk. -/
theorem lift_smallest (c : Board n 3) (ms : List (Move n 3)) (h : LegalPath c ms)
    (v : Board (n+1) 3) (proj : ∀ i : Fin n, v i.succ = c i) (Q : Fin 3) :
    ∃ xs, LegalPath v xs ∧ xs.length ≤ 2 * ms.length + 1 ∧ run v xs 0 = Q ∧
      ∀ i : Fin n, run v xs i.succ = run c ms i := by
  induction ms generalizing c v with
  | nil =>
    obtain ⟨xs,leg,len,z,tail⟩ := prepareSmallest v Q
    exact ⟨xs,leg,by simpa using len,z,fun i => (tail i).trans (proj i)⟩
  | cons m ms ih =>
    obtain ⟨d,T⟩ := m
    obtain ⟨⟨ne,ok⟩,rest⟩ := h
    obtain ⟨R,rp,rt⟩ := spare_peg (by decide) (c d) T
    obtain ⟨ys,leg,len,z,tail⟩ := prepareSmallest v R
    let w := run v ys
    have hw (i : Fin n) : w i.succ = c i := (tail i).trans (proj i)
    have can : Legal w (d.succ,T) := by
      refine ⟨by simpa only [hw] using show c d ≠ T from ne,?_⟩
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · intro _
        change w 0 ≠ w d.succ ∧ w 0 ≠ T
        rw [hw,show w 0 = R from z]
        exact ⟨rp,rt⟩
      · intro lt
        change w k.succ ≠ w d.succ ∧ w k.succ ≠ T
        rw [hw,hw]
        exact ok k (Fin.succ_lt_succ_iff.mp lt)
    have hp (i : Fin n) : place w d.succ T i.succ = place c d T i := by
      simp [place,hw]
    obtain ⟨xs,lx,nx,endx,pr⟩ := ih _ rest _ hp
    refine ⟨ys ++ (d.succ,T)::xs,(legalPath_append ..).mpr ⟨leg,can,lx⟩,?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons]
      omega
    · rw [run_append]
      exact endx
    · intro i
      rw [run_append]
      exact pr i

/-- If all but the smallest have actually gathered in at most their three-peg
budget, the omitted move count plus half the price pays for the full gathering. -/
theorem residual_price (c : Board n 3) (ms : List (Move n 3)) (leg : LegalPath c ms)
    (v : Board (n+1) 3) (proj : ∀ i : Fin n, v i.succ = c i) (Q : Fin 3)
    (endc : ∀ i, run c ms i = Q) (budget : ms.length + 1 ≤ 2^n)
    (H : Nat) (lower : ∀ xs, LegalPath v xs → (∀ i, run v xs i = Q) → H ≤ xs.length) :
    H ≤ ms.length + 2^n := by
  obtain ⟨xs,lx,nx,z,pr⟩ := lift_smallest c ms leg v proj Q
  have endv (i : Fin (n+1)) : run v xs i = Q :=
    Fin.cases z (fun k => (pr k).trans (endc k)) i
  have bound := lower xs lx endv
  omega

end Hanoi.GrosuCut
