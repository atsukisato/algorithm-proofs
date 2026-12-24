module

public import HanoiPreparation

@[expose] public section

/-! Essential paths in the saturated case of the deficit estimate. -/
namespace Hanoi.Essential
open FrameLevels IntervalBound

variable {n p q w : Nat}

def Visits (ms : List (Move n p)) (d : Fin n) : Prop := ∃ m ∈ ms, m.1 = d

/-- A retained move uses its destination and the currently occupied
retained pegs. Pegs sharing a label may be used at different times. -/
def SeparatedSteps (f : Fin w → Fin n) (σ : Fin p → Fin q) :
    Board n p → List (Move n p) → Prop
  | _, [] => True
  | c, m::ms =>
    ((∃ i, m.1=f i) → ∀ a b, (a=m.2 ∨ ∃ j, a=c (f j)) →
      (b=m.2 ∨ ∃ j, b=c (f j)) → σ a=σ b → a=b) ∧
    SeparatedSteps f σ (place c m.1 m.2) ms

theorem replay_separated_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (σ : Fin p → Fin q)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : SeparatedSteps f σ c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  induction ms generalizing c with
  | nil => exact ⟨[], trivial, rfl, Nat.zero_le _, fun _ => rfl⟩
  | cons m ms ih =>
    obtain ⟨path,hl,he,hc,vis⟩ := ih _ legal.2 valid.2
    by_cases hit : ∃ i, m.1 = f i
    · obtain ⟨i,hi⟩ := hit
      have unique (j : Fin w) (eq : f j = f i) : j = i := by
        by_cases lt : i < j
        · have := order i j lt; omega
        by_cases gt : j < i
        · have := order j i gt; omega
        omega
      have inj := valid.1 ⟨i,hi⟩
      have update : σ ∘ place c m.1 m.2 ∘ f = place (σ ∘ c ∘ f) i (σ m.2) := by
        funext j
        by_cases hj : j = i
        · simp [hj,hi,place]
        · have ne : f j ≠ f i := fun h => hj (unique j h)
          simp [place,hi,hj,ne]
      have step : Legal (σ ∘ c ∘ f) (i,σ m.2) := by
        refine ⟨fun eq => legal.1.1 (hi ▸ inj _ _ (Or.inr ⟨i,rfl⟩) (Or.inl rfl) eq), ?_⟩
        intro j hj
        have clear := legal.1.2 (f j) (hi ▸ order j i hj)
        rw [hi] at clear
        exact ⟨fun eq => clear.1 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inr ⟨i,rfl⟩) eq),
          fun eq => clear.2 (inj _ _ (Or.inr ⟨j,rfl⟩) (Or.inl rfl) eq)⟩
      rw [update] at hl he
      refine ⟨(i,σ m.2)::path,⟨step,hl⟩,he,Nat.succ_le_succ hc,?_⟩
      intro j
      have count := vis j
      by_cases eq : j=i
      · subst j; simpa [movesOf,List.countP_cons,hi] using count
      · have ne : f i ≠ f j := fun e => eq (unique j e.symm)
        simpa [movesOf,List.countP_cons,hi,ne,Ne.symm eq] using count
    · have update : σ ∘ place c m.1 m.2 ∘ f = σ ∘ c ∘ f := by
        funext i
        have ne : f i ≠ m.1 := fun e => hit ⟨i,e.symm⟩
        simp [place,ne]
      rw [update] at hl he
      refine ⟨path,hl,he,by simp; omega,?_⟩
      intro i
      have off : m.1 ≠ f i := fun e => hit ⟨i,e⟩
      simpa [movesOf,List.countP_cons,off] using vis i

/-- Constant restrictions on all occupied pegs suffice for the local
separation condition. -/
theorem replay_counts (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, movesOf [i] path=movesOf [f i] ms := by
  apply replay_separated_counts f order σ c ms legal
  clear legal
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    refine ⟨?_,ih _ valid.2⟩
    intro ⟨i,hi⟩
    have after : ∀ j, S (place c m.1 m.2 (f j)) := by
      cases ms with | nil => exact valid.2 | cons _ _ => exact valid.2.1
    have active (a) (ha : a=m.2 ∨ ∃ j, a=c (f j)) : S a := by
      rcases ha with rfl | ⟨j,rfl⟩
      · simpa [hi,place] using after i
      · exact valid.1 j
    exact fun a b ha hb => inj a b (active a ha) (active b hb)

theorem replay (f : Fin w → Fin n) (order : ∀ i j, i < j → f i < f j)
    (S : Fin p → Prop) (σ : Fin p → Fin q)
    (inj : ∀ a b, S a → S b → σ a = σ b → a = b)
    (c : Board n p) (ms : List (Move n p)) (legal : LegalPath c ms)
    (valid : Throughout (fun u => ∀ i, S (u (f i))) c ms) :
    ∃ path, LegalPath (σ ∘ c ∘ f) path ∧ run (σ ∘ c ∘ f) path = σ ∘ run c ms ∘ f ∧
      path.length ≤ ms.length ∧ ∀ i, Visits ms (f i) → Visits path i := by
  obtain ⟨xs,hl,he,len,counts⟩ := replay_counts f order S σ inj c ms legal valid
  refine ⟨xs,hl,he,len,fun i ⟨m,hm,eq⟩ => ?_⟩
  have pos : 0 < movesOf [f i] ms := List.countP_pos_iff.mpr ⟨m,hm,by simp [eq]⟩
  rw [←counts] at pos
  obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
  exact ⟨a,ha,by simpa using e⟩

theorem everywhere (c : Board n p) (ms : List (Move n p)) {P : Board n p → Prop}
    (all : ∀ b, P b) : Throughout P c ms :=
  throughout_of_prefixes _ _ (fun _ _ _ => all _)

/-- At an arbitrary cut, a disk visited on either side can be reached by
walking from the cut in one direction. Only the chosen side is charged. -/
theorem walk_to_visit (c : Board n p) (left right : List (Move n p))
    (legal : LegalPath c (left++right)) (b : Fin n) (hit : Visits (left++right) b) :
    ∃ path, LegalPath (run c left) path ∧ Visits path b ∧ path.length ≤ left.length+right.length := by
  obtain ⟨a,ha,e⟩ := hit
  have ⟨hl,hr⟩ := (legalPath_append ..).mp legal
  rcases List.mem_append.mp ha with before | after
  · obtain ⟨back,hb,_,len,vis⟩ := path_backwards_with_visits c left hl
    exact ⟨back,hb,vis b ⟨a,before,e⟩,by omega⟩
  · exact ⟨right,hr,⟨a,after,e⟩,by omega⟩

/-- If the selected tower can be assembled at the cut, a visit of its
largest disk costs the evacuation plus the departure itself. -/
theorem tower_at_visit {v : Nat} (f : Fin (v+1) → Fin n) (order : ∀ i j, i < j → f i < f j)
    (c : Board n p) (left right : List (Move n p)) (legal : LegalPath c (left++right))
    (hit : Visits (left++right) (f (Fin.last v))) (P : Fin p) {B H : Nat}
    (prep : Reach (run c left ∘ f) (fun _ => P) B) (lower : TowerLowerBound (v+1) p H) :
    H+1 ≤ 2*(left.length+right.length+B) := by
  obtain ⟨path,hl,vis,hc⟩ := walk_to_visit c left right legal _ hit
  obtain ⟨ys,hy,_,cost,moved⟩ := replay f order (fun _ => True) id (fun _ _ _ _ e => e)
    _ path hl (everywhere _ _ (fun _ _ => trivial))
  obtain ⟨xs,hx,ex,nx⟩ := prep.back
  have ok : LegalPath (fun _ => P) (xs++ys) := (legalPath_append ..).mpr ⟨hx,ex ▸ hy⟩
  obtain ⟨a,ha,ea⟩ := moved (Fin.last v) vis
  obtain ⟨Q,l,ne,evac,k⟩ := first_departure_charged (Fin.last v) P _ ok
    ⟨a,List.mem_append_right _ ha,ea⟩ (fun _ => true) (by simp)
  have lb := tower_bound_at_evacuation ne evac lower
  simp at k
  omega


private theorem third_peg (P Q : Fin 3) (ne : P ≠ Q) :
    ∃ R, P ≠ R ∧ ∀ x, x ≠ P → x ≠ Q → x = R := by
  obtain ⟨R,rp,rq⟩ := spare_peg (by decide) P Q
  refine ⟨R,rp.symm,?_⟩
  intro x xp xq
  simp only [ne_eq,Fin.ext_iff] at *
  omega

theorem three_tower (k : Nat) : TowerLowerBound k 3 (2^k-1) := by
  induction k with
  | zero => intro _ _ _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    apply Classical.byContradiction
    intro bad
    obtain ⟨P,Q,ms,ne,short,lt⟩ := short_evacuation_of_tower_failure bad
    obtain ⟨R,pr,third⟩ := third_peg P Q ne
    have endEq : run (fun _ => P) ms = fun _ => R := by
      funext i; exact third _ (short.evacuated i).1 (short.evacuated i).2
    have := ih P R pr ms short.legal endEq
    have := Nat.two_pow_pos k
    rw [Nat.pow_succ] at lt
    omega

/-- The two largest moved disks force a three-peg transfer, even when
the path starts and ends in arbitrary configurations. -/
theorem three_essential (k : Nat) : EssentialLowerBound (k+2) 3 (2^k) := by
  intro c ms legal moved
  let b := Fin.last (k+1)
  obtain ⟨a,ha,hit⟩ := moved b
  obtain ⟨left,right,eq⟩ := List.append_of_mem ha
  subst ms
  have first := ((legalPath_append ..).mp legal).2.1
  obtain ⟨R,_,third⟩ := third_peg _ _ first.1
  have smallTower : run c left ∘ belowIndex b = fun _ => R := by
    funext i
    have lt : belowIndex b i < a.1 := by rw [hit]; exact i.isLt
    have clear := first.2 (belowIndex b i) lt
    exact third _ clear.1 clear.2
  have prep : Reach (run c left ∘ belowIndex b) (fun _ => R) 0 := smallTower ▸ Reach.refl _
  have cost := tower_at_visit (belowIndex b) (fun _ _ lt => lt) c left (a::right) legal
    (moved _) R prep (three_tower (k+1))
  have := Nat.two_pow_pos k
  simp only [Nat.pow_succ, List.length_append, List.length_cons] at cost ⊢
  omega

private theorem retained_size (L h y : Nat) (large : 4000 ≤ L)
    (big : h = 3*L^2/8) (outside : y ≤ tri (L+8)) :
    h+y+176*L ≤ L^2 := by
  have square := Nat.mul_le_mul_right L large
  simp only [tri,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at *
  omega

/-- Numerical comparison at the two adjacent levels. The preparation cost
cancels against the first term of the exact five-peg recurrence. -/
private theorem retained_cost (v w : Nat)
    (room : tet (v+1)+176*(v+3) ≤ w) :
    2*(21*2^(v+3)*(v+3)+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive w+1 := by
  have support := five_support (v+1) w
  have mul := Nat.mul_le_mul_left (2^(v+1)) room
  have contact := five_level v 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  rw [contact]
  change 2*(_ + (costFive v+_)) < _
  simp only [costFive, costFour_succ] at support
  have eq (x : Nat) : 2^(v+1)*x = 2*(2^v*x) := by rw [Nat.pow_succ]; ac_rfl
  rw [Nat.mul_add] at mul
  simp only [eq] at mul support
  have big : 2^v*(176*(v+3))=176*(2^v*(v+3)) := by ac_rfl
  have med : 21*2^(v+3)*(v+3)=168*(2^v*(v+3)) := by
    rw [Nat.pow_add]; change 21*(2^v*8)*(v+3)=(21*8)*(2^v*(v+3)); ac_rfl
  have tiny : 8*(v+1)*2^v=8*(2^v*(v+1)) := by ac_rfl
  have price : v*2^(v+1)=2*(2^v*v) := by rw [Nat.pow_succ]; ac_rfl
  rw [big] at mul
  rw [price] at support
  simp only [Nat.mul_add,Nat.mul_one] at mul
  rw [med,tiny]
  simp only [Nat.mul_add,Nat.mul_one]
  omega


/-- Crowding at a large move follows by preparing the retained small tower
and following its largest disk in whichever direction it moves. -/
theorem outside_of_gather_budget {D B : Nat} (F : Nat → Nat) (x b : Fin n)
    (Y : Nat) (c : Board n p) (left right : List (Move n p)) (a : Move n p)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k < n → TowerLowerBound k p (F k)) (P : Fin p)
    (gather : ∀ u : Board (x.val+1) p, TwoEmpty u → Reach u (fun _ => P) B)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧ 2*(D+B) < F (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  apply Classical.byContradiction
  intro few
  have ny := (outsideCandidates_spec x b P (run c left) []).2.1
  have step := ((legalPath_append ..).mp legal).2.1
  let small := throughBoard x (run c left)
  have empty : TwoEmpty small := ⟨_,_,step.1,fun i => step.2 ⟨i.val,by omega⟩ (by
    change i.val < a.1.val; have := i.isLt; omega)⟩
  obtain ⟨prep,hl,he,cost⟩ := gather small empty
  have kept := prepare_retained x b P _ prep hl he
  dsimp only at kept
  have ⟨positive,lt⟩ := price _ (ny ▸ Nat.le_of_not_gt few)
  generalize hw : b.val-countBelow b (largerOutside x b P (run c left)) = w at kept positive lt
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨f,ys,order,_,hy,ey,cy⟩ := kept
    have bound := tower_at_visit f order c left (a::right) legal (allMoved _) P
      (⟨ys,hy,ey,Nat.le_trans cy cost⟩ : Reach _ _ B)
      (smaller (w+1) (by have := b.isLt; omega))
    simp only [List.length_append] at budget
    omega

private theorem outside_of_retained_cost {v D : Nat} (x b : Fin n) (tiny : x.val+1 = tet v)
    (Y : Nat) (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i) (budget : (left++a::right).length ≤ D)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5)
    (price : ∀ y, y ≤ Y → 0 < b.val-y ∧
      2*(D+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive (b.val-y)+1)
    (top : x < b) : Y < (outsideCandidates x b P (run c left)).length := by
  refine outside_of_gather_budget frameFive x b Y c left right a legal big allMoved budget
    (fun k hk => smaller k (Nat.le_of_lt hk)) P ?_ price top
  rw [tiny]
  exact fun u e => prepare_three_pegs v 0 (Nat.zero_le _) u e P

set_option maxRecDepth 4096 in
/-- At a large move the middle disks outside any chosen peg already
reach a four-peg level whose essential distance exceeds the whole budget. -/
theorem many_outside (v : Nat) (large : 4000 ≤ v+3) (level : tet (v+3) ≤ n)
    (x b : Fin n) (tiny : x.val+1 = tet v) (cut : n = b.val+3*(v+3)^2/8)
    (c : Board n 5) (left right : List (Move n 5)) (a : Move n 5)
    (legal : LegalPath c (left++a::right)) (big : b ≤ a.1)
    (allMoved : ∀ i, Visits (left++a::right) i)
    (budget : (left++a::right).length ≤ 21*2^(v+3)*(v+3))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k)) (P : Fin 5) :
    tri (v+3+8) < (outsideCandidates x b P (run c left)).length := by
  apply outside_of_retained_cost (v := v) (D := 21*2^(v+3)*(v+3)) x b tiny _ c left right a legal big allMoved budget smaller P
  · intro y hy
    have size := retained_size (v+3) _ y large rfl hy
    have levels := two_level_difference (v+1)
    change tet (v+3) = tet (v+1)+(v+3)^2 at levels
    have room : tet (v+1)+176*(v+3) ≤ b.val-y := by omega
    exact ⟨by omega,retained_cost v _ room⟩
  · have levels : tet (v+3)=tet (v+1)+(v+3)^2 := two_level_difference (v+1)
    have := tet_mono (show v ≤ v+1 by omega)
    omega

private theorem four_price (L y : Nat) (many : tri (L+8) ≤ y) :
    21*2^L*L < (frameFour y+7)/4 := by
  have contact := four_level (L+8) 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.mul_zero] at contact
  have mono := frameFour_mono many
  rw [contact,costFour_succ (L+7),Nat.pow_add 2 (L+7) 1,Nat.pow_add 2 L 7] at mono
  have prod : (L+7)*(2^L*2^7*2^1)=256*(2^L*(L+7)) := by
    change (L+7)*(2^L*128*2)=(128*2)*(2^L*(L+7)); ac_rfl
  rw [prod] at mono
  have times : 21*2^L*L=21*(2^L*L) := by ac_rfl
  rw [times]
  simp only [Nat.mul_add] at mono
  omega


/-- A larger disk initially under a fixed disk cannot move. A larger
disk initially elsewhere stays away throughout the interval. -/
theorem barrier (s d : Fin n) (order : s < d) (c : Board n p)
    (ms : List (Move n p)) (legal : LegalPath c ms) (fixed : ¬ Visits ms s) :
    (c d = c s → ¬ Visits ms d) ∧ (c d ≠ c s → Throughout (fun u => u d ≠ c s) c ms) := by
  induction ms generalizing c with
  | nil => exact ⟨by simp [Visits],fun h => h⟩
  | cons m ms ih =>
    have ns : m.1 ≠ s := fun e => fixed ⟨_,List.mem_cons_self,e⟩
    have tail := ih _ legal.2 (fun ⟨a,ha,e⟩ => fixed ⟨a,List.mem_cons_of_mem _ ha,e⟩)
    have same : place c m.1 m.2 s = c s := by simp [place,Ne.symm ns]
    rw [same] at tail
    constructor
    · intro atPeg ⟨a,ha,eq⟩
      have nd : m.1 ≠ d := by
        intro e; exact (legal.1.2 s (e ▸ order)).1 (e ▸ atPeg.symm)
      have still : place c m.1 m.2 d = c s := by simp [place,Ne.symm nd,atPeg]
      rcases List.mem_cons.mp ha with rfl | ht
      · exact nd eq
      · exact tail.1 still ⟨a,ht,eq⟩
    · intro off
      refine ⟨off,tail.2 ?_⟩
      by_cases e : m.1 = d
      · simpa [place,e] using (legal.1.2 s (e ▸ order)).2.symm
      · simpa [place,Ne.symm e] using off

theorem throughout_all {ι : Type} {S : ι → Board n p → Prop} {c : Board n p}
    {ms : List (Move n p)} (h : ∀ i, Throughout (S i) c ms) : Throughout (fun u => ∀ i, S i u) c ms := by
  induction ms generalizing c with
  | nil => exact h
  | cons m ms ih => exact ⟨fun i => (h i).1,ih (fun i => (h i).2)⟩

private theorem throughout_and {A B : Board n p → Prop} {c : Board n p}
    {ms : List (Move n p)} (a : Throughout A c ms) (b : Throughout B c ms) :
    Throughout (fun u => A u ∧ B u) c ms := by
  induction ms generalizing c with
  | nil => exact ⟨a,b⟩
  | cons _ _ ih => exact ⟨⟨a.1,b.1⟩,ih a.2 b.2⟩

theorem order_get (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) :
    ∀ i j, i < j → ds.get i < ds.get j :=
  fun i j h => List.pairwise_iff_getElem.mp sorted _ _ i.isLt j.isLt h

/-- Every visited larger disk avoids the peg of a stationary smaller disk. -/
theorem behind_fixed {a G : Nat} (s : Fin n) (ds : List (Fin n))
    (sorted : ds.Pairwise (· < ·)) (larger : ∀ d ∈ ds, s < d)
    (c : Board n (p+2)) (ms : List (Move n (p+2))) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (vis : ∀ d ∈ ds, Visits ms d)
    (bound : EssentialLowerBound a (p+1) G) (many : a ≤ ds.length) : G ≤ ms.length := by
  have off (i : Fin ds.length) := barrier s (ds.get i) (larger _ (List.get_mem _ i)) c ms legal fixed
  have all := throughout_all (fun i => (off i).2 (fun eq => (off i).1 eq (vis _ (List.get_mem _ i))))
  obtain ⟨ys,hy,_,cost,moved⟩ := replay ds.get (order_get ds sorted) (· ≠ c s)
    (omitPeg (c s)) (fun _ _ => omit_inj) c ms legal all
  exact Nat.le_trans (bound.mono many _ ys hy (fun i => moved i (vis _ (List.get_mem _ i)))) cost

private theorem stationary_outside (x b s : Fin n) (low : s ≤ x) (c : Board n 5)
    (ms : List (Move n 5)) (legal : LegalPath c ms) (fixed : ¬ Visits ms s) {L : Nat}
    (many : tri (L+8) < (outsideCandidates x b (c s) c).length)
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (budget : ms.length ≤ 21*2^L*L) :
    ∃ d, d < b ∧ c d ≠ c s ∧ ¬ Visits ms d := by
  let ds := outsideCandidates x b (c s) c
  have mem (d : Fin n) (hd : d ∈ ds) := of_decide_eq_true
    (((outsideCandidates_spec x b (c s) c []).2.2.1 d).mp hd)
  have sorted : ds.Pairwise (· < ·) := by
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [belowIndex,Fin.lt_def] using lt
  by_cases all : ∀ d ∈ ds, Visits ms d
  · have base : 3 ≤ tri (L+8) := by
      have h := tri_mono (show 8 ≤ L+8 by omega); exact Nat.le_trans (by decide : 3 ≤ tri 8) h
    have price := four_price L ds.length (Nat.le_of_lt many)
    have charge := behind_fixed s ds sorted (fun d hd => by have := (mem d hd).1; omega)
      c ms legal fixed all (four ds.length (by dsimp [ds]; omega)) (Nat.le_refl _)
    omega
  · obtain ⟨d,no⟩ := Classical.not_forall.mp all
    by_cases hd : d ∈ ds
    · exact ⟨d,(mem d hd).2.1,(mem d hd).2.2,fun moved => no (fun _ => moved)⟩
    · exact False.elim (no (fun h => False.elim (hd h)))

private theorem short_three (L k : Nat) (large : 4000 ≤ L)
    (cost : 2^k ≤ 21*2^L*L) : k+2 ≤ L+L/10 := by
  have grows (i : Nat) (lo : 16 ≤ i) : 256*(i+1) ≤ 2^i := by
    induction lo with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ]; omega
  apply Nat.le_of_not_gt
  intro high
  let i := L/10-2
  have wide := grows i (by dsimp [i]; omega)
  have gt : 21*L < 2^i := by dsimp [i] at *; omega
  have bigger := Nat.mul_lt_mul_of_pos_left gt (Nat.two_pow_pos L)
  rw [← Nat.pow_add] at bigger
  have mono := Nat.pow_le_pow_right (by decide : 0 < 2) (show L+i ≤ k by dsimp [i]; omega)
  have eq : 2^L*(21*L)=21*2^L*L := by ac_rfl
  omega

/-- Two stationary disks on distinct pegs give a reduced-peg essential
path for every sorted set of larger disks visited in this interval. -/
theorem behind_two_fixed {G : Nat} (s d : Fin n)
    (c : Board n (p+3)) (ms : List (Move n (p+3))) (legal : LegalPath c ms)
    (sf : ¬ Visits ms s) (df : ¬ Visits ms d) (different : c d ≠ c s)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, s < i ∧ d < i)
    (vis : ∀ i ∈ ds, Visits ms i) (lower : EssentialLowerBound ds.length (p+1) G) :
    G ≤ ms.length := by
  let P := c s
  let Q := c d
  let σ := fun a => omitPeg (omitPeg P Q) (omitPeg P a)
  have off (z : Fin n) (fixed : ¬ Visits ms z) (i : Fin ds.length) (lt : z < ds.get i) :=
    (barrier z (ds.get i) lt c ms legal fixed).2
      (fun eq => (barrier z (ds.get i) lt c ms legal fixed).1 eq (vis _ (List.get_mem _ i)))
  obtain ⟨ys,hy,_,cost,moved⟩ := replay ds.get (order_get ds sorted) (fun a => a ≠ P ∧ a ≠ Q)
    σ (by
      intro a b ha hb eq
      apply omit_inj ha.1 hb.1
      exact omit_inj (fun e => ha.2 (omit_inj ha.1 different e))
        (fun e => hb.2 (omit_inj hb.1 different e)) eq) c ms legal
    (throughout_all (fun i => throughout_and (off s sf i (above _ (List.get_mem _ i)).1)
      (off d df i (above _ (List.get_mem _ i)).2)))
  exact Nat.le_trans (lower _ ys hy (fun i => moved i (vis _ (List.get_mem _ i)))) cost

private theorem few_with_two_fixed (L : Nat) (large : 4000 ≤ L) (s d : Fin n)
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (sf : ¬ Visits ms s) (df : ¬ Visits ms d) (different : c d ≠ c s)
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, s < i ∧ d < i)
    (vis : ∀ i ∈ ds, Visits ms i) (budget : ms.length ≤ 21*2^L*L) :
    ds.length ≤ L+L/10 := by
  have lower (m : Nat) (pos : 2 ≤ m) : EssentialLowerBound m 3 (2^(m-2)) := by
    cases m with
    | zero => omega
    | succ m => cases m with
      | zero => omega
      | succ k => exact three_essential k
  by_cases short : ds.length < 2
  · omega
  · have h := behind_two_fixed s d c ms legal sf df different ds sorted above vis (lower _ (by omega))
    have lim := short_three L (ds.length-2) large (Nat.le_trans h budget)
    omega


private def Crowded (L : Nat) (x b : Fin n) (u : Board n 5) (a : Move n 5) :=
  b ≤ a.1 → ∀ P, tri (L+8) < (outsideCandidates x b P u).length

private theorem steps_from_splits {T : Board n p → Move n p → Prop} (c : Board n p)
    (ms : List (Move n p)) (h : ∀ left a right, ms=left++a::right → T (run c left) a) :
    EveryStep T c ms := by
  induction ms generalizing c with
  | nil => trivial
  | cons m ms ih =>
    exact ⟨h [] m ms rfl,ih _ (fun left a right e => h (m::left) a right (by simp [e]))⟩

private theorem steps_append {T : Board n p → Move n p → Prop} (c : Board n p)
    (xs ys : List (Move n p)) (h : EveryStep T c (xs++ys)) :
    EveryStep T c xs ∧ EveryStep T (run c xs) ys := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,h⟩
  | cons m ms ih =>
    have ⟨a,b⟩ := ih _ h.2
    exact ⟨⟨h.1,a⟩,b⟩

private theorem one_block {L : Nat} (large : 4000 ≤ L) (s x b : Fin n) (tiny : s ≤ x)
    (xb : x < b) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (fixed : ¬ Visits ms s) (crowd : EveryStep (Crowded L x b) c ms)
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·)) (above : ∀ i ∈ ds, b ≤ i)
    (vis : ∀ i ∈ ds, Visits ms i) (budget : ms.length ≤ 21*2^L*L) :
    ds.length ≤ L+L/10 := by
  induction ms generalizing c with
  | nil => cases ds with
    | nil => exact Nat.zero_le _
    | cons d ds => simpa [Visits] using vis d List.mem_cons_self
  | cons m ms ih =>
    by_cases big : b ≤ m.1
    · obtain ⟨d,lt,off,df⟩ := stationary_outside x b s tiny c (m::ms) legal fixed
        (crowd.1 big _) four budget
      exact few_with_two_fixed L large s d _ _ legal fixed df off ds sorted
        (fun i hi => by have := above i hi; exact ⟨by omega,by omega⟩) vis budget
    · apply ih (place c m.1 m.2) legal.2
        (fun ⟨a,ha,e⟩ => fixed ⟨a,List.mem_cons_of_mem _ ha,e⟩) crowd.2
      · intro i hi
        obtain ⟨a,ha,eq⟩ := vis i hi
        rcases List.mem_cons.mp ha with rfl | ht
        · exact False.elim (big (eq ▸ above i hi))
        · exact ⟨a,ht,eq⟩
      · simp only [List.length_cons] at budget; omega

private theorem fixed_in_block (x : Fin n) {G : Nat} (bound : EssentialLowerBound (x.val+1) 5 (G+1))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (short : ms.length ≤ G) :
    ∃ s, s ≤ x ∧ ¬ Visits ms s := by
  let f : Fin (x.val+1) → Fin n := fun i => ⟨i.val,by have := i.isLt; omega⟩
  by_cases all : ∀ i, Visits ms (f i)
  · obtain ⟨ys,hy,_,cost,vis⟩ := replay f (fun _ _ lt => lt) (fun _ => True) id
      (fun _ _ _ _ e => e) c ms legal (everywhere _ _ (fun _ _ => trivial))
    have := bound _ ys hy (fun i => vis i (all i))
    omega
  · obtain ⟨i,no⟩ := Classical.not_forall.mp all
    exact ⟨f i,show i.val ≤ x.val by have := i.isLt; omega,no⟩

/-- Split into at most M blocks of G moves. In each block some tiny disk
is stationary. Charge a disk that moves in both halves only to the first. -/
private theorem count_blocks (L : Nat) (large : 4000 ≤ L) (x b : Fin n) (xb : x < b)
    (G : Nat) (bound : EssentialLowerBound (x.val+1) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (M : Nat) (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms)
    (crowd : EveryStep (Crowded L x b) c ms) (budget : min ms.length G ≤ 21*2^L*L)
    (fits : ms.length ≤ M*G) (ds : List (Fin n)) (sorted : ds.Pairwise (· < ·))
    (above : ∀ i ∈ ds, b ≤ i) (vis : ∀ i ∈ ds, Visits ms i) :
    ds.length ≤ M*(L+L/10) := by
  classical
  induction M generalizing c ms ds with
  | zero =>
    have eq : ms=[] := List.length_eq_zero_iff.mp (by simpa using fits)
    subst ms
    cases ds with
    | nil => simp
    | cons d ds => simpa [Visits] using vis d List.mem_cons_self
  | succ M ih =>
    let left := ms.take G
    let right := ms.drop G
    have eq : left++right=ms := List.take_append_drop ..
    have ⟨hl,hr⟩ := (legalPath_append ..).mp (eq ▸ legal)
    have ⟨cl,cr⟩ := steps_append c left right (eq ▸ crowd)
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    have short : left.length ≤ G := by simp [left,Nat.min_le_left]
    obtain ⟨s,low,fixed⟩ := fixed_in_block x bound c left hl short
    let hit := fun i : Fin n => decide (Visits left i)
    have front := one_block large s x b low xb c left hl fixed cl four (ds.filter hit)
      (sorted.filter _) (fun i hi => above i (List.mem_filter.mp hi).1)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2) (by omega)
    have rest : right.length ≤ M*G := by
      simp only [right,List.length_drop]; rw [Nat.succ_mul] at fits; omega
    have back := ih (run c left) right hr cr (by omega) rest (ds.filter (fun i => !hit i))
      (sorted.filter _) (fun i hi => above i (List.mem_filter.mp hi).1) (by
        intro i hi
        obtain ⟨mem,miss⟩ := List.mem_filter.mp hi
        have no : ¬ Visits left i := by simpa [hit] using miss
        obtain ⟨a,ha,e⟩ := vis i mem
        rw [← eq] at ha
        rcases List.mem_append.mp ha with l | r
        · exact False.elim (no ⟨a,l,e⟩)
        · exact ⟨a,r,e⟩)
    have part := List.length_eq_countP_add_countP hit (l := ds)
    simp only [List.countP_eq_length_filter] at part
    have flip : (fun a => decide (¬ hit a = true)) = (fun a => !hit a) := by
      funext a; cases hit a <;> rfl
    rw [flip] at part
    rw [Nat.succ_mul]; omega

private theorem count_large (L n t h G M : Nat) (large : 4000 ≤ L)
    (tp : 0 < t) (hp : 0 < h) (room : h+t ≤ n)
    (bound : EssentialLowerBound t 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (blockBudget : min ms.length G ≤ 21*2^L*L) (fits : ms.length ≤ M*G)
    (crowd : ∀ x b : Fin n, x.val+1=t → n=b.val+h → x < b → EveryStep (Crowded L x b) c ms) :
    h ≤ M*(L+L/10) := by
  let b : Fin n := ⟨n-h,by omega⟩
  let x : Fin n := ⟨t-1,by omega⟩
  have cut : n = b.val+h := by dsimp [b]; omega
  have tiny : x.val+1 = t := by dsimp [x]; omega
  have xb : x < b := by change t-1 < n-h; omega
  let f : Fin h → Fin n := fun i => ⟨b.val+i.val,by have := i.isLt; omega⟩
  let ds := (List.finRange h).map f
  have sorted : ds.Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt; simpa [ds,f,Fin.lt_def] using lt
  have all := count_blocks _ large x b xb G (tiny ▸ bound) four M c ms legal (crowd x b tiny cut xb) blockBudget fits ds sorted
    (fun i hi => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi; change b.val ≤ b.val+j.val; omega)
    (fun i _ => allMoved i)
  simpa [ds] using all



/-- Concrete path form of the large-disk count used at both levels. -/
theorem phase_count (v n G M : Nat) (large : 4000 ≤ v+3) (level : tet (v+3) ≤ n)
    (bound : EssentialLowerBound (tet v) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (budget : ms.length ≤ 21*2^(v+3)*(v+3)) (fits : ms.length ≤ M*G) :
    3*(v+3)^2/8 ≤ M*((v+3)+(v+3)/10) := by
  let h := 3*(v+3)^2/8
  have diff : tet (v+3)=tet (v+1)+(v+3)^2 := two_level_difference (v+1)
  have low := tet_mono (show v ≤ v+1 by omega)
  have pos := tet_mono (show 1 ≤ v by omega)
  change 1 ≤ tet v at pos
  have sq := Nat.mul_le_mul_right (v+3) large
  have room : h+tet v ≤ n := by dsimp [h]; omega
  have hp : 0 < h := by dsimp [h]; rw [Nat.pow_two]; omega
  apply count_large (v+3) n (tet v) h G M large pos hp room bound four c ms legal allMoved
    (Nat.le_trans (Nat.min_le_left ..) budget) fits
  intro x b tiny cut _
  apply steps_from_splits
  intro left a right e big P
  subst ms
  exact many_outside v large level x b tiny cut c left right a legal big allMoved budget smaller P

/-- Count the largest h disks in blocks of G moves using a supplied
lower bound on the cost of a retained tower at every large move. -/
theorem phase_count_of_cost (L v n h D G M : Nat) (large : 4000 ≤ L)
    (tp : 0 < tet v) (hp : 0 < h) (room : h+tet v ≤ n)
    (price : ∀ y, y ≤ tri (L+8) → 0 < n-h-y ∧
      2*(D+(frameFive (tet v)+8*(v+1)*2^v)) < frameFive (n-h-y)+1)
    (smallBlocks : G ≤ 21*2^L*L) (bound : EssentialLowerBound (tet v) 5 (G+1))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (c : Board n 5) (ms : List (Move n 5)) (legal : LegalPath c ms) (allMoved : ∀ i, Visits ms i)
    (budget : ms.length ≤ D) (fits : ms.length ≤ M*G) : h ≤ M*(L+L/10) := by
  apply count_large L n (tet v) h G M large tp hp room bound four c ms legal allMoved
    (Nat.le_trans (Nat.min_le_right ..) smallBlocks) fits
  intro x b tiny cut top
  apply steps_from_splits
  intro left a right e big P
  subst ms
  apply outside_of_retained_cost x b tiny _ c left right a legal big allMoved budget smaller P _ top
  rwa [show b.val=n-h by omega]


private theorem excess_disks (L : Nat) (large : 4050 ≤ L) :
    1366*(L+L/10) < 3*L^2/8 := by
  have square := Nat.mul_le_mul_right L large
  rw [Nat.pow_two]; omega

/-- The saturated-case bootstrap. Only the four-peg essential bound, the
five-peg seed six levels below L, and tower induction through n are inputs. -/
theorem two_stage_essential (L n : Nat) (large : 4053 ≤ L) (level : tet L ≤ n)
    (smaller : ∀ k, k ≤ n → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12))) :
    EssentialLowerBound n 5 (21*2^L*L+1) := by
  let v := L-6
  have lv : L=v+6 := by dsimp [v]; omega
  have vg : 4047 ≤ v := by omega
  let a := 2^(v-6)
  let G := (v-1)*a-1
  have ap : 0 < a := Nat.two_pow_pos _
  have positive := Nat.mul_pos (show 0 < v-1 by omega) ap
  have seed' : EssentialLowerBound (tet v) 5 (G+1) := by
    have eq : G+1=(L-7)*2^(L-12) := by
      rw [show L-7=v-1 by omega,show L-12=v-6 by omega]
      change (v-1)*a-1+1=(v-1)*a
      omega
    rwa [eq]
  have middleLevel : tet (v+3) ≤ n := Nat.le_trans (tet_mono (by omega)) level
  let S := 2^v*(v+3)
  have mid : EssentialLowerBound (tet (v+3)) 5 (S+1) := by
    intro c ms legal hit
    apply Nat.le_of_not_gt
    intro short
    have fit : S ≤ 66*G := by
      have pv : 2^v=a*64 := by
        calc
          2^v = 2^((v-6)+6) := by rw [show v-6+6=v by omega]
          _ = _ := Nat.pow_add ..
      have factor : 64*(v+3)+66 ≤ 66*(v-1) := by omega
      have mul := Nat.mul_le_mul_right a factor
      have finish : S = (64*(v+3))*a := by dsimp [S]; rw [pv]; ac_rfl
      rw [finish]
      dsimp [G]
      rw [Nat.add_mul] at mul
      rw [Nat.mul_assoc 66 (v-1)] at mul
      omega
    have budget : S ≤ 21*2^(v+3)*(v+3) := by
      have growth := Nat.pow_le_pow_right (by decide : 0 < 2) (show v ≤ v+3 by omega)
      exact Nat.mul_le_mul_right _ (show 2^v ≤ 21*2^(v+3) by omega)
    have count := phase_count v (tet (v+3)) G 66 (by omega) (Nat.le_refl _) seed' four
      (fun k hk => smaller k (Nat.le_trans hk middleLevel)) c ms legal hit (by omega) (by omega)
    have tooMany := excess_disks (v+3) (by omega)
    omega
  intro c ms legal hit
  apply Nat.le_of_not_gt
  intro short
  have fit : 21*2^L*L ≤ 1366*S := by
    have coeff : 1344*(v+6) ≤ 1366*(v+3) := by omega
    have mul := Nat.mul_le_mul_right (2^v) coeff
    calc
      21*2^L*L = (1344*(v+6))*2^v := by
        rw [lv,Nat.pow_add]; change 21*(2^v*64)*(v+6)=((21*64)*(v+6))*2^v; ac_rfl
      _ ≤ (1366*(v+3))*2^v := mul
      _ = 1366*S := by dsimp [S]; ac_rfl
  have l' : v+3+3=L := by omega
  have count := phase_count (v+3) n S 1366 (by omega) (l' ▸ level) mid four smaller
    c ms legal hit (l' ▸ (show ms.length ≤ 21*2^L*L by omega)) (by omega)
  rw [l'] at count
  have tooMany := excess_disks L (by omega)
  omega

/-- The first-departure tail in an evacuation must spend more than the
saturated-case budget on the smaller disks alone. -/
theorem after_departure_exceeds_budget (L : Nat) (large : 4096 ≤ L) (src dst : Fin 5)
    (b : Fin n) (level : tet L ≤ b.val)
    (smaller : ∀ k, k ≤ b.val → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12)))
    (xs ys : List (Move n 5)) (first : ∀ m ∈ xs, m.1 ≠ b)
    (legal : LegalPath (fun _ => src) (xs++(b,dst)::ys))
    (bottom : ∀ i, ∃ d, b ≤ d ∧
      run (fun _ => src) (xs++(b,dst)::ys) d = run (fun _ => src) (xs++(b,dst)::ys) i) :
    21*2^L*L < (belowMoves b ys).length :=
  after_departure_lower_bound src dst b xs ys _ (two_stage_essential L _ (by omega) level smaller four seed)
    first legal bottom


/-- Once k < 20 L, the first-departure argument excludes the short
evacuation itself. Here n counts the disks being evacuated, hence the
corresponding full transfer has n+1 disks and k=n-(b.val+1). -/
theorem few_large_evacuation (L : Nat) (large : 4096 ≤ L) (b : Fin n)
    (level : tet L ≤ b.val) (endLevel : b.val < tet (L+1)) (few : n-(b.val+1) < 20*L)
    (smaller : ∀ k, k ≤ b.val+1 → TowerLowerBound k 5 (frameFive k))
    (four : ∀ y, 3 ≤ y → EssentialLowerBound y 4 ((frameFour y+7)/4))
    (seed : EssentialLowerBound (tet (L-6)) 5 ((L-7)*2^(L-12)))
    (src : Fin 5) (ms : List (Move n 5)) (legal : LegalPath (fun _ => src) ms)
    (cleared : run (fun _ => src) ms b ≠ src)
    (bottom : ∀ i, ∃ d, b ≤ d ∧ run (fun _ => src) ms d = run (fun _ => src) ms i) :
    frameFive (n+1) ≤ 2*ms.length+1 := by
  have visits : Visits ms b := by
    apply Classical.byContradiction
    intro no
    exact cleared (run_stationary _ b ms (fun a ha e => no ⟨a,ha,e⟩))
  obtain ⟨xs,dst,ys,rfl,first⟩ := first_disk_move b ms visits
  have tail := after_departure_exceeds_budget L large src dst b level
    (fun k hk => smaller k (by omega)) four seed xs ys first legal bottom
  have tailLen := belowMoves_length_le b ys
  have start := (legalPath_append ..).mp legal
  have before : LegalPath (fun _ => src) (xs++[(b,dst)]) :=
    (legalPath_append ..).mpr ⟨start.1,start.2.1,trivial⟩
  obtain ⟨Q,l,ne,path,cost⟩ := first_departure_charged b src _ before
    ⟨(b,dst),by simp,rfl⟩ (fun _ => true) (by simp)
  have tower := tower_bound_at_evacuation ne path (smaller (b.val+1) (Nat.le_refl _))
  simp at cost
  have k : n-b.val ≤ 20*L := by have := b.isLt; omega
  have width : 20*L ≤ tri (L+2) := by
    have := Nat.mul_le_mul_right L large
    simp only [tri,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  have last : n+1 ≤ tet (L+2) := by change n+1 ≤ tet (L+1)+tri (L+2); omega
  have slope (j : Nat) (lo : tet j ≤ n+1) (hi : n+1 ≤ tet (j+1)) :
      frameFive (n+1) ≤ frameFive (b.val+1)+2^j*(n-b.val) := by
    change n+1 ≤ tet j+tri (j+1) at hi
    have s := five_slope (j := j) (r := n+1) (e := n+1-tet j) (y := n-b.val)
      (by omega) (by omega) (by omega)
    rwa [show n+1-(n-b.val)=b.val+1 by have := b.isLt; omega] at s
  have frame : frameFive (n+1) ≤ frameFive (b.val+1)+2^(L+1)*(n-b.val) := by
    by_cases next : tet (L+1) ≤ n+1
    · exact slope (L+1) next last
    · have s := slope L (by have := b.isLt; omega) (by omega)
      have grow := Nat.mul_le_mul_right (n-b.val)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L))
      exact Nat.le_trans s (Nat.add_le_add_left grow _)
  have allowance := Nat.mul_le_mul_left (2^(L+1)) k
  have eq : 2^(L+1)*(20*L)=40*(2^L*L) := by
    rw [Nat.pow_succ]; change (2^L*2)*(20*L)=(2*20)*(2^L*L); ac_rfl
  rw [eq] at allowance
  rw [Nat.mul_assoc 21] at tail
  simp only [List.length_append,List.length_cons]
  omega

end Hanoi.Essential
