module

public import HanoiReplayGates
public import HanoiReplayGeneral
public import HanoiTowerClip

@[expose] public section

/-! Supporting lines, local replay lemmas, and consequences of weight doubling.
The exponent is the first argument of cap. HanoiIntervalUpgrade proves
the doubling step. HanoiAllExact applies it to both minima. -/
namespace Hanoi.Replay.AllPegWitness
open Essential Propagation General Gates

def cap : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | t+1, a+1 => cap (t+1) a + 2*cap t (a+1) + a

@[simp] theorem one (t : Nat) : cap t 1 = 0 := by
  induction t with
  | zero => simp [cap]
  | succ t ih => rw [cap,cap,ih]

theorem two (t : Nat) : cap t 2 + 1 = 2^t := by
  induction t with
  | zero => simp [cap]
  | succ t ih =>
    rw [cap,one,Nat.pow_succ]
    change 0 + 2*cap t 2 + 1 + 1 = _
    omega

theorem second (t a : Nat) :
    cap (t+1) (a+2) + cap (t+1) a + 2*cap t (a+1) =
    2*cap (t+1) (a+1) + 2*cap t (a+2) + 1 := by
  rw [cap,cap]
  rw [show a+1+1 = a+2 by rfl]
  omega

theorem agree (i t : Nat) : cap (t+1) (i+3) = General.K i t := by
  induction i generalizing t with
  | zero =>
    induction t with
    | zero => simp [cap,General.K,threeDeficit]
    | succ t ih =>
      have eq := two (t+1+1)
      rw [Nat.pow_succ 2 (t+1)] at eq
      rw [cap,ih,General.K,General.K,threeDeficit]
      change cap (t+1+1) 2 + 2*threeDeficit t + 2 = _
      omega
  | succ i lower =>
    induction t with
    | zero =>
      rw [cap,lower,seed,seed,show i+1+2 = i+2+1 by rfl,IntervalBound.tri_succ (i+2)]
      simp only [cap]
      omega
    | succ t ih =>
      rw [cap,lower,ih,General.K]; omega

variable {p n m a t : Nat}

private theorem active_path {n p f : Nat} (path : ChangingPath n p f) (hole : Fin p) :
    ∃ (c : Board n p) (xs : List (Move n p)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length ≤ f := by
  obtain ⟨c,d,_,moved,ms,legal,last,cost⟩ := path hole
  refine ⟨c,ms,legal,?_,cost⟩
  intro i
  by_cases h : Visits ms i
  · exact h
  · have idle := run_stationary c i ms (fun m hm eq => h ⟨m,hm,eq⟩)
    rw [last] at idle
    exact False.elim (moved i idle.symm)

/-- Lemma 2 in the direction needed for discarding a witness. No optimality input. -/
theorem supply (t a : Nat) :
    ∃ (n : Nat) (c : Board n a) (xs : List (Move n a)), LegalPath c xs ∧ (∀ i, Visits xs i) ∧
      xs.length + cap t a ≤ 2^t*n := by
  by_cases easy : cap t a = 0
  · exact ⟨0,fun i => Fin.elim0 i,[],trivial,fun i => Fin.elim0 i,by simp [easy]⟩
  cases t with
  | zero => exact False.elim (easy (by simp [cap]))
  | succ t =>
    match a with
    | 0 => exact False.elim (easy (by simp [cap]))
    | 1 => exact False.elim (easy (one _))
    | 2 =>
      refine ⟨1,fun _ => 0,[(0,1)],⟨⟨by decide,fun i h => by omega⟩,trivial⟩,
        fun i => ⟨_,List.mem_cons_self,by omega⟩,?_⟩
      simp only [List.length_cons,List.length_nil,Nat.mul_one]
      have := two (t+1)
      omega
    | i+3 =>
      obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) 0 (Nat.zero_le _)
      obtain ⟨c,xs,leg,all,lo⟩ := active_path path ⟨0, by omega⟩
      refine ⟨_,c,xs,leg,all,?_⟩
      have eq := exact_constant i t
      rw [scale] at eq
      simp only [cost, Nat.mul_zero, Nat.add_zero] at up
      rw [agree]
      change xs.length + General.K i t ≤ 2^(t+1)*start i (t+3)
      change 4*f+1 ≤ base i (t+3)+2*(i+3) at up
      omega

variable {c : Board n p} {d : Board m p} {xs : List (Move n p)} {ys : List (Move m p)}
  {D : Mask p} {R W U V : Request p}

/-- Deleting observations preserves every witness move, even those after the last request. -/
theorem thin (rd : Reads c xs R V) (sub : U.Sublist R) : ∃ Z, Reads c xs U Z := by
  induction rd generalizing U with
  | done => cases sub; exact ⟨_,.done _⟩
  | move leg _ ih =>
    obtain ⟨_,hz⟩ := ih sub
    exact ⟨_,.move leg hz⟩
  | see free _ ih =>
    cases sub with
    | cons _ h => exact ih h
    | cons_cons _ h =>
      obtain ⟨_,hz⟩ := ih h
      exact ⟨_,.see free hz⟩

def StartsOff (D : Mask p) (c : Board n p) := ∀ i, ¬ D (c i)

/-- Section 4: the new witness still starts off the shared pegs, reads
the retained real requests, and activates all disks of both layers. -/
theorem fold_witness (saved : Reads c xs R V) (sub : U.Sublist R)
    (live : Reads d ys W U) (s₁ : StartsOff D c) (s₂ : StartsOff D d)
    (all₁ : ∀ i, Visits xs i) (all₂ : ∀ i, Visits ys i) :
    ∃ zs Z, Reads (stack c d) zs W Z ∧ StartsOff D (stack c d) ∧
       (∀ i, Visits zs i) ∧ zs.length = xs.length + ys.length := by
  obtain ⟨_,lo⟩ := thin saved sub
  obtain ⟨z,rd,⟨len,l,r⟩,_⟩ := Gates.merge lo live
  refine ⟨z,_,rd,?_,?_,len⟩
  · intro i
    induction i using Fin.addCases with
    | left i => simpa using s₁ i
    | right i => simpa using s₂ i
  · intro i
    induction i using Fin.addCases with
    | left i => exact (l i).mpr (all₁ i)
    | right i => exact (r i).mpr (all₂ i)

/-- Equation (9), with the negative adjustment moved across the inequality. -/
theorem fold_bound (old : Support p (2^t) (cap t p))
    (saved : Reads c xs R V) (sub : U.Sublist R) (live : Reads d ys W U)
    (all₁ : ∀ i, Visits xs i) (all₂ : ∀ i, Visits ys i) :
    2^t*n + 2^t*m ≤ xs.length + ys.length + cap t p := by
  obtain ⟨zs,_,rd,_,all,len⟩ := fold_witness (D := fun _ => False) saved sub live
    (fun _ => id) (fun _ => id) all₁ all₂
  have h := old _ _ rd.legal all
  rwa [Nat.mul_add,len] at h

/-- The idle witness disks can clear the entire initial large path on the omitted pegs. -/
private theorem prepend_reads (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (off : ∀ i j, c i ≠ f j) (leg : LegalPath c xs)
    {b : Board m a} {us : List (Move m a)} (hi : LegalPath b us) :
    ∃ vs A B, Reads (f ∘ b) vs [] A ∧ Reads c xs A B ∧
      vs.length = us.length ∧ (∀ i, Visits us i → Visits vs i) := by
  induction us generalizing b with
  | nil =>
    obtain ⟨_,rd⟩ := (no_requests _ _).mpr leg
    exact ⟨[],[],_,.done _,rd,rfl,fun _ h => by simp [Visits] at h⟩
  | cons u us ih =>
    obtain ⟨i,y⟩ := u
    obtain ⟨vs,A,B,r,s,len,hit⟩ := ih hi.2
    have eq : f ∘ place b i y = place (f ∘ b) i (f y) := by
      funext j; by_cases h : j=i <;> simp [place,h]
    rw [eq] at r
    have ok : Legal (f ∘ b) (i,f y) := by
      refine ⟨fun h => hi.1.1 (inj _ _ h),?_⟩
      intro j lt
      have h := hi.1.2 j lt
      exact ⟨fun e => h.1 (inj _ _ e),fun e => h.2 (inj _ _ e)⟩
    refine ⟨_,_,_,.move ok r,.see ?_ s,by simp [len],?_⟩
    · intro j e
      exact e.elim (off j _) (off j _)
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp id (hit j)

/-- Equation (10). The omitted pegs can support an independent earlier
path. Only the previous weight on the full local board enters the bound. -/
theorem discard (old : Support p (2^t) (cap t p))
    (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (off : ∀ i j, c i ≠ f j) (leg : LegalPath c xs) (all : ∀ i, Visits xs i) :
    2^t*n + cap t a ≤ xs.length + cap t p := by
  obtain ⟨_,b,us,ok,act,pay⟩ := supply t a
  obtain ⟨vs,A,B,r,s,len,hit⟩ := prepend_reads f inj off leg ok
  have h := fold_bound old s (.refl A) r all (fun i => hit i (act i))
  omega

/-- Equation (13). L and R are the v-weighted counts, l and r are the
selected lengths. B and D can be negative. The outer intersections cancel. -/
theorem split_balance (t a : Nat) (L R l r c B D : Int)
    (overlap : l+r ≤ c+1) :
    L+R-c+B+D-cap (t+1) (a+2) ≤
      (B+L-l-cap t (a+2)+cap t (a+1)) + (D+R-r-cap t (a+2)+cap t (a+1))
        - 2*(cap (t+1) (a+1) : Int) + cap (t+1) a := by
  have h := second t a
  omega

theorem leaf (t a : Nat) (L R l r c B D : Int)
    (left : B+L-l ≤ cap t (a+2)) (right : D+R-r ≤ cap t (a+2))
    (overlap : l+r ≤ c+1) :
    L+R-c+B+D + cap (t+1) (a+1) ≤ cap (t+1) (a+2) := by
  have h : cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2) + (a+1) := by
    rw [cap]
  omega

/-- The induction step on the exponent, proved in HanoiIntervalUpgrade. -/
def Upgrade : Prop :=
  ∀ t, (∀ a, Support a (2^t) (cap t a)) → ∀ a, Support a (2^(t+1)) (cap (t+1) a)

theorem lines (hyp : Upgrade) (t a : Nat) : Support a (2^t) (cap t a) := by
  induction t generalizing a with
  | zero =>
    intro n c xs leg all
    simpa [cap] using Grosu.disk_count n a c xs leg all
  | succ t ih => exact hyp t ih a

theorem cell_bound (hyp : Upgrade) (i t e : Nat) :
    EssentialLowerBound (start i (t+3)+e) (i+3) ((cost i (t+3) e+2*i+8)/4) := by
  intro c xs leg all
  have h := lines hyp (t+1) (i+3) c xs leg all
  rw [agree,Nat.mul_add] at h
  have he := exact_constant i t
  rw [scale] at he
  rw [cost,scale]
  omega

theorem tower (hyp : Upgrade) (i n : Nat) :
    Plan i n (distance i n) ∧ (∀ f, Plan i n f → distance i n ≤ f) ∧
      TowerLowerBound n (i+3) (distance i n) := by
  refine ⟨?_,fun _ plan => (distance_spec ..).2 _ plan.transfer,tower_lower _ _⟩
  by_cases low : n ≤ IntervalBound.tri (i+2)
  · obtain ⟨l,e,rfl,room,eq⟩ := optimal_through_pairs i n low
    rw [eq]
    exact cell_plan i l e room
  have ⟨_,_,_,_,size,_⟩ := early_levels i
  have next : start i 3 = start i 2 + width i 2 := next_start i 2
  obtain ⟨t,e,rfl,lt⟩ := cell_exists i n (by omega)
  have room := Nat.le_of_lt lt
  have eq := tower_of_sharp_essential i (t+1) e _ room (cell_bound hyp i t e)
    (by rw [show t+1+2=t+3 by omega]; omega)
  rw [eq]
  exact cell_plan _ _ _ room

private theorem small (m p : Nat) (room : m < p) : ChangingPath m p m := by
  induction m generalizing p with
  | zero =>
    intro hole
    let c : Board 0 p := fun i => Fin.elim0 i
    exact ⟨c,c,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Reach.refl _⟩
  | succ m ih =>
    cases p with
    | zero => omega
    | succ p =>
      let P : Fin (p+1) := ⟨0,by omega⟩
      let Q : Fin (p+1) := ⟨1,by omega⟩
      have ev : EvacuationLength 0 P Q 0 := ⟨[],trivial,fun i => Fin.elim0 i,rfl⟩
      simpa [Nat.one_add] using changing_extend (ih p (by omega)) (by simp [P,Q]) ev

theorem gamma (hyp : Upgrade) (i n : Nat) :
    ∃ f, (if n < i+2 then f=n else 4*f = distance i n + 2*i+5) ∧
      (∃ (c : Board n (i+3)) (xs : List (Move n (i+3))),
        LegalPath c xs ∧ (∀ j, Visits xs j) ∧ xs.length = f) ∧
      EssentialLowerBound n (i+3) f := by
  suffices ∃ f, (if n < i+2 then f=n else 4*f = distance i n + 2*i+5) ∧
      ChangingPath n (i+3) f ∧ EssentialLowerBound n (i+3) f by
    obtain ⟨f,eq,path,lo⟩ := this
    obtain ⟨c,xs,leg,all,len⟩ := active_path path ⟨0,by omega⟩
    exact ⟨f,eq,⟨c,xs,leg,all,Nat.le_antisymm len (lo c xs leg all)⟩,lo⟩
  split
  next h => exact ⟨_,rfl,small _ _ (by omega),Grosu.disk_count n _⟩
  next h =>
    obtain ⟨_,_,s,b,_,_⟩ := early_levels i
    obtain ⟨t,e,rfl,lt⟩ := cell_exists i n (by omega)
    have room := Nat.le_of_lt lt
    cases t with
    | zero =>
      obtain ⟨low,path⟩ := essential_level_two i e room
      have val : cost i 2 e + 2*i+5 = 4*(start i 2+e) := by
        rw [cost,b,s,show (2:Nat)^2=4 by decide]; omega
      have eq := same_cell i 2 e _ room low (by omega)
      exact ⟨_,by rw [eq]; exact val.symm,path,low⟩
    | succ t =>
      obtain ⟨f,path,up⟩ := essential_frame_upper i (t+1) e room
      have lo := cell_bound hyp i t e
      have := path.lower_le ⟨0,by omega⟩ lo
      change 4*f+1 ≤ cost i (t+3) e+2*(i+3) at up
      have eq : f = (cost i (t+3) e+2*i+8)/4 := by omega
      have dist := same_cell i (t+3) e _ room lo (by omega)
      exact ⟨f,by rw [dist]; omega,path,eq.symm ▸ lo⟩


end Hanoi.Replay.AllPegWitness

namespace Hanoi.Replay.AllPegWitness.Prepared
open Essential Gates

variable {p a t n : Nat} {D E S : Mask p} {A R W U V : Request p} {b : Int}
  {c : Board n p} {xs : List (Move n p)}

def Within (D : Mask p) (A : Request p) : Prop :=
  ∀ M ∈ A, ∀ x, M x → D x

/-- Any preliminary moves on D are allowed but included in the length.
The fee b can be negative. The extremal formulation does not need a maximum. -/
def Limit (t : Nat) (D : Mask p) (W : Request p) (b : Int) : Prop :=
  ∀ (A : Request p), Within D A → ∀ (U : Request p), U.Sublist (A ++ W) →
    ∀ n l, Emits n [] U l → ((2^t*n : Nat) : Int) ≤ l + b

theorem weaken (old : Limit t D R b) (sub : W.Sublist R) : Limit t D W b :=
  fun A ok U inc => old A ok U (inc.trans (sub.append_left A))

/-- Old private pegs are disjoint from the absorbed segment. -/
theorem absorb (old : Limit t D W b) (smaller : ∀ x, E x → D x)
    (prep : Within D R) : Limit t E (R ++ W) b := by
  intro A ok U inc
  rw [← List.append_assoc] at inc
  refine old (A++R) ?_ U inc
  intro M h x hx
  rcases List.mem_append.mp h with l | r
  · exact smaller _ (ok M l x hx)
  · exact prep M r x hx

theorem wait_on (rr : Reads c xs W V) (start : StartsOff D c)
    (ok : Within D A) : Reads c xs (A++W) (A++V) := by
  induction A with
  | nil => exact rr
  | cons M A ih =>
    refine .see (fun i h => start i (ok M List.mem_cons_self _ h)) ?_
    exact ih (fun N mem => ok N (List.mem_cons_of_mem M mem))

/-- Subselect real observations while keeping every recorded move in order. -/
theorem select_reads (rd : Reads c xs R V) (sub : U.Sublist R) :
    ∃ Z, Reads c xs U Z ∧ Z.Sublist V := by
  induction rd generalizing U with
  | done => cases sub; exact ⟨_,.done _,.refl _⟩
  | move leg _ ih =>
    obtain ⟨_,hz,inc⟩ := ih sub
    exact ⟨_,.move leg hz,inc.cons₂ _⟩
  | see free _ ih =>
    cases sub with
    | cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,hz,inc.cons _⟩
    | cons_cons _ h =>
      obtain ⟨_,hz,inc⟩ := ih h
      exact ⟨_,.see free hz,inc.cons₂ _⟩

/-- Put the recorded disks BELOW the replay in size order. The prefix on
the shared pegs is untouched, and no larger auxiliary board is introduced. -/
theorem split_limit (old : Limit t D R b)
    (rd : Reads c xs W V) (sub : V.Sublist R) (start : StartsOff D c)
    (all : ∀ i, Visits xs i) :
    Limit t D W (b - ((2^t*n : Nat) : Int) + xs.length) := by
  intro A ok U inc m l replay
  obtain ⟨d,ys,hi,hits,rfl⟩ := replay
  obtain ⟨Z,lo,keep⟩ := select_reads (wait_on rd start ok) inc
  obtain ⟨zs,merged,⟨len,left,right⟩,_⟩ := Gates.merge lo hi
  have active : ∀ i, Visits zs i := by
    intro i
    induction i using Fin.addCases with
    | left i => exact (left i).mpr (all i)
    | right i => exact (right i).mpr (hits i)
  have h := old A ok Z (keep.trans (sub.append_left A)) (n+m) zs.length
    ⟨_,_,merged,active,rfl⟩
  rw [Nat.mul_add,len] at h
  omega

/-- The recorded prefix alone also bounds the terminal contribution. -/
theorem terminal (old : Limit t D R b) (rd : Reads c xs [] V)
    (sub : V.Sublist R) (all : ∀ i, Visits xs i) :
    ((2^t*n : Nat) : Int) ≤ xs.length + b :=
  old [] (by simp [Within]) V sub n _ ⟨_,xs,rd,all,rfl⟩

private theorem within_iff (rd : Reads c xs [] V) :
    Within S V ↔ ∀ e ∈ word c xs, S e.1 ∧ S e.2 := by
  induction xs generalizing c V with
  | nil => cases rd; simp [Within,word]
  | cons z xs ih =>
    obtain ⟨i,y⟩ := z
    cases rd with
    | move leg tail =>
      have step : (S (edge (c i) y).1 ∧ S (edge (c i) y).2) ↔ (S (c i) ∧ S y) := by
        unfold edge; split <;> simp [and_comm]
      rw [word,List.forall_mem_cons,step,← ih tail]
      unfold Within
      rw [List.forall_mem_cons]
      simp [ends,or_imp,forall_and]

/-- Equip a new side with zero correction. f numbers S by local pegs. -/
theorem initial_limit (old : Support a (2^t) (cap t a))
    (f : Fin p → Fin a) (inj : ∀ x y, S x → S y → f x = f y → x = y)
    (inc : ∀ x, D x → S x) (rangeW : Within S W) :
    Limit t D W (cap t a) := by
  intro A ok U sub n l replay
  obtain ⟨c,xs,rd,all,rfl⟩ := replay
  have inS : Within S U := by
    intro M h x hx
    rcases List.mem_append.mp (sub.subset h) with m | m
    · exact inc _ (ok M m x hx)
    · exact rangeW M m x hx
  have edges := (within_iff rd).mp inS
  have away : ∀ P, ¬S P → Avoids P (word c xs) := by
    intro P out e m
    obtain ⟨u,v⟩ := edges e m
    exact ⟨fun eq => out (eq ▸ u),fun eq => out (eq ▸ v)⟩
  have initS : ∀ i, S (c i) :=
    fun i => Classical.byContradiction fun h => (away _ h).start (all i) rfl
  have destS : ∀ z ∈ xs, S z.2 :=
    fun z m => Classical.byContradiction fun h => (away _ h).dests z m rfl
  obtain ⟨ys,leg,_,letters,hit⟩ := relabel f S inj c xs rd.legal initS destS
  have h := old _ _ leg (fun i => hit _ (all i))
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega

/-- A swallowed child has a nonpositive correction, as its entire
board is available for preliminary moves. -/
theorem absorbed (lim : Limit t D W b)
    (f : Fin a → Fin p) (inj : ∀ i j, f i = f j → i = j)
    (inside : ∀ i, D (f i)) : (cap t a : Int) ≤ b := by
  obtain ⟨n,c,xs,leg,all,pay⟩ := supply t a
  obtain ⟨ys,ok,_,letters,hit⟩ := relabel f (fun _ => True) (fun i j _ _ => inj i j)
    c xs leg (fun _ => trivial) (fun _ _ => trivial)
  obtain ⟨A,rd⟩ := (no_requests _ _).mpr ok
  have typed : Within D A := by
    rw [within_iff rd,letters]
    intro e he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
    unfold renameEdge edge
    split <;> exact ⟨inside _,inside _⟩
  have h := lim A typed A (List.sublist_append_left ..) n ys.length
    ⟨_,ys,rd,fun i => hit i (all i),rfl⟩
  have len := congrArg List.length letters
  simp only [length_word,List.length_map] at len
  omega

/-- General constants in the two-interval application, including p=3. -/
theorem pair_constant (t a : Nat) :
    2*cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2)
      + (cap (t+1) (a+2) + (a+1)) := by
  have h : cap (t+1) (a+2) = cap (t+1) (a+1) + 2*cap t (a+2) + (a+1) := by
    rw [cap]
  omega

/-- The two different constants in the seven-peg application. -/
theorem seven_values :
    2*cap 3 6 = cap 3 5 + 2*cap 2 6 + 370 ∧
    cap 3 7 + cap 3 5 = 2*cap 3 6 + 97 := by
  simp [cap]

end Hanoi.Replay.AllPegWitness.Prepared
