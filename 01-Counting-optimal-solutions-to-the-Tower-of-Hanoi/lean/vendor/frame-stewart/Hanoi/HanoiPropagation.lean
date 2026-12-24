module

public import HanoiGrosuFour

@[expose] public section

/-! Propagation of savings in legal tower transfers across peg counts
and Frame–Stewart levels. The first coordinate counts pegs beyond three. -/
namespace Hanoi.Propagation

def width : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, l+1 => width (i+1) l + width i (l+1)

def start : Nat → Nat → Nat
  | 0, l => l
  | _+1, 0 => 0
  | i+1, l+1 => start (i+1) l + start i (l+1)

def base : Nat → Nat → Nat
  | 0, l => 2^l-1
  | _+1, 0 => 0
  | i+1, l+1 => 2*base (i+1) l + base i (l+1)

def cost (i l e : Nat) := base i l + 2^l*e

private theorem cost_split (i l s t : Nat) :
    cost (i+1) (l+1) (s+t) = 2*cost (i+1) l s + cost i (l+1) t := by
  simp only [cost,base,Nat.mul_add,Nat.pow_succ]
  ac_rfl

def Towers (i n f : Nat) := ∀ a b : Fin (i+3), Reach (n := n) (fun _ => a) (fun _ => b) f

private theorem empty_tower (i : Nat) : Towers i 0 0 := by
  intro a b
  have eq : (fun _ : Fin 0 => a) = (fun _ => b) := funext (fun x => Fin.elim0 x)
  rw [eq]
  exact Reach.refl _

private theorem towers_split {i u k f g : Nat}
    (small : Towers (i+1) u f) (large : Towers i k g) : Towers (i+1) (u+k) (2*f+g) :=
  split_transfer (p := i+3) (by omega) small large

theorem feasible (i n : Nat) : Towers i n (2^n-1) := by
  induction i with
  | zero => exact three_transfer n
  | succ i ih => simpa using towers_split (empty_tower (i+1)) ih

/-- The least budget allowing a transfer for each pair of pegs. All
distinct pairs are equivalent under relabeling, and equal pairs cost zero. -/
noncomputable def distance (i n : Nat) :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose

theorem distance_spec (i n : Nat) :
    Towers i n (distance i n) ∧ ∀ f, Towers i n f → distance i n ≤ f :=
  (least_witness (A := Towers i n) ⟨_,feasible i n⟩).choose_spec

theorem tower_lower (i n : Nat) : TowerLowerBound n (i+3) (distance i n) := by
  intro a b ne ms legal last
  exact (distance_spec i n).2 ms.length
    (transfer_on_any_pair ne ⟨ms,legal,last,Nat.le_refl _⟩)

/-- Split plans with a nonempty large tower, using i+3 pegs. -/
inductive Plan : Nat → Nat → Nat → Prop where
  | three (n : Nat) : Plan 0 n (2^n-1)
  | empty (i : Nat) : Plan (i+1) 0 0
  | split {i u k f g : Nat} (positive : 0 < k)
      (small : Plan (i+1) u f) (large : Plan i k g) : Plan (i+1) (u+k) (2*f+g)

theorem Plan.transfer {i n f : Nat} (plan : Plan i n f) : Towers i n f := by
  induction plan with
  | three n => exact three_transfer n
  | empty i => exact empty_tower _
  | split _ _ _ small large => exact towers_split small large

private theorem zero_plan (i : Nat) : Plan i 0 0 := by
  cases i with
  | zero => exact .three 0
  | succ i => exact .empty i

private theorem one_plan (i : Nat) : Plan i 1 1 := by
  induction i with
  | zero => exact .three 1
  | succ i ih => simpa using Plan.split (by decide : 0 < 1) (zero_plan (i+1)) ih

private theorem start_positive (i l : Nat) : 0 < start i (l+1) := by
  induction i with
  | zero => rw [start]; omega
  | succ i ih => rw [start]; omega

theorem cell_plan (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) := by
  induction i generalizing l e with
  | zero =>
    rw [width] at room
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · simpa [cost,base,start] using Plan.three l
    · have := Nat.two_pow_pos l
      have eq : cost 0 l 1 = 2^(l+1)-1 := by simp [cost,base,Nat.pow_succ]; omega
      rw [eq,start]; exact .three (l+1)
  | succ i lower =>
    induction l generalizing e with
    | zero =>
      rw [width] at room
      rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
      · simpa [start,cost,base] using zero_plan (i+1)
      · simpa [start,cost,base] using one_plan (i+1)
    | succ l previous =>
      let s := min e (width (i+1) l)
      let t := e-s
      have hs : s ≤ width (i+1) l := Nat.min_le_right ..
      have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [s,t]; omega
      have sum : e=s+t := by dsimp [s,t]; omega
      have h := Plan.split (by have := start_positive i l; omega : 0 < start i (l+1)+t)
        (previous s hs) (lower (l+1) t ht)
      rw [sum,cost_split]
      simpa only [start,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

private theorem plan_size {i n f : Nat} (plan : Plan i n f) : n ≤ f := by
  induction plan with
  | three n => simpa using FrameLevels.three_support 0 n
  | empty _ => exact Nat.le_refl _
  | split _ _ _ _ _ => omega

theorem plan_support (i l : Nat) {n f : Nat} (plan : Plan i n f) :
    base i l+2^l*n ≤ f+2^l*start i l := by
  induction i generalizing l n f with
  | zero =>
    cases plan with
    | three n => simpa only [start,base] using FrameLevels.three_support l n
  | succ i lower =>
    induction l generalizing n f with
    | zero => simpa [start,base] using plan_size plan
    | succ l previous =>
      cases plan with
      | empty =>
        simpa only [base,start,Nat.mul_zero,Nat.zero_add,Nat.add_zero] using
          FrameLevels.combine_support (previous (zero_plan (i+1))) (lower (l+1) (zero_plan i))
      | split _ small large =>
        simpa only [base,start] using FrameLevels.combine_support (previous small) (lower (l+1) large)

/-- The Pascal cell cost minimizes the general Frame–Stewart recurrence. -/
theorem optimal_split_cost (i l e : Nat) (room : e ≤ width i l) :
    Plan i (start i l+e) (cost i l e) ∧ ∀ f, Plan i (start i l+e) f → cost i l e ≤ f := by
  refine ⟨cell_plan i l e room, fun f plan => ?_⟩
  have h := plan_support i l plan
  rw [Nat.mul_add] at h
  unfold cost
  omega

/-- Exact number of moves saved over the affine FS cost. -/
noncomputable def gap (i l e : Nat) := cost i l e - distance i (start i l+e)

theorem gap_split {i l s t : Nat} (hs : s ≤ width (i+1) l) (ht : t ≤ width i (l+1)) :
    2*gap (i+1) l s + gap i (l+1) t ≤ gap (i+1) (l+1) (s+t) := by
  have left := (distance_spec _ _).2 _ (cell_plan _ _ _ hs).transfer
  have right := (distance_spec _ _).2 _ (cell_plan _ _ _ ht).transfer
  have bound := (distance_spec _ _).2 _
    (towers_split (i := i) (u := start (i+1) l+s) (k := start i (l+1)+t)
      (distance_spec ..).1 (distance_spec ..).1)
  have size : start (i+1) (l+1)+(s+t) =
      (start (i+1) l+s)+(start i (l+1)+t) := by rw [start]; omega
  simp only [gap,cost_split,size]
  omega

/-- In a cell of width W, prescribe the offset s in any k of the B
available copies of a cell of width w. x is the number of occupied
slots among those left free. Each prescribed copy saves at least d. -/
private structure Copies (W : Nat) (G : Nat → Nat) (w s d B : Nat) : Prop where
  fit : B*w ≤ W
  gain : ∀ k x, k ≤ B → k*w+x ≤ W → k*d ≤ G (k*s+x)

private theorem no_copies (W : Nat) (G : Nat → Nat) (w s d : Nat) :
    Copies W G w s d 0 := by
  refine ⟨by simp, ?_⟩
  intro k x count _
  have := Nat.eq_zero_of_le_zero count
  simp [this]

private theorem one_copy (G : Nat → Nat) (w s : Nat) : Copies w G w s (G s) 1 := by
  refine ⟨by simp, ?_⟩
  intro k x count room
  rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
  · simp
  · simp only [Nat.one_mul] at room ⊢
    have : x=0 := by omega
    simp [this]

private theorem double_copies {W w s d B : Nat} {G : Nat → Nat} (c : Copies W G w s d B) :
    Copies W (fun e => 2*G e) w s (2*d) B := by
  refine ⟨c.fit, fun k x count room => ?_⟩
  rw [Nat.mul_left_comm k 2 d]
  exact Nat.mul_le_mul_left 2 (c.gain k x count room)

private theorem add_copies {W V w s d A B : Nat} {F G H : Nat → Nat}
    (seed : s ≤ w) (left : Copies W F w s d A) (right : Copies V G w s d B)
    (split : ∀ x y, x ≤ W → y ≤ V → F x + G y ≤ H (x+y)) :
    Copies (W+V) H w s d (A+B) := by
  refine ⟨by rw [Nat.add_mul]; exact Nat.add_le_add left.fit right.fit, ?_⟩
  intro k x count room
  let j := min k A
  let h := k-j
  have ja : j ≤ A := Nat.min_le_right ..
  have hb : h ≤ B := by dsimp [j,h]; omega
  have kh : k=j+h := by dsimp [j,h]; omega
  have jw := Nat.le_trans (Nat.mul_le_mul_right w ja) left.fit
  have hw := Nat.le_trans (Nat.mul_le_mul_right w hb) right.fit
  let u := min x (W-j*w)
  let v := x-u
  have xu : x=u+v := by dsimp [u,v]; omega
  have ur : j*w+u ≤ W := by dsimp [u]; omega
  have vr : h*w+v ≤ V := by rw [kh,Nat.add_mul] at room; dsimp [v,u]; omega
  have bound := Nat.le_trans (Nat.add_le_add (left.gain j u ja ur) (right.gain h v hb vr))
    (split (j*s+u) (h*s+v)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left j seed) _) ur)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left h seed) _) vr))
  rw [kh,xu,Nat.add_mul,Nat.add_mul]
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using bound

private theorem cell_copies (i l s : Nat) (seed : s ≤ width (i+1) (l+1)) (a b : Nat) :
    Copies (width (i+1+a) (l+1+b)) (gap (i+1+a) (l+1+b))
      (width (i+1) (l+1)) s (2^b * gap (i+1) (l+1) s) (width a b) := by
  have wz (a : Nat) : width a 0=1 := by cases a <;> rw [width]
  have zw (b : Nat) : width 0 b=1 := by rw [width]
  have step (a b : Nat) : width (a+1) (b+1)=width (a+1) b+width a (b+1) := by rw [width]
  have doubleCost (b d : Nat) : 2^(b+1)*d = 2*(2^b*d) := by rw [Nat.pow_succ]; ac_rfl
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => simpa [width] using one_copy (gap (i+1) (l+1)) (width (i+1) (l+1)) s
    | succ b ih =>
      have h := add_copies seed (double_copies ih)
        (no_copies (width i (l+1+b+1)) (gap i (l+1+b+1)) _ _ _)
        (fun _ _ hs ht => gap_split hs ht)
      rw [Nat.add_zero, Nat.add_succ (l+1), step i (l+1+b), doubleCost, zw]
      simpa only [Nat.add_zero,zw] using h
  | succ a lower =>
    induction b with
    | zero =>
      have h := add_copies seed
        (no_copies (width (i+1+a+1) l) (fun x => 2*gap (i+1+a+1) l x) _ _ _)
        (lower 0) (fun _ _ hs ht => gap_split hs ht)
      rw [Nat.add_succ (i+1), Nat.add_zero (l+1), step (i+1+a) l, wz]
      simpa only [Nat.add_zero,Nat.zero_add,wz] using h
    | succ b previous =>
      have right := lower (b+1)
      rw [doubleCost] at right
      rw [Nat.add_succ (i+1),Nat.add_succ (l+1),step (i+1+a) (l+1+b),step a b,doubleCost]
      exact add_copies seed (double_copies previous) right (fun _ _ hs ht => gap_split hs ht)

/-- Finite propagation inequality. k seed copies use the same offset s.
The remaining x slots can be filled independently anywhere in the tree. -/
theorem propagate (i l s a b k x : Nat) (seed : s ≤ width (i+1) (l+1))
    (count : k ≤ width a b) (room : k*width (i+1) (l+1)+x ≤ width (i+1+a) (l+1+b)) :
    k*(2^b * gap (i+1) (l+1) s) ≤ gap (i+1+a) (l+1+b) (k*s+x) :=
  (cell_copies i l s seed a b).gain k x count room

/-- Half the copies fit at the midpoint, independently of the seed offset. -/
theorem midpoint_gap (i l s a b : Nat) (seed : s ≤ width (i+1) (l+1)) :
    (width a b / 2) * (2^b * gap (i+1) (l+1) s) ≤
      gap (i+1+a) (l+1+b) (width (i+1+a) (l+1+b) / 2) := by
  let B := width a b
  let k := B/2
  let w := width (i+1) (l+1)
  let W := width (i+1+a) (l+1+b)
  have c := cell_copies i l s seed a b
  have fit : B*w ≤ W := c.fit
  have twice : 2*k ≤ B := by dsimp [k]; omega
  have cap := Nat.le_trans (Nat.mul_le_mul_right w twice) fit
  rw [Nat.mul_assoc] at cap
  have used : k*s ≤ k*w := Nat.mul_le_mul_left k seed
  have mid : k*s+(W/2-k*s)=W/2 := by omega
  have h := c.gain k (W/2-k*s) (show k ≤ B by omega) (by change k*w+(W/2-k*s) ≤ W; omega)
  rwa [mid] at h

theorem width_pos (i l : Nat) : 0 < width i l := by
  induction i generalizing l with
  | zero => rw [width]; decide
  | succ i lower =>
    cases l with
    | zero => rw [width]; decide
    | succ l => rw [width]; have := lower (l+1); omega

/-- Exactness at one midpoint certifies every offset in each cell
strictly below it in both the peg and level coordinates. -/
theorem smaller_cell_of_exact_midpoint (i l s a b : Nat) (seed : s ≤ width (i+1) (l+1))
    (exactAt : gap (i+1+(a+1)) (l+1+(b+1)) (width (i+1+(a+1)) (l+1+(b+1))/2) = 0) :
    gap (i+1) (l+1) s = 0 := by
  have h := midpoint_gap i l s (a+1) (b+1) seed
  rw [exactAt] at h
  have copies : 2 ≤ width (a+1) (b+1) := by
    rw [width]; have := width_pos (a+1) b; have := width_pos a (b+1); omega
  rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero h) with impossible | inner
  · omega
  · exact (Nat.mul_eq_zero.mp inner).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))

/-- The sum of the offsets and of the savings over groups on 3 through
p pegs. Each group uses the same marginal-cost level l. -/
inductive GroupOffsets (l : Nat) : Nat → Nat → Nat → Prop where
  | three (s : Nat) (room : s ≤ width 0 l) : GroupOffsets l 0 s (gap 0 l s)
  | more {i t d : Nat} (older : GroupOffsets l i t d) (s : Nat) (room : s ≤ width (i+1) l) :
      GroupOffsets l (i+1) (s+t) (gap (i+1) l s+d)

/-- An evacuation budget obtained from the true minimum tower distance. -/
theorem evacuation_at_distance (i j : Nat) :
    ∃ (P Q : Fin (i+3)) (ms : List (Move j (i+3))), P ≠ Q ∧
      Shortest (fun q => q ≠ P ∧ q ≠ Q) (fun _ => P) ms ∧ 2*ms.length+1 ≤ distance i (j+1) := by
  let a : Fin (i+3) := ⟨0,by omega⟩
  let b : Fin (i+3) := ⟨1,by omega⟩
  obtain ⟨xs,hx,ex,price⟩ := (distance_spec i (j+1)).1 a b
  have fail : ¬ TowerLowerBound (j+1) (i+3) (distance i (j+1)+1) := by
    intro lower
    have := lower a b (by simp [a,b,Fin.ext_iff]) xs hx ex
    omega
  obtain ⟨P,Q,ms,ne,best,short⟩ := short_evacuation_of_tower_failure fail
  exact ⟨P,Q,ms,ne,best,by omega⟩

private theorem extend_by_distance {i n u f : Nat} (pos : 0 < u) (old : ChangingPath n (i+2) f) :
    ∃ g, ChangingPath (u+n) (i+3) g ∧ 2*g ≤ 2*f+1+distance i u := by
  cases u with
  | zero => omega
  | succ j =>
    obtain ⟨P,Q,ms,ne,best,price⟩ := evacuation_at_distance i j
    have ev : EvacuationLength j P Q ms.length := ⟨ms,best.legal,best.evacuated,rfl⟩
    exact ⟨_,by simpa only [Nat.add_right_comm] using changing_extend old ne ev,by omega⟩

/-- A genuine essential path with four times its length bounded by
the FS cost plus 2p-1 minus twice the total true tower savings. -/
theorem essential_upper_of_groups {l i e d : Nat} (groups : GroupOffsets (l+1) i e d) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧
      4*f+2*d+1 ≤ cost i (l+2) e+2*(i+3) := by
  induction groups with
  | three s room =>
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance (i := 0) (u := start 0 (l+1)+s)
      (by rw [start]; omega) changing_single
    have comp : cost 0 (l+2) s = 2*cost 0 (l+1) s+1 := by
      have pow := Nat.two_pow_pos (l+1)
      have two : 2^(l+2)*s=2*(2^(l+1)*s) := by rw [Nat.pow_succ 2 (l+1)]; ac_rfl
      simp only [cost,base]
      rw [two,Nat.pow_succ 2 (l+1)]; omega
    refine ⟨f,?_,?_⟩
    · simpa only [start,Nat.add_right_comm] using path
    · rw [comp]; unfold gap; omega
  | @more i t d older s room ih =>
    obtain ⟨a,old,paid⟩ := ih
    have trueBound := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
    obtain ⟨f,path,budget⟩ := extend_by_distance
      (i := i+1) (u := start (i+1) (l+1)+s) (by have := start_positive (i+1) l; omega) old
    refine ⟨f,?_,?_⟩
    · rw [start]
      simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path
    · rw [cost_split]
      change 4*f+2*(gap (i+1) (l+1) s+d)+1 ≤ 2*cost (i+1) (l+1) s+cost i (l+2) t+2*(i+1+3)
      have saved : gap (i+1) (l+1) s+distance (i+1) (start (i+1) (l+1)+s)=cost (i+1) (l+1) s :=
        Nat.sub_add_cancel trueBound
      omega

/-- A sharp essential-path lower bound forces the sum of all the
chosen tower savings to vanish. -/
theorem no_savings_of_essential_lower {l i e d G : Nat} (groups : GroupOffsets (l+1) i e d)
    (lower : EssentialLowerBound (start i (l+2)+e) (i+3) G)
    (sharp : cost i (l+2) e+2*(i+3) ≤ 4*G+1) : d=0 := by
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  have := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lower
  omega

private theorem offsets_cover (l i e : Nat) (room : e ≤ width i (l+1)) :
    ∃ d, GroupOffsets l i e d := by
  induction i generalizing e with
  | zero => exact ⟨_,.three e (by simpa only [width] using room)⟩
  | succ i smaller =>
    let s := min e (width (i+1) l)
    let t := e-s
    have ht : t ≤ width i (l+1) := by rw [width] at room; dsimp [t,s]; omega
    obtain ⟨d,old⟩ := smaller t ht
    have sum : s+t=e := by dsimp [s,t]; omega
    exact ⟨_,sum ▸ GroupOffsets.more old s (Nat.min_le_right ..)⟩

theorem essential_frame_upper (i l e : Nat) (room : e ≤ width i (l+2)) :
    ∃ f, ChangingPath (start i (l+2)+e) (i+3) f ∧ 4*f+1 ≤ cost i (l+2) e+2*(i+3) := by
  obtain ⟨d,groups⟩ := offsets_cover (l+1) i e room
  obtain ⟨f,path,upper⟩ := essential_upper_of_groups groups
  exact ⟨f,path,by omega⟩

theorem early_levels (i : Nat) :
    start i 1=1 ∧ base i 1=1 ∧ start i 2=i+2 ∧ base i 2=2*i+3 ∧
    start i 3=IntervalBound.tri (i+2) ∧ base i 3+2*(i+3)=4*start i 3+1 := by
  induction i with
  | zero => simp [start,base,IntervalBound.tri]
  | succ i ih =>
    obtain ⟨s1,c1,s2,c2,s3,c3⟩ := ih
    have nextS : start (i+1) 1=1 := by rw [start,start,s1]
    have nextC : base (i+1) 1=1 := by rw [base,base,c1]
    have nextS2 : start (i+1) 2=i+1+2 := by rw [start,nextS,s2]; omega
    have nextC2 : base (i+1) 2=2*(i+1)+3 := by rw [base,nextC,c2]; omega
    refine ⟨nextS,nextC,nextS2,nextC2,?_,?_⟩
    · rw [start,nextS2,s3]
      change (i+1+2)+IntervalBound.tri (i+2)=IntervalBound.tri ((i+2)+1)
      calc
        _ = IntervalBound.tri (i+2)+(i+2)+1 := by omega
        _ = _ := (IntervalBound.tri_succ (i+2)).symm
    · rw [base,start,nextC2,nextS2]
      change 2*(2*(i+1)+3)+base i 3+2*(i+1+3)=4*((i+1+2)+start i 3)+1
      omega

/-- Every tower-size cell from p-1 to p(p-1)/2 has essential cost n. -/
theorem essential_level_two (i e : Nat) (room : e ≤ width i 2) :
    let n := start i 2+e
    EssentialLowerBound n (i+3) n ∧ ChangingPath n (i+3) n := by
  obtain ⟨_,_,s,c,_,_⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 0 e room
  change 4*f+1 ≤ base i 2+4*e+2*(i+3) at upper
  have lo := Grosu.disk_count (start i 2+e) (i+3)
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 2+e := by omega
  exact ⟨lo,eq ▸ path⟩

/-- From p(p-1)/2 to C(p+1,3), the exact cost is 2n-p(p-1)/2. -/
theorem essential_level_three (i e : Nat) (room : e ≤ width i 3) :
    let n := start i 3+e
    let g := start i 3+2*e
    EssentialLowerBound n (i+3) g ∧ ChangingPath n (i+3) g := by
  obtain ⟨_,_,_,_,size,intercept⟩ := early_levels i
  obtain ⟨f,path,upper⟩ := essential_frame_upper i 1 e room
  change 4*f+1 ≤ base i 3+8*e+2*(i+3) at upper
  have lo := Grosu.twice_minus_pairs (start i 3+e) (i+2)
  rw [show 2*(start i 3+e)-IntervalBound.tri (i+2)=start i 3+2*e by omega] at lo
  have pay := path.lower_le (⟨0,by omega⟩ : Fin (i+3)) lo
  have eq : f=start i 3+2*e := by omega
  exact ⟨lo,eq ▸ path⟩

/-- Select one tower group at any given offset and leave all the other
groups at their cell starts. -/
theorem tower_of_sharp_essential (i l s G : Nat) (room : s ≤ width i (l+1))
    (lower : EssentialLowerBound (start i (l+2)+s) (i+3) G)
    (sharp : cost i (l+2) s+2*(i+3) ≤ 4*G+1) :
    distance i (start i (l+1)+s) = cost i (l+1) s := by
  have groups : ∃ d, GroupOffsets (l+1) i s (gap i (l+1) s+d) := by
    cases i with
    | zero => exact ⟨0,by simpa using GroupOffsets.three s room⟩
    | succ i =>
      obtain ⟨d,old⟩ := offsets_cover (l+1) i 0 (Nat.zero_le _)
      exact ⟨d,by simpa only [Nat.add_zero] using GroupOffsets.more old s room⟩
  obtain ⟨d,data⟩ := groups
  have zero := no_savings_of_essential_lower data lower sharp
  have budget := (distance_spec _ _).2 _ (cell_plan _ _ _ room).transfer
  unfold gap at zero; omega

theorem next_start (i l : Nat) : start i (l+1) = start i l + width i l := by
  induction i generalizing l with
  | zero => simp [start,width]
  | succ i smaller =>
    induction l with
    | zero => simp [start,width,(early_levels i).1]
    | succ l previous =>
      have right := smaller (l+1)
      rw [start,width]
      change start (i+1) (l+1)+start i ((l+1)+1) =
        start (i+1) (l+1)+(width (i+1) l+width i (l+1))
      rw [right]
      have split : start (i+1) (l+1)=start (i+1) l+start i (l+1) := by rw [start]
      omega

private theorem width_mono (i l : Nat) : width i l ≤ width i (l+1) := by
  cases i with
  | zero => simp [width]
  | succ i =>
    have step : width (i+1) (l+1)=width (i+1) l+width i (l+1) := by rw [width]
    rw [step]; omega

/-- True distances equal the optimal split cost through C(p,2) disks,
uniformly in p. The conclusion supplies the FS level and its offset. -/
theorem optimal_through_pairs (i n : Nat) (room : n ≤ IntervalBound.tri (i+2)) :
    ∃ l e, n=start i l+e ∧ e ≤ width i l ∧ distance i n=cost i l e := by
  obtain ⟨s1,c1,s2,c2,s3,c3⟩ := early_levels i
  by_cases empty : n=0
  · subst n
    have sz : start i 0=0 := by cases i <;> rw [start]
    have price : cost i 0 0=0 := by cases i <;> simp [cost,base]
    refine ⟨0,0,by simp [sz],Nat.zero_le _,?_⟩
    rw [price]; exact Nat.eq_zero_of_le_zero ((distance_spec i 0).2 0 (empty_tower i))
  by_cases low : n ≤ start i 2
  · let e := n-start i 1
    have eq : n=start i 1+e := by dsimp [e]; omega
    have fit : e ≤ width i 1 := by
      have step : start i 2=start i 1+width i 1 := next_start i 1
      omega
    refine ⟨1,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 0 e (start i 2+e) fit
      (essential_level_two i e (Nat.le_trans fit (width_mono i 1))).1
    change base i 2+4*e+2*(i+3) ≤ 4*(start i 2+e)+1
    omega
  · let e := n-start i 2
    have eq : n=start i 2+e := by dsimp [e]; omega
    have fit : e ≤ width i 2 := by
      have step : start i 3=start i 2+width i 2 := next_start i 2
      omega
    refine ⟨2,e,eq,fit,?_⟩
    rw [eq]
    apply tower_of_sharp_essential i 1 e (start i 3+2*e) fit
      (essential_level_three i e (Nat.le_trans fit (width_mono i 2))).1
    change base i 3+8*e+2*(i+3) ≤ 4*(start i 3+2*e)+1
    omega

theorem five_peg_27_of_essential_42 (lower : EssentialLowerBound 42 5 146) :
    TowerLowerBound 27 5 223 := by
  have groups : GroupOffsets 4 2 7 (gap 2 4 7+(gap 1 4 0+gap 0 4 0)) :=
    GroupOffsets.more (GroupOffsets.more (GroupOffsets.three 0 (Nat.zero_le _)) 0 (Nat.zero_le _)) 7
      (by change 7 ≤ width 2 4; simp [width])
  have zero := no_savings_of_essential_lower (l := 3) (G := 146) groups
    (by change EssentialLowerBound (start 2 5+7) 5 146; simpa [start] using lower)
    (by change cost 2 5 7+10 ≤ 585; simp [cost,base])
  have h : gap 2 4 7=0 := by omega
  unfold gap at h
  simp only [show cost 2 4 7=223 by simp [cost,base], show start 2 4=20 by simp [start]] at h
  have bound := tower_lower 2 27
  intro a b ne ms legal last
  have := bound a b ne ms legal last
  change 223-distance 2 27=0 at h
  omega

theorem essential_42_lower (metric : Grosu.BouschDistance) : EssentialLowerBound 42 5 84 := by
  have left : EssentialLowerBound 26 5 42 := Grosu.twice_minus_pairs 26 4
  have right := Grosu.four_essential_of_bousch metric 16 (by decide)
  have cost : frameFour 16=161 := FrameLevels.four_level 5 1 (by decide)
  rw [cost] at right
  exact Grosu.split_essential left right (by decide) (by decide)

theorem essential_42_upper : ChangingPath 42 5 146 := by
  obtain ⟨f,path,price⟩ := essential_frame_upper 2 3 7 (by change 7 ≤ width 2 5; simp [width])
  change 4*f+1 ≤ cost 2 5 7+10 at price
  rw [show cost 2 5 7=575 by simp [cost,base]] at price
  change ChangingPath (start 2 5+7) 5 f at path
  rw [show start 2 5=35 by simp [start]] at path
  intro hole
  obtain ⟨c,d,empty,moved,reach⟩ := path hole
  exact ⟨c,d,empty,moved,reach.weaken (by omega)⟩

end Hanoi.Propagation
