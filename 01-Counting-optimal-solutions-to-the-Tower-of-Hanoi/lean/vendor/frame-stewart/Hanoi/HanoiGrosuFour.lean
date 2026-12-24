module

public import HanoiBousch

@[expose] public section

/-! Four-peg essential paths, using Bousch's two-empty-peg theorem. -/
namespace Hanoi.Grosu
open Essential FrameLevels IntervalBound
variable {n : Nat}

private def Sweeps (c : Board n 4) (P : Fin 4) (ms : List (Move n 4)) :=
  ∀ i, c i=P → Visits ms i

private theorem missed {c : Board n 4} {P : Fin 4} {ms : List (Move n 4)} (h : ¬Sweeps c P ms) :
    ∃ i, c i=P ∧ ¬Visits ms i := by
  obtain ⟨i,no⟩ := Classical.not_forall.mp h
  by_cases onPeg : c i=P
  · exact ⟨i,onPeg,fun m => no (fun _ => m)⟩
  · exact False.elim (no (fun h => False.elim (onPeg h)))

/-- At a cut the two directions together visit every disk. If one disk
on P stays fixed in one direction, no larger disk on P moves there.
Consequently one direction sweeps the entire pile on P. -/
private theorem sweeps_side (c : Board n 4) (P : Fin 4) (xs ys : List (Move n 4))
    (lx : LegalPath c xs) (ly : LegalPath c ys) (vis : ∀ i, Visits xs i ∨ Visits ys i) :
    Sweeps c P xs ∨ Sweeps c P ys := by
  apply Classical.or_iff_not_imp_left.mpr
  intro nx
  apply Classical.byContradiction; intro ny
  obtain ⟨i,ip,fi⟩ := missed nx
  obtain ⟨j,jp,fj⟩ := missed ny
  have ix := (vis i).resolve_left fi
  have jy := (vis j).resolve_right fj
  by_cases lt : i<j
  · exact (barrier i j lt c xs lx fi).1 (jp.trans ip.symm) jy
  by_cases gt : j<i
  · exact (barrier j i gt c ys ly fj).1 (ip.trans jp.symm) ix
  have eq : i=j := by omega
  exact fj (eq ▸ ix)

/-- Reverse the part preceding a distinguished move and erase the largest
disk on both sides. The outward paths start on the same smaller board. -/
private theorem cut_paths
    (c : Board (n+1) 4) (xs ys : List (Move (n+1) 4)) (dst : Fin 4)
    (legal : LegalPath c (xs++((Fin.last n),dst)::ys)) (all : ∀ d, Visits (xs++((Fin.last n),dst)::ys) d) :
    let start := belowBoard (Fin.last n) (run c xs)
    ∃ left right, LegalPath start left ∧ LegalPath start right ∧ left.length ≤ xs.length ∧
      right.length ≤ ys.length ∧ run start left=belowBoard (Fin.last n) c ∧
      run start right=belowBoard (Fin.last n) (run c (xs++((Fin.last n),dst)::ys)) ∧
      ∀ i, Visits left i ∨ Visits right i := by
  let b := Fin.last n
  have ⟨lx,ly⟩ := (legalPath_append ..).mp legal
  obtain ⟨hx,ex⟩ := project_below b c xs lx
  obtain ⟨hy,ey⟩ := project_below b _ ys ly.2
  rw [below_place_dropped b b (Nat.lt_irrefl _) _ dst] at hy ey
  obtain ⟨back,hb,endBack,len,hits⟩ := path_backwards_with_visits _ _ hx
  rw [ex] at hb endBack
  refine ⟨back,belowMoves b ys,hb,hy,len ▸ belowMoves_length_le b xs,belowMoves_length_le ..,endBack,?_,?_⟩
  · simpa only [run_append,run] using ey
  · intro i
    obtain ⟨m,hm,e⟩ := all (belowIndex b i)
    rcases List.mem_append.mp hm with h | h
    · exact Or.inl (hits i (below_retains_visit (b := b) i ⟨m,h,e⟩))
    · rcases List.mem_cons.mp h with rfl | h
      · exact False.elim (Fin.ne_of_lt (show belowIndex b i < b from i.isLt) e.symm)
      · exact Or.inr (below_retains_visit (b := b) i ⟨m,h,e⟩)

private theorem fixed_at_end (c : Board n 4) (ms : List (Move n 4)) (d : Fin n) (fixed : ¬Visits ms d) :
    run c ms d=c d := run_stationary c d ms (fun m h e => fixed ⟨m,h,e⟩)

/-- From a largest-disk move, a path ending on at most two pegs must
sweep one of the two smaller piles. Otherwise two stationary disks keep
the largest one on a third peg throughout. -/
private theorem one_pile_swept (c : Board (n+1) 4) (ms : List (Move (n+1) 4))
    (legal : LegalPath c ms) (free : TwoFree (run c ms)) (P Q : Fin 4) (pq : P ≠ Q)
    (bp : c (Fin.last n) ≠ P) (bq : c (Fin.last n) ≠ Q) :
    Sweeps c P ms ∨ Sweeps c Q ms := by
  by_cases both : Sweeps c P ms
  · exact Or.inl both
  right; apply Classical.byContradiction; intro no
  obtain ⟨i,ip,fi⟩ := missed both
  obtain ⟨j,jq,fj⟩ := missed no
  let b := Fin.last n
  have ib : i < b := by
    have ne : i ≠ b := fun e => bp ((congrArg c e).symm.trans ip)
    have le : i ≤ b := Fin.le_last _; omega
  have jb : j < b := by
    have ne : j ≠ b := fun e => bq ((congrArg c e).symm.trans jq)
    have le : j ≤ b := Fin.le_last _; omega
  have ci := (fixed_at_end c ms i fi).trans ip
  have cj := (fixed_at_end c ms j fj).trans jq
  have support := support_of_occupied free pq i j ci cj b
  have locked (s : Fin (n+1)) (sb : s<b) (fixed : ¬Visits ms s) (off : c b ≠ c s) :=
    ((barrier s b sb c ms legal fixed).2 off).finish
  have p := locked i ib fi (ip ▸ bp)
  have q := locked j jb fj (jq ▸ bq)
  exact support.elim (ip ▸ p) (jq ▸ q)


private theorem arm_charge (metric : BouschDistance) (L : Nat) (c : Board (n+1) 4)
    (ms : List (Move (n+1) 4)) (legal : LegalPath c ms) (free : TwoFree (run c ms))
    (P Q : Fin 4) (pq : P ≠ Q) (bp : c (Fin.last n) ≠ P) (bq : c (Fin.last n) ≠ Q) :
    pile L (belowBoard (Fin.last n) c) P n ≤ ms.length+penalty L ∨
    pile L (belowBoard (Fin.last n) c) Q n ≤ ms.length+penalty L := by
  let b := Fin.last n
  have get (R : Fin 4) (sweep : Sweeps c R ms) :
      pile L (belowBoard b c) R n ≤ ms.length+penalty L := by
    obtain ⟨hl,eq⟩ := project_below b c ms legal
    have charge := charge_to_two_free metric L (belowBoard b c) (belowMoves b ms) hl
      (eq ▸ free_restrict free b) R (fun i h => below_retains_visit (b := b) i (sweep _ h))
    exact Nat.le_trans charge (Nat.add_le_add_right (belowMoves_length_le ..) _)
  exact (one_pile_swept c ms legal free P Q pq bp bq).imp (get P) (get Q)

/-- Lower bound in Grosu's Lemma 16, also valid when both endpoints
use the same pair. The two piles at a largest-disk move can be assigned
one to each half: every pile is swept on some side, and every side
sweeps some pile. The weight is charged separately on the assigned sides. -/
theorem two_free_essential (metric : BouschDistance) (c : Board (n+1) 4)
    (ms : List (Move (n+1) 4)) (legal : LegalPath c ms) (all : ∀ d, Visits ms d)
    (start : TwoFree c) (finish : TwoFree (run c ms)) : frameFour (n+3) ≤ 4*ms.length+1 := by
  let b := Fin.last n
  obtain ⟨xs,dst,ys,rfl,_⟩ := first_disk_move b ms (all b)
  obtain ⟨hx,hy⟩ := (legalPath_append ..).mp legal
  let cut := run c xs
  let small := belowBoard b cut
  obtain ⟨P,Q,pq,ps,pd,qs,qd,cover⟩ := complementary (cut b) dst hy.1.1
  have split : Supported small P Q := fun i => cover _ (hy.1.2 _ i.isLt).1 (hy.1.2 _ i.isLt).2
  obtain ⟨L,threshold⟩ := partition_level n
  have total := cover_piles L small split
  change rankSum (weight L) n ≤ pile L small P n+pile L small Q n at total
  obtain ⟨back,hb,eb,lb,_⟩ := path_backwards_with_visits c xs hx
  have left := arm_charge metric L cut back hb (eb ▸ start) P Q pq ps.symm qs.symm
  rw [lb] at left
  have right := arm_charge metric L (place cut b dst) ys hy.2
    (by simpa only [run_append,run] using finish) P Q pq (by simpa [place,b] using pd.symm)
    (by simpa [place,b] using qd.symm)
  rw [below_place_dropped b b (Nat.lt_irrefl _) cut dst] at right
  obtain ⟨lx,ry,hl,hr,nl,nr,el,er,vis⟩ := cut_paths c xs ys dst legal all
  have either (R : Fin 4) : pile L small R n ≤ xs.length+penalty L ∨ pile L small R n ≤ ys.length+penalty L := by
    rcases sweeps_side small R lx ry hl hr vis with sw | sw
    · exact Or.inl (Nat.le_trans (charge_to_two_free metric L _ _ hl (el ▸ free_restrict start b) _ sw)
        (Nat.add_le_add_right nl _))
    · exact Or.inr (Nat.le_trans (charge_to_two_free metric L _ _ hr (er ▸ free_restrict finish b) _ sw)
        (Nat.add_le_add_right nr _))
  have fp := either P
  have fq := either Q
  change pile L small P n ≤ _ ∨ pile L small Q n ≤ _ at left right
  simp only [List.length_append,List.length_cons]; omega


private theorem pile_above (L : Nat) (c : Board n 4) (P : Fin 4) (d : Fin n) (k : Nat)
    (dk : d.val<k) (kn : k ≤ n) (bottom : ∀ i : Fin n, i.val<k → c i=P → i ≤ d) :
    pile L c P k ≤ pile L c P d.val + weight L d.val := by
  induction k with
  | zero => omega
  | succ k ih =>
    have eq : pile L c P (k+1)=pile L c P k + pegTerm L c P k := rfl
    rw [eq]
    by_cases same : k=d.val
    · subst k; simp [pegTerm,d.isLt]; split <;> omega
    · have h := ih (by omega) (by omega) (fun i hi => bottom i (by omega))
      have hk : k<n := by omega
      have no : c ⟨k,hk⟩ ≠ P := by
        intro e; have le := bottom ⟨k,hk⟩ (show k<k+1 by omega) e
        change k ≤ d.val at le; omega
      simp only [pegTerm,dif_pos hk,if_neg no,Nat.add_zero]; exact h

/-- Of the first u+1 ranks only the bottom of the Q pile is omitted.
Its weight is at most that of rank u. -/
private theorem cover_except_bottom (L u : Nat) (c : Board (u+2) 4) (P Q : Fin 4) (d : Fin (u+2))
    (ds : d.val<u+1) (split : ∀ i : Fin (u+2), i.val<u+1 → c i=P ∨ c i=Q)
    (bottom : ∀ i : Fin (u+2), i.val<u+1 → c i=Q → i ≤ d) :
    rankSum (weight L) u ≤ pile L c P (u+1)+pile L c Q d.val := by
  have cover : rankSum (weight L) (u+1) ≤ pile L c P (u+1)+pile L c Q (u+1) := by
    apply sum_coverage; intro i hi
    have hn : i<u+2 := by omega
    rcases split ⟨i,hn⟩ hi with h | h <;> simp [pegTerm,hn,h]
  have cut := pile_above L c Q d (u+1) ds (by omega) bottom
  have mono := weight_mono L (show d.val ≤ u by omega)
  rw [rankSum] at cover; omega

private theorem free_of_support {c : Board n 4} {P Q : Fin 4} (pq : P ≠ Q) (h : Supported c P Q) : TwoFree c := by
  obtain ⟨A,B,ab,ap,aq,bp,bq,_⟩ := complementary P Q pq
  exact ⟨A,B,ab,fun i => by rcases h i with e | e; exact e ▸ ⟨Ne.symm ap,Ne.symm bp⟩; exact e ▸ ⟨Ne.symm aq,Ne.symm bq⟩⟩

theorem pick_bottom {p : Nat} (c : Board n p) (Q : Fin p) (occ : ∃ i, c i=Q) :
    ∃ d, c d=Q ∧ ∀ i, c i=Q → i ≤ d := by
  obtain ⟨i,hi⟩ := occ
  obtain ⟨_,⟨d,hd,rfl⟩,least⟩ := least_witness (A := fun t => ∃ d : Fin n, c d=Q ∧ n-d.val=t)
    ⟨_,i,hi,rfl⟩
  refine ⟨d,hd,fun j hj => ?_⟩
  have := least _ ⟨j,hj,rfl⟩; omega

/-- Start the two paths at the split board, with the second-largest disk
moving on the first path. The other bottom moves on the opposite path,
before that departure, or after it. Only the middle case needs the
essential-path bound between two boards with two free pegs. -/
private theorem oriented_fork (metric : BouschDistance) (u : Nat) (c : Board (u+2) 4)
    (P Q : Fin 4) (pq : P ≠ Q) (support : Supported c P Q)
    (s : Fin (u+2)) (largest : s=Fin.last (u+1)) (sp : c s=P)
    (d : Fin (u+2)) (dq : c d=Q) (bottom : ∀ i, c i=Q → i ≤ d)
    (xs ys : List (Move (u+2) 4)) (lx : LegalPath c xs) (ly : LegalPath c ys)
    (sx : Visits xs s) (dxy : Visits xs d ∨ Visits ys d) :
    frameFour (u+3)+3 ≤ 4*(xs.length+ys.length) := by
  subst s
  let s := Fin.last (u+1)
  have ds : d<s := by
    have ne : d ≠ s := fun eq => pq (sp.symm.trans ((congrArg c eq).symm.trans dq))
    have le : d ≤ s := Fin.le_last _; omega
  obtain ⟨L,threshold⟩ := partition_level u
  by_cases after : Visits ys d
  · have cover := cover_except_bottom L u c P Q d ds (fun i _ => support i) (fun i _ => bottom i)
    have left := charge_departure metric L s c xs lx sx
    have right := charge_departure metric L d c ys ly after
    change pile L c (c s) (u+1)+1 ≤ _ at left
    rw [sp] at left; rw [dq] at right; omega
  obtain ⟨pre,dst,post,rfl,idle⟩ := first_disk_move s xs sx
  have ⟨hl,hr⟩ := (legalPath_append ..).mp lx
  let cut := run c pre
  let next := place cut s dst
  have still : cut s=P := (run_stationary c s pre idle).trans sp
  have pd : P ≠ dst := still ▸ hr.1.1
  have clear (i : Fin s.val) : belowBoard s cut i ≠ P ∧ belowBoard s cut i ≠ dst := by
    have h := hr.1.2 (belowIndex s i) (show belowIndex s i < s from i.isLt)
    exact ⟨still ▸ h.1,h.2⟩
  by_cases early : Visits pre d
  · obtain ⟨hz,ez⟩ := project_below s c pre hl
    have visits (i : Fin s.val) : Visits (belowMoves s pre) i := by
      apply below_retains_visit (b := s)
      let j := belowIndex s i
      apply Classical.byContradiction; intro fixed
      rcases support j with jp | jq
      · have e := (fixed_at_end c pre j fixed).trans jp; exact (clear i).1 e
      · have le := bottom j jq
        by_cases eq : j=d
        · exact fixed (show Visits pre j from eq ▸ early)
        · have lt : j<d := by omega
          exact (barrier j d lt c pre hl fixed).1 (dq.trans jq.symm) early
    have sf := free_of_support pq (show Supported (belowBoard s c) P Q from fun i => support _)
    have ef : TwoFree (run (belowBoard s c) (belowMoves s pre)) := ez ▸ ⟨P,dst,pd,clear⟩
    have cost := two_free_essential (n := u) metric _ _ hz visits sf ef
    have size := belowMoves_length_le s pre
    simp only [List.length_append,List.length_cons]; omega
  · have fixed : cut d=Q := (fixed_at_end c pre d early).trans dq
    have qdst : Q ≠ dst := fixed ▸ (hr.1.2 d ds).2
    have later : Visits post d := by
      obtain ⟨m,hm,e⟩ := dxy.resolve_right after
      rcases List.mem_append.mp hm with h | h
      · exact False.elim (early ⟨m,h,e⟩)
      rcases List.mem_cons.mp h with rfl | h
      · exact False.elim (Fin.ne_of_lt ds e.symm)
      · exact ⟨m,h,e⟩
    obtain ⟨A,B,ab,ap,ad,bp,bd,free⟩ := complementary P dst pd
    obtain ⟨R,rp,rd,rq,split⟩ : ∃ R : Fin 4, R ≠ P ∧ R ≠ dst ∧ R ≠ Q ∧
        ∀ i : Fin (u+2), i.val<u+1 → cut i=R ∨ cut i=Q := by
      have side := free Q pq.symm qdst
      have pair (i : Fin (u+2)) (h : i.val<u+1) := free (cut i) (still ▸ (hr.1.2 i h).1) (hr.1.2 i h).2
      rcases side with rfl | rfl
      · exact ⟨B,bp,bd,ab.symm,fun i h => (pair i h).symm⟩
      · exact ⟨A,ap,ad,ab,pair⟩
    have staysBottom (i : Fin (u+2)) (_ : i.val<u+1) (atQ : cut i=Q) : i ≤ d := by
      apply Nat.le_of_not_gt; intro gt
      have off : c i ≠ c d := by intro e; have := bottom i (e.trans dq); omega
      exact ((barrier d i gt c pre hl early).2 off).finish (atQ.trans dq.symm)
    have cover := cover_except_bottom L u cut R Q d ds split staysBottom
    have left := metric_reach metric L (below_path s c pre hl).back R dst rd (fun i => by
      rcases support (belowIndex s i) with e | e
      · exact ⟨fun h => rp (h.symm.trans e),fun h => pd (e.symm.trans h)⟩
      · exact ⟨fun h => rq (h.symm.trans e),fun h => qdst (e.symm.trans h)⟩)
    rw [pile_restrict] at left
    change pile L cut R (u+1) ≤ _ at left
    have right := charge_departure metric L d next post hr.2 later
    have nd : next d=Q := by simpa [next,place,Fin.ne_of_lt ds] using fixed
    rw [nd] at right
    have equal : pile L next Q d.val=pile L cut Q d.val := by
      apply pile_eq_of_agree L _ (Nat.le_of_lt d.isLt) Q
      intro i hi; have ne : i ≠ s := fun eq => by subst i; omega
      simp [next,place,ne]
    rw [equal] at right
    simp only [List.length_append,List.length_cons]; omega

/-- Grosu's four-peg essential lower bound, from Bousch's distance theorem
alone. The cut and both outgoing paths are extracted from the input path. -/
theorem four_essential_of_bousch (metric : BouschDistance) (y : Nat) (lo : 3 ≤ y) :
    EssentialLowerBound y 4 ((frameFour y+7)/4) := by
  apply four_essential_of_two_stacks (four_tower_of_bousch metric) _ y lo
  intro k big
  obtain ⟨u,rfl⟩ : ∃ u, k=u+1 := ⟨k-1,by omega⟩
  intro c ms legal all two
  let b := Fin.last (u+2)
  obtain ⟨xs,dst,ys,eq,_⟩ := first_disk_move b ms (all b)
  subst ms
  let cut := run c xs
  let small := belowBoard b cut
  let s := Fin.last (u+1)
  have move := ((legalPath_append c xs ((b,dst)::ys)).mp legal).2.1
  obtain ⟨A,B,ab,_,_,_,_,cover⟩ := complementary (cut b) dst move.1
  have pair : Supported small A B := fun i => cover _ (move.2 _ i.isLt).1 (move.2 _ i.isLt).2
  obtain ⟨P,Q,pq,split,sp⟩ : ∃ P Q : Fin 4, P ≠ Q ∧ Supported small P Q ∧ small s=P := by
    rcases pair s with e | e
    · exact ⟨A,B,ab,pair,e⟩
    · exact ⟨B,A,ab.symm,fun i => (pair i).symm,e⟩
  have used : ∃ i, small i=Q := by
    apply Classical.byContradiction; intro none
    apply two xs dst ys rfl P
    funext i; exact (split i).resolve_right (fun e => none ⟨i,e⟩)
  obtain ⟨d,dq,bottom⟩ := pick_bottom small Q used
  obtain ⟨left,right,hl,hr,nl,nr,_,_,hits⟩ := cut_paths c xs ys dst legal all
  have cost : frameFour (u+3)+3 ≤ 4*(left.length+right.length) := by
    rcases hits s with onLeft | onRight
    · exact oriented_fork metric u small P Q pq split s rfl sp d dq bottom left right hl hr onLeft (hits d)
    · rw [Nat.add_comm left.length right.length]
      exact oriented_fork metric u small P Q pq split s rfl sp d dq bottom right left hr hl onRight (hits d).symm
  change (frameFour (u+3)+7)/4 ≤ _
  simp only [List.length_append,List.length_cons]; omega


/-- All tetrahedral five-peg seeds needed at the original cutoff. -/
theorem five_tetrahedral_of_bousch (metric : BouschDistance) (w : Nat) (large : 7 ≤ w) :
    EssentialLowerBound (tet w) 5 ((w-1)*2^(w-6)) :=
  five_tetrahedral (four_essential_of_bousch metric) w large

end Hanoi.Grosu
