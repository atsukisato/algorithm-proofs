module

public import HanoiReplayWindow

@[expose] public section

/-! Finish the clearing estimate by handling the possible inactive
upper disk. If the other target is I, one extra transfer pays for it.
Otherwise we retain its arrival on the other target. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r k : Nat} {P Q I D U L R : Fin 5} {m : Fin n}
  {c : Board n 5} {xs ys zs as bs : List (Move n 5)} {B A : Fin n → Prop}

def Band (r k : Nat) (i : Fin n) := r ≤ i.val ∧ i.val < k

theorem count_band (hr : r ≤ k) (hk : k ≤ n) :
    r + count (Band (n := n) r k) = k := by
  have eq : count (fun i : Fin n => i.val < k) =
      count (fun i : Fin n => i.val < r) + count (Band (n := n) r k) := by
    apply count_union_disjoint
    · intro i; unfold Band; omega
    · intro i h v; have := v.1; omega
  rwa [count_lt hk,count_lt (Nat.le_trans hr hk),eq_comm] at eq

theorem count_upper (hr : r ≤ n) : r + count (fun i : Fin n => r ≤ i.val) = n := by
  have eq := count_compl (fun i : Fin n => i.val < r)
  rw [count_lt hr] at eq
  simpa using eq

def MovingBand (B : Fin n → Prop) (r : Nat) (m : Fin n) (i : Fin n) :=
  Band r m.val i ∧ ¬B i

namespace Route

variable (h : Route c xs ys zs B P Q I D U R L m r)
include h

theorem ordinaryCount :
    n-count B+1 ≤ count (Ordinary B r) + count (MovingBand B r m) + 2 := by
  have hr := h.bound
  have eq : count (Ordinary B m.val) =
      count (Ordinary B r) + count (MovingBand B r m) := by
    apply count_union_disjoint
    · intro i
      unfold Ordinary MovingBand Band
      by_cases b : B i <;> simp [b] <;> omega
    · intro i h v; have := v.1.1; have := h.1; omega
  have step := ordinary_step B m
  rw [h.top,eq] at step
  have all := count_ordinary (B := B) (r := n) (fun i _ => i.isLt) (Nat.le_refl _)
  omega

theorem ordinaryTransfer : 2^(count (MovingBand B r m))-1 ≤ work (MovingBand B r m) (xs++ys) := by
  have off := h.avoid
  rw [word_append] at off
  apply transferPrice ((legalPath_append ..).mp h.path).1 off.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · exact fun i hi => h.tower _ hi.2
  · exact fun i hi v => h.miss i hi.1.1 hi.1.2 (.inl ⟨hi.2,v.front zs⟩)
  · exact fun i hi => h.before i hi.1.2

theorem lateMiss (i : Fin n) (ge : r ≤ i.val) (lt : i < m)
    (seen : AtPeg c xs i P) : ¬AtPeg (run c xs) (ys++zs) i L :=
  fun v => h.miss i ge lt (.inr ⟨seen,v⟩)

theorem finalMove (i : Fin n) (lt : i < m)
    (fin : run c (xs++ys++zs) i = R) : Visits zs i := by
  rw [run_append] at fin
  exact h.reach.activation ((legalPath_append ..).mp h.path).2 lt h.move fin

theorem inactive {e : Fin n} (ge : r ≤ e.val) (no : ¬Visits zs e) :
    ExceptionAt c xs B P r e ∧ run c (xs++ys) e = L := by
  have top := h.top
  have ne : e ≠ m := fun eq => no (eq.symm ▸ h.move)
  have lt : e < m := by omega
  have onL := (h.ends e).resolve_left (fun eq => no (h.finalMove e lt eq))
  have b : B e := Classical.byContradiction (fun bad =>
    h.miss _ ge lt (.inl ⟨bad,_,[],by simp,onL⟩))
  have miss : ¬AtPeg c xs e P := by
    intro v
    rw [List.append_assoc,run_append] at onL
    exact h.lateMiss _ ge lt v ⟨_,[],by simp,onL⟩
  rw [run_append,run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)] at onL
  exact ⟨⟨ge,b,miss⟩,onL⟩

theorem seenOthers {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ne : i ≠ e) : AtPeg c xs i P := by
  by_cases b : B i
  · obtain ⟨z,_,_,v,_,ex⟩ := h.exception he
    exact ((ex i b).resolve_left ne).symm ▸ v
  · exact ⟨[],xs,rfl,h.tower _ b⟩

theorem othersMove {e : Fin n} (he : ExceptionAt c xs B P r e)
    (i : Fin n) (ge : r ≤ i.val) (ne : i ≠ e) : Visits zs i := by
  apply Classical.byContradiction
  intro no
  exact (h.inactive ge no).1.2.2 (h.seenOthers he i ne)

theorem extraCount {e : Fin n} (he : ExceptionAt c xs B P r e) :
    n-count B+1+1 ≤ count (Ordinary B r) +
      count (fun i => Band r m.val i ∧ i ≠ e) + 2 := by
  obtain ⟨z,bz,lt,_,_,ex⟩ := h.exception he
  have er := he.1
  have top := h.top
  have b := count_at_least_two he.2.1 bz (Fin.ne_of_lt lt)
  have lo : count (Ordinary B r) = r := by
    apply Eq.trans _ (count_lt (show r ≤ n by omega))
    apply count_congr
    intro i
    exact ⟨fun a => a.1,fun a => ⟨a,fun bi => by have := ex _ bi; omega⟩⟩
  have hi := count_band (n := n) h.bound (Nat.le_of_lt m.isLt)
  have removed := count_remove (A := Band r m.val) (i := e) ⟨er,by omega⟩
  omega

theorem extraTransfer {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    2^count (fun i => Band r m.val i ∧ i ≠ e)-1 ≤
      work (fun i => Band r m.val i ∧ i ≠ e) (xs++ys) := by
  let A := fun i => Band r m.val i ∧ i ≠ e
  have off := h.off
  rw [word_append,word_append] at off
  have miss (i) (hi : A i) := h.lateMiss i hi.1.1 hi.1.2 (h.seenOthers he i hi.2)
  rw [work_append]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  have l := ((legalPath_append ..).mp h.legal).2
  apply transferPrice ((legalPath_append ..).mp l).1 off.parts.2.parts.1
    h.ne h.pl h.lq h.pu h.lu h.uq
  · intro i hi
    exact (h.middle i).resolve_left (fun eq => miss _ hi ⟨[],_,rfl,eq.trans li.symm⟩)
  · exact fun i hi v => miss i hi (v.front _)
  · intro i hi
    rw [← run_append]; exact h.before _ hi.1.2

theorem noLaterL {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) :
    Avoids L (high r (run c (xs++ys)) zs ++ [edge P D]) := by
  have top := h.top
  have l := ((legalPath_append ..).mp h.path).2
  have lock := locked e (r := m.val) (by omega) _ _ l idle
  rw [stay] at lock
  refine (avoids_band lock ?_).append (Avoids.single h.pl h.ld.symm)
  intro i ge lt v onL
  have ne : i ≠ e := fun eq => idle (eq ▸ v)
  rw [run_append] at onL
  exact h.lateMiss _ ge lt (h.seenOthers he i ne) onL.suffix

theorem finish {g j : Nat} (t : Nat) (A : Fin n → Prop)
    (ge : ∀ i, A i → r ≤ i.val)
    (paid : 2^count A-1 ≤ work A (xs++ys))
    (cnt : n-count B+1+g ≤ count (Ordinary B r)+count A+2)
    (enough : n+1 ≤ r+j+g)
    (save : ∀ as bs, xs++ys = as++bs →
      (∀ e, ExceptionAt c xs B P r e → AtPeg (run c as) bs e I) →
      LegalPath (run c as) (bs++zs) →
      (∀ i, run (run c as) (bs++zs) i ≠ P ∧ run (run c as) (bs++zs) i ≠ D) →
      Saves j (high r (run c as) bs ++
        (high r (run c (as++bs)) zs ++ [edge P D])) (work A bs)) :
    Clearing t B P D c (xs++ys++zs) := by
  obtain ⟨as,bs,eq,low,lo,mid⟩ := h.lowerStart t
  have leg := h.path
  have clear := h.last
  rw [eq] at leg clear paid ⊢
  refine Savings.combine (Nat.le_trans h.bound (Nat.le_of_lt m.isLt)) (count_le B)
    leg h.pd clear lo ge low paid (save as bs eq mid ?_ ?_) enough cnt
  · rw [List.append_assoc] at leg
    exact ((legalPath_append ..).mp leg).2
  · rw [List.append_assoc,run_append] at clear
    exact clear


theorem full (t : Nat) (all : ∀ i : Fin n, r ≤ i.val → Visits zs i) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  refine h.finish (g := 0) (j := count (fun i : Fin n => r ≤ i.val)+1)
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi) all

theorem skipExtra (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e) (li : L = I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 1) (j := count (fun i => r ≤ i.val ∧ i ≠ e)+1) t _
    (fun i hi => hi.1.1) (h.extraTransfer he li) (h.extraCount he) (by omega) ?_
  intro as bs _ _ leg clear
  rw [run_append]
  exact upperSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2)

theorem park (t : Nat) {e : Fin n} (he : ExceptionAt c xs B P r e)
    (stay : run c (xs++ys) e = L) (idle : ¬Visits zs e) (li : L ≠ I) :
    Clearing t B P D c (xs++ys++zs) := by
  have sz := count_upper (Nat.le_trans h.bound (Nat.le_of_lt m.isLt))
  have minus := count_remove (A := fun i => r ≤ i.val) (i := e) he.1
  refine h.finish (g := 0) (j := 1+(count (fun i => r ≤ i.val ∧ i ≠ e)+1))
    t (MovingBand B r m) (fun i hi => hi.1.1) h.ordinaryTransfer h.ordinaryCount
    (by omega) ?_
  intro as bs eq mid leg clear
  have off := h.noLaterL he stay idle
  rw [eq,run_append] at stay off
  have v := mid e he
  have mv : Visits bs e := by
    apply Classical.byContradiction
    intro no
    rw [run_stationary _ _ _ (fun a ha eq => no ⟨a,ha,eq⟩)] at stay
    exact li (stay.symm.trans (v.start_of_idle no))
  obtain ⟨ls,rs,split,onI⟩ := v
  have arrive : ∃ F, F ≠ L ∧ edge F L ∈ high r (run c as) bs := by
    rw [split,run_append] at stay
    obtain ⟨F,ne,mem⟩ := arrivalLetter he.1 (fun eq => li (eq.symm.trans onI)) stay
    rw [split,high_append]
    exact ⟨F,ne,List.mem_append_right _ mem⟩
  obtain ⟨F,ne,mem⟩ := arrive
  rw [run_append]
  exact parkedSave leg h.pd clear (fun i hi => hi.1.1) (fun i hi => hi.1)
    (fun i hi => h.othersMove he i hi.1 hi.2) mem ne mv he.1
    (fun a => a.2 he.2.1) off

theorem price (t : Nat) : Clearing t B P D c (xs++ys++zs) := by
  by_cases bad : ∃ i : Fin n, r ≤ i.val ∧ ¬ Visits zs i
  · obtain ⟨e,ge,idle⟩ := bad
    obtain ⟨he,stay⟩ := h.inactive ge idle
    by_cases li : L = I
    · exact h.skipExtra t he li
    · exact h.park t he stay idle li
  · exact h.full t (fun i ge => Classical.byContradiction (fun idle => bad ⟨i,ge,idle⟩))

end Route

theorem observation_price : ObservationPrice := by
  intro n c xs ys B P Q I D h t
  match n with
  | 0 =>
    have b : count B = 0 := Nat.eq_zero_of_le_zero (count_le B)
    rw [b]
    apply Score.empty
    have tr : 1 ≤ tri (t+2) :=
      Nat.le_trans (show 1 ≤ tri 2 by decide) (FrameLevels.tri_mono (by omega))
    have pay := Nat.mul_le_mul_left (2^(t+1)) tr
    simp only [towerCharge,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.zero_sub,Nat.zero_add]
    omega
  | k+1 =>
    let m := Fin.last k
    rcases h.middle m with onI | onP
    · exact h.firstGroup t (m := m) rfl onI
    obtain ⟨us,vs,U,R,L,eq,w⟩ := h.window (m := m) rfl onP
    obtain ⟨r,hr,miss,hit⟩ := topRank m.val (Relevant c xs us vs B P L)
    have route : Route c xs us vs B P Q I D U R L m r := ⟨w,hr,miss,hit⟩
    rw [eq,← List.append_assoc]
    exact route.price t

end Hanoi.Replay
