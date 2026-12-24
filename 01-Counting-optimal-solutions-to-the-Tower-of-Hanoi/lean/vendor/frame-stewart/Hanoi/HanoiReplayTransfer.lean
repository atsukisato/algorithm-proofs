module

public import HanoiReplaySavings

@[expose] public section

/-! Three usable pegs for the upper transfer and four for clearing
the ordinary disks of the lower group. -/
namespace Hanoi.Replay
open Essential IntervalBound GrosuCut

variable {n r t : Nat} {P Q I D U L R : Fin 5}
  {c : Board n 5} {xs ys zs : List (Move n 5)} {B A : Fin n → Prop}

theorem transferPrice (leg : LegalPath c xs) (off : Avoids Q (word c xs))
    (pq : P ≠ Q) (pl : P ≠ L) (lq : L ≠ Q) (pu : P ≠ U) (lu : L ≠ U) (uq : U ≠ Q)
    (init : ∀ i, A i → c i = P)
    (miss : ∀ i, A i → ¬ AtPeg c xs i L)
    (clear : ∀ i, A i → run c xs i ≠ P ∧ run c xs i ≠ U) :
    2^(count A)-1 ≤ work A xs := by
  by_cases ex : ∃ i, A i
  case neg =>
    rw [count_zero (fun i h => ex ⟨i,h⟩)]
    exact Nat.zero_le _
  obtain ⟨d,hd⟩ := ex
  let T := run c xs d
  have tp : T ≠ P := (clear d hd).1
  have avoid (i) (hi : A i) : ¬ AtPeg c xs i Q :=
    off.stays (by rw [init _ hi]; exact pq)
  have atEnd (i) (hi : A i) : run c xs i ≠ L ∧ run c xs i ≠ Q :=
    ⟨fun e => miss i hi ⟨_,[],by simp,e⟩,fun e => avoid i hi ⟨_,[],by simp,e⟩⟩
  have ⟨tl,tq⟩ := atEnd _ hd
  have tu : T ≠ U := (clear _ hd).2
  have finish (i) (hi : A i) : run c xs i = T := by
    have ⟨il,iq⟩ := atEnd i hi
    have ⟨ip,iu⟩ := clear i hi
    exact (fiveCover tp tq tl tu pq pl pu lq.symm uq.symm lu ip iq iu).resolve_right il
  obtain ⟨ys,h⟩ := focusRanks A leg
  let f := (ranks A).get
  have mem i : A (f i) := (members _ _).mpr ⟨i,rfl⟩
  let σ : Fin 5 → Fin 3 := omitPeg (omitPeg Q L) ∘ omitPeg Q
  have inj (x y : Fin 5) (hx : x ≠ L ∧ x ≠ Q) (hy : y ≠ L ∧ y ≠ Q) (e : σ x = σ y) : x = y :=
    omit_inj hx.2 hy.2 (omit_inj (fun eq => hx.1 (omit_inj hx.2 lq eq))
      (fun eq => hy.1 (omit_inj hy.2 lq eq)) e)
  have valid : Throughout (fun b => ∀ i, b (id i) ≠ L ∧ b (id i) ≠ Q) (c ∘ f) ys := by
    apply throughout_of_prefixes
    intro us vs eq i
    exact ⟨fun e => miss _ (mem i) ((h.obs i L).mpr ⟨_,_,eq,e⟩),
      fun e => avoid _ (mem i) ((h.obs i Q).mpr ⟨_,_,eq,e⟩)⟩
  obtain ⟨zs,lz,last,len,_⟩ := replay id (fun _ _ lt => lt)
    (fun x => x ≠ L ∧ x ≠ Q) σ inj (c ∘ f) ys h.legal valid
  have start : σ ∘ (c ∘ f) ∘ id = fun _ => σ P := by
    funext i; exact congrArg σ (init _ (mem i))
  have endAt : σ ∘ run (c ∘ f) ys ∘ id = fun _ => σ T := by
    rw [show run (c ∘ f) ys = run c xs ∘ f from h.last]
    funext i; exact congrArg σ (finish _ (mem i))
  rw [start] at lz last
  rw [endAt] at last
  have h3 := three_tower _ _ _ (fun e => tp (inj T P ⟨tl,tq⟩ ⟨pl,pq⟩ e.symm)) zs lz last
  rw [h.len] at len
  exact Nat.le_trans h3 len

theorem beforeDeparture (t : Nat) {d : Fin n}
    (leg : LegalPath c (xs++(d,U)::ys)) (off : Avoids Q (word c (xs++(d,U)::ys)))
    (pq : P ≠ Q) (init : ∀ i, ¬B i → c i = P) (fromP : run c xs d = P) :
    2^(t+1)*count (Ordinary B (d.val+1)) ≤
      work (fun i => i.val < d.val+1) xs + 2^(t+1)*(tri (t+1)+1) := by
  have parts := (legalPath_append ..).mp leg
  have step : Legal (run c xs) (d,U) := parts.2.1
  simp only [Legal,fromP] at step
  rw [word_append,word] at off
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ordinary_step B d))
  have lo := clearPrice t parts.1 off.parts.1 (Ordinary B d.val) pq off.parts.2.step.1.2 step.1
    (fun j hj => init j hj.2) (fun j hj => step.2 j hj.1)
  exact Nat.le_trans lo (Nat.add_le_add_right (work_mono
    (fun i (hi : Ordinary B d.val i) => Nat.lt_succ_of_lt hi.1) _) _)

def Clearing (t : Nat) (B : Fin n → Prop) (P D : Fin 5) (c : Board n 5)
    (xs : List (Move n 5)) : Prop :=
  Score (2^(t+1)) (word c xs ++ [edge P D])
    (2*2^(t+1)*(n-count B+1) + 2^(t+1)*count B) (towerCharge t)

namespace Observation
variable (h : Observation c xs ys B P Q I D)
include h

theorem away (i : Fin n) : c i ≠ Q := by
  by_cases v : Visits xs i
  · exact h.off.start ((visits_append ..).mpr (.inl v))
  have e := run_stationary c i xs (fun m hm eq => v ⟨m,hm,eq⟩)
  have u := h.middle i
  rw [e] at u
  exact u.elim (fun s => s.symm ▸ h.out.2) (fun s => s.symm ▸ h.ne)

theorem largestVisit {m : Fin n} (hm : m.val+1 = n) : AtPeg c xs m P := by
  by_cases b : B m
  · exact (h.eligible m b).resolve_right (by rintro ⟨j,_,gt,_⟩; omega)
  · exact ⟨[],xs,rfl,h.tower m b⟩

theorem firstGroup (t : Nat) {m : Fin n} (hm : m.val+1=n) (onI : run c xs m = I) :
    Clearing t B P D c (xs++ys) := by
  obtain ⟨as,U,bs,eq,fromP⟩ := departure_from_visit (h.largestVisit hm)
    (fun e => h.out.1 (onI.symm.trans e))
  have leg := h.legal
  have off := h.off
  have clear := h.clear
  have mid := h.middle
  rw [eq,List.append_assoc] at leg off clear ⊢
  rw [eq,run_append] at onI mid
  let ws := (m,U)::bs
  have part : LegalPath (run c as) ws :=
    ((legalPath_append ..).mp (((legalPath_append ..).mp leg).2)).1
  have all (i : Fin n) : Visits ws i := by
    have mv : Visits ws m := ⟨_,List.mem_cons_self,rfl⟩
    by_cases e : i = m
    · exact e.symm ▸ mv
    have lt : i < m := by omega
    rcases mid i with atI | atP
    · exact (AtPeg.final (run c as) ws m).activation part lt mv (atI.trans onI.symm)
    · apply Classical.byContradiction
      intro no
      have bad := part.1.2 i lt
      exact bad.1 ((run_stationary _ _ _ (fun a ha he => no ⟨a,ha,he⟩)).symm.trans
        (atP.trans fromP.symm))
  have lo := beforeDeparture t (B := B) leg off h.ne h.tower fromP
  rw [hm] at lo
  have cnt : count (Ordinary B n) = n-count B := by
    have e := count_ordinary (B := B) (r := n) (fun i _ => i.isLt) (Nat.le_refl _)
    omega
  rw [cnt] at lo
  have pay := simple_price t _ as.length (Nat.le_trans lo (Nat.add_le_add_right (work_le _) _))
  have save := clipBase (Nat.le_refl n) as [] (ws++ys) (c := c)
    (by rw [List.append_nil]; exact leg) h.pd (by rw [List.append_nil]; exact clear)
    (fun i _ => (visits_append ws ys i).mpr (.inl (all i))) (fun i ge => by omega)
  rw [List.append_nil] at save
  exact Savings.price (g := 0) (count_le B) save (by omega) (by simpa [high] using pay)

end Observation

end Hanoi.Replay
