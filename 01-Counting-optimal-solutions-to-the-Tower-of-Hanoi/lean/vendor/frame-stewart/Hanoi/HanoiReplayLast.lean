module

public import HanoiReplayRegular

@[expose] public section

/-! The two small high-disk cases. Cut before a move that clears
the original tower peg and keep its edge as a virtual last letter. -/
namespace Hanoi.Replay
open Essential IntervalBound

variable {n p r t : Nat} {c : Board n 5} {P Q I D : Fin 5}
  {xs ys us vs : List (Move n 5)} {a : Move n 5} {B : Fin n → Prop}

def liftMoves (xs : List (Move n p)) : List (Move (n+1) p) :=
  xs.map (fun a => (a.1.castSucc,a.2))

theorem liftPath {c : Board n p} {xs : List (Move n p)} (A : Fin p) (leg : LegalPath c xs) :
    LegalPath (withBase c A) (liftMoves xs) ∧
    run (withBase c A) (liftMoves xs) = withBase (run c xs) A ∧
    word (withBase c A) (liftMoves xs) = word c xs ∧
    (∀ r, high r (withBase c A) (liftMoves xs) = high r c xs) ∧
    ∀ i : Fin n, Visits xs i → Visits (liftMoves xs) i.castSucc := by
  induction xs generalizing c with
  | nil => exact ⟨trivial,rfl,rfl,fun _ => rfl,fun _ v => by simp [Visits] at v⟩
  | cons a xs ih =>
    obtain ⟨i,d⟩ := a
    have e : place (withBase c A) i.castSucc d = withBase (place c i d) A := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [withBase,place,Fin.ne_of_gt (Fin.castSucc_lt_last i)]
      | cast j => simp [withBase,place,Fin.castSucc_inj]
    have step : Legal (withBase c A) (i.castSucc,d) := by
      refine ⟨by simpa [withBase] using leg.1.1,?_⟩
      intro j lt
      induction j using Fin.lastCases with
      | last => have := Fin.le_last i.castSucc; change Fin.last n < i.castSucc at lt; omega
      | cast j => simpa [withBase] using leg.1.2 j lt
    obtain ⟨ly,last,w,hi,v⟩ := ih leg.2
    rw [show liftMoves ((i,d)::xs) = (i.castSucc,d)::liftMoves xs from rfl]
    refine ⟨⟨step,by rwa [e]⟩,?_,?_,?_,?_⟩
    · simp only [run,e,last]
    · simp only [word,e,w]; simp [withBase]
    · intro r
      simp only [high,e,hi]; simp [withBase]
    · intro j h
      rw [visits_cons] at h ⊢
      exact h.imp (fun eq => congrArg Fin.castSucc eq) (v j)

theorem appendBase {U V : Fin p} {c : Board n p} {xs : List (Move n p)}
    (leg : LegalPath c xs) (ne : U ≠ V)
    (clear : ∀ i, run c xs i ≠ U ∧ run c xs i ≠ V) :
    LegalPath (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) ∧
    word (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) = word c xs ++ [edge U V] ∧
    ∀ r, r ≤ n → high r (withBase c U) (liftMoves xs ++ [(Fin.last n,V)]) =
      high r c xs ++ [edge U V] := by
  obtain ⟨lx,last,w,hi,_⟩ := liftPath U leg
  refine ⟨(legalPath_append ..).mpr ⟨lx,?_⟩,?_,?_⟩
  · rw [last]
    refine ⟨⟨by simpa [withBase] using ne,?_⟩,trivial⟩
    intro j lt
    induction j using Fin.lastCases with
    | last => exact False.elim ((Fin.lt_irrefl _) lt)
    | cast j => simpa [withBase] using clear j
  · rw [word_append,w,last]; simp [word,withBase]
  · intro r hr
    rw [high_append,hi,last]; simp [high,withBase,Nat.not_lt_of_le hr]

theorem appendTower (leg : LegalPath c xs) (pd : P ≠ D) (init : ∀ i, c i = P)
    (clear : ∀ i, run c xs i ≠ P ∧ run c xs i ≠ D) :
    Tower (n+1) P (word c xs ++ [edge P D]) := by
  obtain ⟨l,w,_⟩ := appendBase leg pd clear
  have eq : withBase c P = fun _ => P := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [withBase]
    | cast i => simp [withBase,init]
  rw [eq] at l w
  refine ⟨_,l,?_,by rw [w]; exact .refl _⟩
  intro i
  rw [visits_append]
  induction i using Fin.lastCases with
  | last => exact .inr ⟨_,List.mem_cons_self,rfl⟩
  | cast i =>
    left
    apply (liftPath P leg).2.2.2.2 i
    apply Classical.byContradiction
    intro fixed
    exact (clear i).1 ((run_stationary _ _ xs (fun a ha e => fixed ⟨a,ha,e⟩)).trans (init i))

theorem endpoint (leg : LegalPath c [a]) (off : Avoids Q (word c [a])) (touch : Touch c a P) :
    ∃ D, P ≠ D ∧ D ≠ Q ∧ edge (c a.1) a.2 = edge P D ∧ ∀ i, i < a.1 → c i ≠ P ∧ c i ≠ D := by
  rw [word] at off
  rcases touch with e | e
  · subst P; exact ⟨_,leg.1.1,off.step.1.2,rfl,leg.1.2⟩
  · subst P; exact ⟨_,leg.1.1.symm,off.step.1.1,edge_symm ..,fun i lt => (leg.1.2 i lt).symm⟩

theorem count_ordinary {B : Fin n → Prop} (low : ∀ i : Fin n, B i → i.val < r)
    (hr : r ≤ n) : count (Ordinary B r) + count B = r := by
  apply Eq.trans _ (count_lt hr)
  rw [← count_add (fun i (h : Ordinary B r i) (b : B i) => h.2 b)]
  apply count_congr
  intro i; by_cases b : B i <;> simp [Ordinary,b]
  exact low i b

theorem credit_cap (t b : Nat) : credit t b < 2^(t+2) := by
  have := Nat.two_pow_pos (t+2)
  unfold credit; omega

theorem startHigh (h : Stage c us a vs r B P Q I)
    (one : n = r+1) (touch : Touch (run c us) a P) (t : Nat) :
    Repay t (n-count B) (credit t (count B)) (word c (us++a::vs)) := by
  have parts := (legalPath_append ..).mp h.legal
  have off := h.off
  rw [word_append] at off
  have z := off.parts.2
  rw [word] at z
  obtain ⟨D,pd,dq,e,clear⟩ := endpoint (a := a) (c := run c us)
    ⟨parts.2.1,trivial⟩ (by rw [word]; exact Avoids.single z.step.1.1 z.step.1.2) touch
  obtain ⟨zs,u⟩ := focusRanks (Ordinary B r) parts.1
  have ordinary (i) : Ordinary B r ((ranks (Ordinary B r)).get i) :=
    (members _ _).mpr ⟨i,rfl⟩
  have tower := appendTower u.legal pd (fun i => h.tower _ (ordinary i).1 (ordinary i).2)
    (by
      rw [u.last]
      intro i
      exact clear _ (Nat.lt_of_lt_of_le (ordinary i).1 h.highA))
  have full : Tower (n-count B) P (word c (us++a::vs)) := by
    have eq := count_ordinary h.low (show r ≤ n by omega)
    have sz : n-count B = (ranks (Ordinary B r)).length + 1 := by unfold count at *; omega
    rw [sz,word_append,word,e]
    exact tower.inc (u.letters.append (.cons₂ _ (List.nil_sublist _)))
  exact (towerFourOff t full h.off).repay (credit_cap ..)

/-- A high edge touching P must occur whenever two high disks move. -/
theorem touches_later (leg : LegalPath c xs) (qi : Q ≠ I) (pq : P ≠ Q) (pi : P ≠ I)
    (offQ : Avoids Q (word c xs)) (offI : Avoids I (high r c xs)) (two : TwoHigh r xs) :
    ∃ ls b rs, xs = ls++b::rs ∧ r ≤ b.1.val ∧ Touch (run c ls) b P := by
  have bad : ¬ Avoids P (high r c xs) := by
    intro offP
    obtain ⟨i,j,gi,gj,ne,vi,vj⟩ := two
    exact ne (only_one_high leg qi pq pi (offQ.sub (high_sub ..)) offI offP gi gj vi vj)
  clear leg offQ offI two
  induction xs generalizing c with
  | nil => exact False.elim (bad (by simp [high,Avoids]))
  | cons m ms ih =>
    by_cases hit : r ≤ m.1.val ∧ Touch c m P
    · exact ⟨[],m,ms,rfl,hit⟩
    have tail : ¬ Avoids P (high r (place c m.1 m.2) ms) := by
      intro ok
      apply bad
      simp only [high]
      split
      · exact ok
      · rename_i ge
        exact (Avoids.single (fun e => hit ⟨Nat.le_of_not_gt ge,.inl e⟩)
          (fun e => hit ⟨Nat.le_of_not_gt ge,.inr e⟩)).append ok
    obtain ⟨ls,b,rs,eq,ge,u⟩ := ih tail
    exact ⟨m::ls,b,rs,by simp [eq],ge,u⟩

end Hanoi.Replay
