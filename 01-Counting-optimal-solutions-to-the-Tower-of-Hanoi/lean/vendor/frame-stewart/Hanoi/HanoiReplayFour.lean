module

public import HanoiReplayTower

@[expose] public section

/-! Prices for two arms each using three of four pegs. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound

variable {n p r : Nat} {A B : Fin p}

def OneEdge (A B : Fin p) (w : Word p) := ∀ e ∈ w, e = edge A B

theorem OneEdge.sub {U V : Word p} (h : OneEdge A B V) (inc : U.Sublist V) :
    OneEdge A B U := fun e he => h e (inc.subset he)

theorem edge_cases {a b : Fin p} (eq : edge a b = edge A B) :
    a = A ∧ b = B ∨ a = B ∧ b = A := by
  unfold edge at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;> omega

theorem OneEdge.tail {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) :
    OneEdge A B (high r (place c a.1 a.2) xs) := by
  simp only [high] at h
  split at h
  · exact h
  · exact fun e he => h e (List.mem_cons_of_mem _ he)

theorem OneEdge.head {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : OneEdge A B (high r c (a::xs))) (ge : r ≤ a.1.val) : edge (c a.1) a.2 = edge A B := by
  simp only [high,if_neg (Nat.not_lt_of_le ge)] at h
  exact h _ List.mem_cons_self

theorem OneEdge.starts {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) {i : Fin n} (ge : r ≤ i.val) (v : Visits xs i) :
    c i = A ∨ c i = B := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    by_cases hi : a.1 = i
    · subst i; have := edge_cases (h.head ge); omega
    · have z := ih h.tail (((visits_cons ..).mp v).resolve_left hi)
      simpa [place,Ne.symm hi] using z

theorem OneEdge.blocks {c : Board n p} {xs : List (Move n p)}
    (h : OneEdge A B (high r c xs)) (leg : LegalPath c xs) {i j : Fin n}
    (ge : r ≤ i.val) (lt : i < j) (hi : c i = A ∨ c i = B) : ¬Visits xs j := by
  induction xs generalizing c with
  | nil => simp [Visits]
  | cons a xs ih =>
    intro v
    rcases (visits_cons ..).mp v with eq | seen
    · subst j
      have e := edge_cases (h.head (by omega))
      have clear := leg.1.2 i lt
      rcases e with ⟨ea,eb⟩ | ⟨ea,eb⟩
      · exact hi.elim (fun u => clear.1 (u.trans ea.symm)) (fun u => clear.2 (u.trans eb.symm))
      · exact hi.elim (fun u => clear.2 (u.trans eb.symm)) (fun u => clear.1 (u.trans ea.symm))
    · apply ih h.tail leg.2 _ seen
      by_cases eq : i = a.1
      · subst i; simp [place]; have := edge_cases (h.head ge); omega
      · simpa [place,eq] using hi

theorem OneEdge.first (c : Board n p) (us : List (Move n p)) {i : Fin n} {D : Fin p}
    {vs : List (Move n p)} (h : OneEdge A B (high i.val c (us ++ (i,D)::vs)))
    (idle : ∀ a ∈ us, a.1 ≠ i) (ne : c i ≠ A) : D = A := by
  induction us generalizing c with
  | nil =>
    have eq := edge_cases (OneEdge.head (a := (i,D)) (xs := vs) h (Nat.le_refl _))
    simp only at eq; omega
  | cons a us ih =>
    rw [List.cons_append] at h
    exact ih _ h.tail (fun b hb => idle b (List.mem_cons_of_mem _ hb))
      (by simpa [place,Ne.symm (idle _ List.mem_cons_self)] using ne)

/-- For a group active on a path, suppose every member starting off A
and all larger disks use only one edge incident with A. Then the whole
group admits a replay starting on A. -/
theorem towerGroup (S : Fin n → Prop) (c : Board n p) (xs : List (Move n p))
    (leg : LegalPath c xs) (vis : ∀ i, S i → Visits xs i) (A : Fin p)
    (single : ∀ i : Fin n, S i → c i ≠ A → ∃ B, OneEdge A B (high i.val c xs)) :
    Tower (count S) A (word c xs) := by
  let f := (ranks S).get
  have order : ∀ i j, i < j → f i < f j := order_get _ (ranks_sorted S)
  obtain ⟨ys,ly,_,sub,hit,_,inc⟩ := select f order c xs leg
  have inS (i) : S (f i) := (mem_ranks (A := S)).mp (List.get_mem _ i)
  have all i := hit i (vis _ (inS i))
  have one (i) (ne : (c ∘ f) i ≠ A) :
      ∃ B, OneEdge A B (high i.val (c ∘ f) ys) := by
    obtain ⟨B,h⟩ := single _ (inS i) ne
    refine ⟨B,h.sub (inc _ _ ?_)⟩
    intro j hj
    by_cases eq : i = j
    · subst j; exact Nat.le_refl _
    · exact Nat.le_of_lt (order i j (by omega))
  apply Tower.inc _ sub
  apply toTower _ _ ly all
  intro j ne
  obtain ⟨B,h⟩ := one j ne
  have cj := h.starts (Nat.le_refl _) (all j)
  refine ⟨?_,fun us D vs eq idle => OneEdge.first _ us (eq ▸ h) idle ne⟩
  intro i diff
  have lt : i < j := by
    apply Classical.byContradiction
    intro bad
    exact h.blocks ly (Nat.le_refl _) (by omega) cj (all i)
  refine ⟨lt,?_⟩
  apply Classical.byContradiction
  intro ni
  obtain ⟨_,h'⟩ := one i ni
  exact h'.blocks ly (Nat.le_refl _) lt (h'.starts (Nat.le_refl _) (all i)) (all j)

theorem proper (c : Board n p) (xs : List (Move n p)) (leg : LegalPath c xs) :
    ∀ e ∈ word c xs, e.1 < e.2 := by
  induction xs generalizing c with
  | nil => simp [word]
  | cons a xs ih =>
    rw [word]
    intro e he
    rcases List.mem_cons.mp he with rfl | v
    · have ne : c a.1 ≠ a.2 := leg.1.1
      unfold edge; split <;> simp only <;> omega
    · exact ih _ leg.2 _ v

theorem OneEdge.of_four {P Q I : Fin 4} {W : Word 4} (diff : P ≠ Q)
    (ip : I ≠ P) (iq : I ≠ Q) (off : Avoids Q W) (locked : Avoids I W)
    (valid : ∀ e ∈ W, e.1 < e.2) : ∃ T, OneEdge P T W := by
  by_cases empty : W = []
  · exact ⟨P,by simp [empty,OneEdge]⟩
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil W empty
  have u := off _ ha
  have v := locked _ ha
  have lt := valid _ ha
  have ex : ∃ T, T ≠ P ∧ T ≠ I ∧ T ≠ Q := by
    by_cases h : a.1 = P
    · exact ⟨a.2,by omega,v.2,u.2⟩
    · exact ⟨a.1,h,v.1,u.1⟩
  obtain ⟨T,tp,ti,tq⟩ := ex
  have cover (b : Fin 4) (bq : b ≠ Q) (bi : b ≠ I) : b = P ∨ b = T := by omega
  refine ⟨T,?_⟩
  rintro ⟨b,d⟩ h
  have hb := cover b (off _ h).1 (locked _ h).1
  have hd := cover d (off _ h).2 (locked _ h).2
  have bd : b < d := valid _ h
  unfold edge; split <;> congr 1 <;> omega

/-- One side has an earlier exterior blocker for every exterior member
on the other. An empty set is allowed. -/
theorem earlier (U V : Fin n → Prop) :
    (∀ i, U i → ∃ j, V j ∧ j ≤ i) ∨ (∀ j, V j → ∃ i, U i ∧ i ≤ j) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  obtain ⟨i,h⟩ := Classical.not_forall.mp no
  have hi : U i := Classical.byContradiction (fun neg => h (fun a => False.elim (neg a)))
  intro j hj
  exact ⟨i,hi,Nat.le_of_not_gt (fun gt => h (fun _ => ⟨j,hj,Nat.le_of_lt gt⟩))⟩

theorem fourTowerArm (c : Board n 4) (xs ys : List (Move n 4))
    (P Q : Fin 4) (diff : P ≠ Q) (ly : LegalPath c ys)
    (ax : Avoids P (word c xs)) (ay : Avoids Q (word c ys))
    (sep : ∀ i, Visits xs i → ¬Visits ys i)
    (earlierX : ∀ i, Visits ys i ∧ c i ≠ P → ∃ j, (Visits xs j ∧ c j ≠ Q) ∧ j ≤ i) :
    Tower (count (Visits ys)) P (word c ys) := by
  apply towerGroup _ _ _ ly (fun _ => id)
  intro i vi ne
  obtain ⟨j,⟨vj,off⟩,le⟩ := earlierX i ⟨vi,ne⟩
  have h := high_sub i.val c ys
  exact OneEdge.of_four diff (ax.start vj) off (ay.sub h) (locked j le c ys ly (sep j vj))
    (fun e he => proper c ys ly e (h.subset he))

theorem pairFour (t : Nat) :
    PairPrice 4 (2^(t+1)) (2*2^(t+1)*(t+3)+1) := by
  intro m c xs ys P Q diff lx ly ax ay seen
  let μ := 2^(t+1)
  let D := 2*μ*(t+3)+1
  have a := freeThreeOff t (active c xs lx) ax
  have b := freeThreeOff t (active c ys ly) ay
  have eq := count_union seen
  have normal : μ*(t+2) + μ*(t+4) = 2*μ*(t+3) := by
    simp only [Nat.mul_add,Nat.mul_assoc]; omega
  by_cases sep : ∀ i, Visits xs i → ¬Visits ys i
  · have tot := Nat.mul_le_mul_left (2*μ)
      (show m ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add] at tot
    rcases earlier (fun i => Visits ys i ∧ c i ≠ P) (fun i => Visits xs i ∧ c i ≠ Q)
      with l | r
    · have cost := towerThreeOff t (fourTowerArm c xs ys P Q diff ly ax ay sep l) ay
      have paid := pair_of_scores (n := m) (D := D) a cost (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
    · have cost := towerThreeOff t (fourTowerArm c ys xs Q P diff.symm lx ay ax
        (fun i hy hx => sep i hx hy) r) ax
      have paid := pair_of_scores (n := m) (D := D) cost b (by
        dsimp only [D,μ] at *; omega)
      simpa only [length_word] using paid
  · obtain ⟨i,h⟩ := Classical.not_forall.mp sep
    have both : Visits xs i ∧ Visits ys i :=
      Classical.byContradiction (fun no => h (fun x y => no ⟨x,y⟩))
    have pos : 0 < count (fun i => Visits xs i ∧ Visits ys i) :=
      List.length_pos_of_mem (mem_ranks.mpr both)
    have tot := Nat.mul_le_mul_left (2*μ)
      (show m+1 ≤ count (Visits xs) + count (Visits ys) by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at tot
    have step : μ*(t+4) = μ*(t+3)+μ := by rw [show t+4=t+3+1 from rfl,Nat.mul_add,Nat.mul_one]
    have paid := pair_of_scores (n := m) (D := D) a b (by
      dsimp only [D,μ] at *
      rw [Nat.mul_assoc 2 _ (t+3)]
      omega)
    simpa only [length_word] using paid

def fourDeficit : Nat → Nat
  | 0 => 6
  | t+1 => 2*fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1

theorem fourLine (t : Nat) : Support 4 (2^(t+1)) (fourDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 3 c xs leg all
    change 2*n - 6 ≤ xs.length at h
    change 2*n ≤ xs.length + 6
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,fourDeficit]
    exact ih.double (by decide) (pairFour t)

theorem four_price_constant (t : Nat) :
    fourDeficit t + (2*2^(t+1)*(t+3)+1) + 1 = 2^(t+1)*tri (t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change fourDeficit (t+1) + (2*2^(t+1+1)*(t+4)+1) + 1 = 2^(t+1+1)*tri (t+4+1)
    rw [fourDeficit,Nat.pow_succ 2 (t+1),Nat.mul_comm (2^(t+1)) 2,tri_succ (t+4)]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at ih ⊢
    omega

theorem freeFour (t : Nat) {w : Word 4} (h : Plays n w) :
    Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*tri (t+4)) := by
  rw [← four_price_constant]
  exact Support.free (fourLine t) (by decide) (pairFour t) h

theorem freeFourOff (t : Nat) {P : Fin 5} {w : Word 5} (h : Plays n w)
    (off : Avoids P w) : Score (2^(t+1)) w (2*2^(t+1)*n) (2^(t+1)*tri (t+4)) := by
  rw [← four_price_constant]
  exact Support.freeOff (fourLine t) (by decide) (pairFour t) h off

end Hanoi.Replay
