module
public import Hanoi.FourStructureSelect

/-! Price the path on either side of the first crossing by its largest rank.
A projected smaller path is measured using the induction hypothesis. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu IntervalBound Essential

variable {n k : Nat} {P Q Y s z d : Fin 4}

def Prior (n : Nat) : Prop :=
  ∀ m, m < n → ∀ l (c : Board m 4) (ms : List (Move m 4)) (P Q : Fin 4),
    LegalPath c ms → P ≠ Q → (∀ i, run c ms i ≠ P ∧ run c ms i ≠ Q) →
      pile l c P m ≤ ms.length + penalty l

theorem crossing (N : Fin n) (c : Board n 4) (ms : List (Move n 4))
    (S : Fin 4 → Prop) (src : S (c N)) (dst : ¬ S (run c ms N)) :
    ∃ xs z ys, ms = xs ++ (N,z)::ys ∧ S (run c xs N) ∧ ¬ S z ∧
      ∀ m ∈ xs, m.1=N → S m.2 := by
  classical
  induction ms generalizing c with
  | nil => exact False.elim (dst src)
  | cons m ms ih =>
    obtain ⟨i,u⟩ := m
    by_cases ok : S (place c i u N)
    · obtain ⟨xs,z,ys,e,A,B,C⟩ := ih _ ok dst
      refine ⟨(i,u)::xs,z,ys,by simp [e],A,B,?_⟩
      intro m hm eq
      rcases List.mem_cons.mp hm with rfl | mem
      · change i=N at eq
        subst i; simpa [place] using ok
      · exact C m mem eq
    · have : i=N := by
        apply Classical.byContradiction
        intro h
        exact ok (by simpa [place,Ne.symm h] using src)
      subst i
      exact ⟨[],u,ms,rfl,src,by simpa [place] using ok,by simp⟩

private theorem first_cut (b : Fin n) (xs : List (Move n 4)) (c : Board n 4)
    (leg : LegalPath c xs) (step : Legal (run c xs) (b,z)) :
    ∃ us vs u, xs = us ++ vs ∧ LegalPath c us ∧ Legal (run c us) (b,u) ∧
      run c us b = c b ∧ (u=z ∨ (b,u) ∈ xs) := by
  by_cases hit : Visits xs b
  · obtain ⟨us,u,vs,eq,idle⟩ := first_disk_move b xs hit
    rw [eq] at leg
    obtain ⟨h,j,_⟩ := (legalPath_append ..).mp leg
    exact ⟨us,(b,u)::vs,u,eq,h,j,run_stationary c b us idle,
      .inr (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self)⟩
  · exact ⟨xs,[],z,by simp,leg,step,run_stationary c b _ (fun m hm eq => hit ⟨m,hm,eq⟩),
      .inl rfl⟩

theorem front_cost (ih : Prior n) (l : Nat) (b : Fin n) {c : Board n 4}
    {xs : List (Move n 4)} (leg : LegalPath c xs) (step : Legal (run c xs) (b,z)) :
    pile l c (c b) b.val ≤ (belowMoves b xs).length + penalty l := by
  obtain ⟨us,vs,u,eq,h,j,base,_⟩ := first_cut b xs c leg step
  obtain ⟨a,e⟩ := project_below b _ _ h
  have price := ih _ b.isLt l _ _ (c b) u a (by simpa [base] using j.1)
    (fun i => by
      rw [e]
      simpa only [belowBoard,base] using j.2 (belowIndex b i) (show belowIndex b i < b from i.isLt))
  rw [pile_restrict] at price
  have sub : ∀ us : List (Move n 4),
      (belowMoves b us).length ≤ (belowMoves b (us ++ vs)).length := by
    intro as
    induction as with
    | nil => exact Nat.zero_le _
    | cons m as ih =>
      obtain ⟨i,u⟩ := m
      simp only [List.cons_append,belowMoves]
      split <;> simp [ih]
  rw [eq]
  exact Nat.le_trans price (Nat.add_le_add_right (sub us) _)

theorem backward_cost (ih : Prior n) (l : Nat) (T : Fin n) {c : Board n 4}
    {xs ys : List (Move n 4)} (leg : LegalPath c (xs ++ (T,Y)::ys)) :
    pile l (run c (xs ++ (T,Y)::ys)) Y T.val ≤ (belowMoves T ys).length + penalty l := by
  obtain ⟨_,arrival,ly⟩ := (legalPath_append ..).mp leg
  obtain ⟨a,e⟩ := project_below T _ _ ly
  obtain ⟨back,lb,finish,len⟩ := path_backwards _ _ a
  have price := ih _ T.isLt l _ _ Y _ lb arrival.1.symm (fun i => by
    rw [finish,below_place_dropped T T (Nat.lt_irrefl _)]
    exact (arrival.2 (belowIndex T i) (show belowIndex T i < T from i.isLt)).symm)
  rw [e,pile_restrict,len] at price
  rw [run_append,run]
  exact price

theorem below_budget (T : Fin n) (xs : List (Move n 4)) :
    (belowMoves T xs).length + xs.countP (fun m => decide (T < m.1)) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons m xs ih =>
    obtain ⟨i,u⟩ := m
    simp only [belowMoves,List.countP_cons,List.length_cons]
    split
    · simp [show ¬T < i by omega]; omega
    · split <;> omega

theorem transfer_before (f : Fin k → Fin n) (ord : ∀ i j, i < j → f i < f j)
    (N T : Fin n) (low : ∀ i, T < f i) (high : ∀ i, f i < N)
    (py : P ≠ Y) (zy : z ≠ Y) {c : Board n 4} {xs : List (Move n 4)}
    (leg : LegalPath c xs) (step : Legal (run c xs) (N,z)) (src : c N = P)
    (first : ∀ i, c (f i) = P) (no : ∀ i, (f i,Y) ∉ xs) (never : (N,Y) ∉ xs) :
    2^k ≤ xs.countP (fun m => decide (T < m.1)) + 1 := by
  obtain ⟨us,vs,u,eq,h,j,base,hu⟩ := first_cut N xs c leg step
  have pu : P ≠ u := by simpa [base,src] using j.1
  have uy : u ≠ Y := by
    rcases hu with rfl|m
    · exact zy
    · exact fun e => never (e ▸ m)
  obtain ⟨a,b,ab,ap,au,bp,bu,_⟩ := complementary P u pu
  obtain ⟨R,rp,ru,ry⟩ : ∃ R : Fin 4, R ≠ P ∧ R ≠ u ∧ R ≠ Y := by
    by_cases e : a=Y
    · exact ⟨b,bp,bu,by omega⟩
    · exact ⟨a,ap,au,e⟩
  have off := away f c us (Y := Y) (fun i => by rw [first]; exact py)
    (fun i mem => no i (by rw [eq]; exact List.mem_append_left _ mem))
  have last : ∀ i, run c us (f i)=R := by
    intro i
    have a : run c us (f i) ≠ Y := off.finish i
    have b : run c us (f i) ≠ P ∧ run c us (f i) ≠ u := by
      simpa [base,src] using j.2 (f i) (high i)
    omega
  have cost := transfer_cost f ord (fun i => decide (T<i)) (fun i => decide_eq_true (low i))
    rp.symm py ry h first last (fun i mem => no i (by rw [eq]; exact List.mem_append_left _ mem))
  rw [eq,List.countP_append]
  omega

theorem late_crossing {l : Nat} (T : Fin n) (large : tri (l+1) ≤ T.val)
    (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y) (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    {c : Board n 4} {zs : List (Move n 4)}
    (first : ∀ i, i < T → c i ≠ s ∧ c i ≠ z) (leg : LegalPath c zs)
    (last : ∀ i, run c zs i ≠ s ∧ run c zs i ≠ d) (hit : (T,Y) ∈ zs) :
    2^(l+1) ≤ zs.length + 1 := by
  obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp hit
  rw [e] at leg last
  obtain ⟨lx,arrive,ly⟩ := (legalPath_append ..).mp leg
  obtain ⟨px,ex⟩ := project_below T _ _ lx
  obtain ⟨py,ey⟩ := project_below T _ _ ly
  rw [below_place_dropped T T (Nat.lt_irrefl _) _ _] at py ey
  have h : LegalPath (belowBoard T c) (belowMoves T xs ++ belowMoves T ys) :=
    (legalPath_append ..).mpr ⟨px,by rwa [ex]⟩
  have a (i) : belowBoard T c i ≠ s ∧ belowBoard T c i ≠ z :=
    first _ (show belowIndex T i < T from i.isLt)
  have b (i) : run (belowBoard T c) (belowMoves T xs) i ≠ run c xs T ∧
      run (belowBoard T c) (belowMoves T xs) i ≠ Y := by
    rw [ex]; exact arrive.2 _ (show belowIndex T i < T from i.isLt)
  have g (i) : run (belowBoard T c) (belowMoves T xs ++ belowMoves T ys) i ≠ s ∧
      run (belowBoard T c) (belowMoves T xs ++ belowMoves T ys) i ≠ d := by
    rw [run_append,ex,ey]
    simpa only [run_append,run,belowBoard] using last (belowIndex T i)
  have p := late_price large (four_late_essential sd sz sy dz dy zy arrive.1 a h b g)
  have := belowMoves_length_le T xs
  have := belowMoves_length_le T ys
  rw [e,List.length_append,List.length_cons]
  omega

theorem early_crossing (ih : Prior n) (l : Nat)
    (T N : Fin n) (tn : T < N) (large : tri (l+1) ≤ T.val)
    (f : Fin k → Fin n) (few : k ≤ l) (ord : ∀ i j, i < j → f i < f j)
    (low : ∀ i, T < f i) (high : ∀ i, f i < N)
    (py : P ≠ Y) (zy : z ≠ Y) (sd : s ≠ d) (dy : d ≠ Y) (sz : s ≠ z)
    (sy : s ≠ Y) (dz : d ≠ z)
    {c : Board n 4} {xs ys zs : List (Move n 4)}
    (leg : LegalPath c (xs ++ (T,Y)::ys))
    (step : Legal (run c (xs ++ (T,Y)::ys)) (N,z))
    (src : c N = P) (small : c T=P)
    (first : ∀ i, c (f i) = P) (no : ∀ i, (f i,Y) ∉ xs ++ (T,Y)::ys)
    (never : (N,Y) ∉ xs ++ (T,Y)::ys)
    (cost : pile (l+1) c P n ≤ pile (l+1) c P T.val + (k+2)*2^(l+1))
    (extra : ∀ (e : Board n 4), (∀ i, e (f i)=d) →
      pile l e d (T.val+1) + k*2^l ≤ pile l e d N.val)
    (base : run c (xs ++ (T,Y)::ys) N = s)
    (tail : LegalPath (place (run c (xs ++ (T,Y)::ys)) N z) zs)
    (last : ∀ i, run (place (run c (xs ++ (T,Y)::ys)) N z) zs i ≠ s ∧
       run (place (run c (xs ++ (T,Y)::ys)) N z) zs i ≠ d) :
    pile (l+1) c P n ≤ ((xs ++ (T,Y)::ys) ++ (N,z)::zs).length + penalty (l+1) := by
  let w := run c (xs ++ (T,Y)::ys)
  let v := place w N z
  have pair : ∀ i, i < N → w i=Y ∨ w i=d := by
    intro i hi
    have a : w i ≠ s ∧ w i ≠ z := by simpa only [base] using step.2 i hi
    omega
  have split : Supported (belowBoard T w) Y d :=
    fun i => pair _ (Fin.lt_trans (show belowIndex T i < T from i.isLt) tn)
  have cover := cover_piles l _ split
  rw [pile_restrict,pile_restrict] at cover
  have off := (away f c _ (fun i => by rw [first]; exact py) no).finish
  have fixed : ∀ i, w (f i)=d := fun i => (pair (f i) (high i)).resolve_left (off i)
  have join := extra w fixed
  have le := pile_mono w l d (show T.val ≤ T.val+1 by omega)
  have after := project_below N _ _ tail
  have costD := ih _ N.isLt l _ _ d s after.1 sd.symm
    (fun i => by rw [after.2]; exact (last (belowIndex N i)).symm)
  rw [below_place_dropped N N (Nat.lt_irrefl _),pile_restrict] at costD
  change pile l w d N.val ≤ _ at costD
  have bound := belowMoves_length_le N zs
  have costY : pile l w Y T.val ≤ (belowMoves T ys).length + penalty l :=
    backward_cost ih l T leg
  obtain ⟨lx,arrive,_⟩ := (legalPath_append ..).mp leg
  have early := front_cost ih l T lx arrive
  rw [small] at early
  have largeCost := transfer_before f ord N T low high py zy leg step src first no never
  simp only [List.countP_append,List.countP_cons,Fin.lt_irrefl,decide_false,
    Bool.false_eq_true,ite_false,Nat.add_zero] at largeCost
  have := below_budget T xs
  have := below_budget T ys
  apply early_price c P (b := (belowMoves T ys).length + zs.length)
    large few cost early
  · omega
  · simp only [List.length_append,List.length_cons]; omega

end Hanoi.FourStructure
end
