module
public import Hanoi.FourStructureCross

/-! Bousch's four-peg distance bound, Theorem 2.9.
Use the first crossing of the largest disk out of the two cleared pegs.
Among the smaller disks initially on P consider the last rank T that
ever visits the fourth peg. Above it the selected disks move on three
pegs. This version works at a fixed cap and uses the essential-path
bound in the late-arrival case. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu FrameLevels IntervalBound Essential

variable {n : Nat} {P Q Y s z d : Fin 4}

private theorem fourth {a b c u v : Fin 4} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (ua : u ≠ a) (ub : u ≠ b) (uc : u ≠ c)
    (va : v ≠ a) (vb : v ≠ b) (vc : v ≠ c) : u=v := by omega

private theorem price_at_cross (ih : Prior n) (L : Nat)
    (c : Board n 4) (N : Fin n) (top : N.val+1=n)
    (xs ys : List (Move n 4)) (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y) (py : P ≠ Y)
    (src : c N = P) (leg : LegalPath c xs)
    (base : run c xs N=s) (step : Legal (run c xs) (N,z))
    (tail : LegalPath (place (run c xs) N z) ys)
    (never : (N,Y) ∉ xs)
    (last : ∀ i, run (place (run c xs) N z) ys i ≠ s ∧
      run (place (run c xs) N z) ys i ≠ d)
    (lower : ∀ l, L=l+1 → pile l c P n ≤ (xs ++ (N,z)::ys).length + penalty l) :
    pile L c P n ≤ (xs ++ (N,z)::ys).length + penalty L := by
  let w := run c xs
  let v := place w N z
  have eq : pile L c P n = pile L c P N.val + weight L N.val := by
    simpa only [top,src,ite_true] using pile_succ c L P N
  have wt : weight L N.val ≤ 2^L := Nat.min_le_left ..
  have pre := front_cost ih L N leg step
  rw [src] at pre
  have := belowMoves_length_le N xs
  have finish (cost : 2^L ≤ ys.length+1) :
      pile L c P n ≤ (xs ++ (N,z)::ys).length + penalty L := by
    rw [List.length_append,List.length_cons]
    omega
  have pair (i : Fin n) (lt : i < N) : v i ≠ s ∧ v i ≠ z := by
    simpa [v,w,place,Fin.ne_of_lt lt,base] using step.2 i lt
  obtain ⟨t₀,le₀,skip₀,mark₀⟩ := last_visitor N c P Y (xs ++ (N,z)::ys)
  let t := max t₀ (min (tri L) N.val)
  have le : t ≤ N.val := by dsimp [t]; omega
  have above : t₀ ≤ t := Nat.le_max_left ..
  have mark : ¬ t ≤ tri L → t=0 ∨ ∃ T : Fin n, t=T.val+1 ∧ c T=P ∧ (T,Y) ∈ xs ++ (N,z)::ys := by
    intro h
    have h' : t = t₀ := by dsimp [t] at *; omega
    rwa [h']
  have level : t < tri L → n ≤ tri L := by dsimp [t]; omega
  obtain ⟨k,f,ord,hits,up,lo⟩ := selection c P t N.val le (by omega)
  have high (i) : f i < N := (hits i).2.1
  have first (i) : c (f i)=P := (hits i).2.2
  have no (i) : (f i,Y) ∉ xs ++ (N,z)::ys :=
    skip₀ (f i) (Nat.le_trans above (hits i).1) (high i) (first i)
  have front (i) : (f i,Y) ∉ xs := fun h => no i (List.mem_append_left _ h)
  by_cases many : L ≤ k
  · have off := (away f c xs (fun i => by rw [first]; exact py) front).finish
    have initial (i) : v (f i)=d := by
      have a := pair _ (high i)
      have b : v (f i) ≠ Y := by simpa [v,w,place,Fin.ne_of_lt (high i)] using off i
      exact fourth sz sy zy a.1 a.2 b sd.symm dz dy
    have rest (i) : (f i,Y) ∉ ys :=
      fun h => no i (List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have later := (away f v ys (fun i => by rw [initial]; exact dy) rest).finish
    have final (i) : run v ys (f i)=z := by
      have a : run v ys (f i) ≠ s ∧ run v ys (f i) ≠ d := last (f i)
      have b : run v ys (f i) ≠ Y := later i
      exact fourth sd sy dy a.1 a.2 b sz.symm dz.symm zy
    have price := transfer_cost f ord (fun _ => true) (fun _ => rfl)
      dz dy zy tail initial final rest
    have bound := List.countP_le_length (p := fun _ : Move n 4 => true) (l := ys)
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) many
    apply finish
    omega
  cases L with
  | zero => omega
  | succ l =>
    have few : k ≤ l := by omega
    have weightBound : pile (l+1) c P n ≤ pile (l+1) c P t + (k+1)*2^(l+1) := by
      have := up (l+1)
      rw [Nat.succ_mul]
      omega
    by_cases low : t ≤ tri (l+1)
    · have sub := lower l rfl
      have change := pile_low c P l t low
      by_cases high : t < tri (l+1)
      · have := pile_low c P l n (level high)
        rw [penalty_step]; omega
      have plus := lo l (Nat.le_trans (tri_mono (show l ≤ l+1 by omega)) (by omega)) c P first
      have sat := cap_weight l (i:=N.val) (Nat.le_trans (tri_mono (show l ≤ l+1 by omega)) (by omega))
      have ex := pile_succ c l P N
      rw [top,src,ite_eq_left rfl,sat] at ex
      have mul := Nat.mul_le_mul_right (2^l) (show k+1 ≤ l+1 by omega)
      rw [Nat.pow_succ,← Nat.mul_assoc] at weightBound
      rw [penalty_step]
      rw [Nat.succ_mul] at mul
      rw [Nat.succ_mul] at weightBound
      omega
    rcases mark low with h|⟨T,ht,small,seen⟩
    · omega
    have tn : T < N := by omega
    have large : tri (l+1) ≤ T.val := by omega
    rcases List.mem_append.mp seen with amb | amb
    · have charge : pile (l+1) c P n ≤ pile (l+1) c P T.val + (k+2)*2^(l+1) := by
        rw [ht,pile_succ,ite_eq_left small] at weightBound
        have limit : weight (l+1) T.val ≤ 2^(l+1) := Nat.min_le_left ..
        rw [Nat.succ_mul]
        omega
      have lowerRanks (i) : T < f i := by have := (hits i).1; omega
      have chargeExtra : ∀ (e : Board n 4), (∀ i, e (f i)=d) →
          pile l e d (T.val+1) + k*2^l ≤ pile l e d N.val := by
        rw [← ht]
        exact fun e => lo l (Nat.le_trans (tri_mono (show l ≤ l+1 by omega)) (by omega)) e d
      obtain ⟨as,bs,e⟩ := List.mem_iff_append.mp amb
      subst xs
      exact early_crossing ih l T N tn large f few ord lowerRanks high py zy sd dy sz sy dz
        leg step src small first front never charge chargeExtra base tail last
    · rcases List.mem_cons.mp amb with h | h
      · have : T=N := congrArg Prod.fst h
        omega
      exact finish (late_crossing T large sd sz sy dz dy zy
        (fun i hi => pair i (Fin.lt_trans hi tn)) tail last h)

/-- The metric used in the four-peg appendix is derived from the
previously proved essential-path lower bound. -/
theorem bousch_distance : BouschDistance := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have prior : Prior n := ih
    intro L c ms P Q leg pq clear
    suffices ∀ l, pile l c P n ≤ ms.length+penalty l from this L
    have step (l : Nat)
        (prev : ∀ a, l=a+1 → pile a c P n ≤ ms.length+penalty a) :
        pile l c P n ≤ ms.length+penalty l := by
      by_cases zero : n=0
      · subst n
        exact Nat.zero_le _
      let N : Fin n := ⟨n-1,by omega⟩
      have top : N.val+1=n := by dsimp [N]; omega
      by_cases src : c N=P
      · obtain ⟨xs,z,ys,e,base,new,safe⟩ := crossing N c ms (fun i => i=P ∨ i=Q)
          (.inl src) (fun h => h.elim (clear N).1 (clear N).2)
        rw [e] at leg clear prev ⊢
        obtain ⟨lx,j,ly⟩ := (legalPath_append ..).mp leg
        rw [run_append,run] at clear
        have pz : P ≠ z := fun h => new (.inl h.symm)
        have qz : Q ≠ z := fun h => new (.inr h.symm)
        obtain ⟨a,b,ab,ap,aq,bp,bq,_⟩ := complementary P Q pq
        obtain ⟨Y,py,qy,zy⟩ : ∃ Y : Fin 4, P ≠ Y ∧ Q ≠ Y ∧ z ≠ Y := by
          by_cases h : z=a
          · exact ⟨b,bp.symm,bq.symm,by omega⟩
          · exact ⟨a,ap.symm,aq.symm,h⟩
        have never : (N,Y) ∉ xs := by
          intro mem
          exact (safe _ mem rfl).elim py.symm qy.symm
        rcases base with base|base
        · exact price_at_cross prior l c N top xs ys pq pz py qz qy zy py
            src lx base j ly never clear prev
        · exact price_at_cross prior l c N top xs ys pq.symm qz qy pz py zy py
            src lx base j ly never (fun i => (clear i).symm) prev
      · obtain ⟨sub,eq⟩ := project_below N c ms leg
        have price := prior _ N.isLt l _ _ P Q sub pq
          (fun i => by rw [eq]; exact clear (belowIndex N i))
        rw [pile_restrict] at price
        have high := pile_succ c l P N
        rw [top,ite_eq_right src] at high
        have := belowMoves_length_le N ms
        omega
    intro l
    induction l with
    | zero => exact step _ (by omega)
    | succ l sub =>
      apply step
      intro a e
      rw [show a=l by omega]
      exact sub

end Hanoi.FourStructure
end
