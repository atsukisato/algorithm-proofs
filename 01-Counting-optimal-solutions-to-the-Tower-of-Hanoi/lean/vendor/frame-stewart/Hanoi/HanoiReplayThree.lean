module

public import HanoiReplaySelect
public import HanoiGrosu

@[expose] public section

/-! Three pegs. The price with the first letter unavailable follows by
choosing the right side of the cut. -/
namespace Hanoi.Replay
open Essential

variable {p n μ D : Nat} {w : Word p}

theorem pair_of_scores {X Y : Word p} {a b d e : Nat}
    (left : Score μ X a d) (right : Score μ Y b e)
    (enough : 2*μ*n + d + e ≤ a+b+D) :
    ∃ i j, ∃ U V : Word p, Plays i U ∧ U.Sublist X ∧
      Plays j V ∧ V.Sublist Y ∧
      2*μ*n + U.length + V.length ≤ X.length + Y.length + μ*(i+j) + D := by
  obtain ⟨i,U,pu,su,hu⟩ := left
  obtain ⟨j,V,pv,sv,hv⟩ := right
  exact ⟨i,j,U,V,pu,su,pv,sv,by rw [Nat.mul_add]; omega⟩

theorem Plays.size (h : Plays n w) : n ≤ w.length := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact Grosu.disk_count n p c xs hx all

theorem two_size {W : Word 2} (h : Plays n W) : n ≤ 1 := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  by_cases hn : n ≤ 1
  · exact hn
  let d : Fin n := ⟨1,by omega⟩
  have no (b : Board n 2) (ys : List (Move n 2)) (leg : LegalPath b ys) : ¬Visits ys d := by
    induction ys generalizing b with
    | nil => simp [Visits]
    | cons a ys ih =>
      rw [visits_cons]
      intro v
      have eq := v.resolve_right (ih _ leg.2)
      let s : Fin n := ⟨0,by omega⟩
      have clear := leg.1.2 s (by rw [eq]; exact show s < d from Nat.zero_lt_succ _)
      have diff := leg.1.1
      omega
  exact False.elim (no c xs hx (all d))

theorem three_off_size {P : Fin 3} {W : Word 3} (h : Plays n W)
    (away : Avoids P W) : n ≤ 1 := by
  obtain ⟨_,v,_⟩ := h.shrink away
  exact two_size v

theorem pairThree (μ : Nat) : PairPrice 3 μ (2*μ) := by
  intro m c xs ys P Q _ lx ly ax ay seen
  have a := active c xs lx
  have b := active c ys ly
  have low := count_union seen
  have x := three_off_size a ax
  have y := three_off_size b ay
  have eq := Nat.mul_le_mul_left μ (show m ≤ count (Visits xs)+count (Visits ys) by omega)
  have small := Nat.mul_le_mul_left μ (show m ≤ 2 by omega)
  rw [Nat.mul_add] at eq
  rw [Nat.mul_comm μ 2] at small
  have result := pair_of_scores (n := m) (D := 2*μ)
    (a.keep (μ := μ) (D := 0) (Nat.le_refl _)) (b.keep (μ := μ) (D := 0) (Nat.le_refl _))
    (by rw [Nat.mul_assoc]; omega)
  simpa only [length_word] using result

def threeDeficit : Nat → Nat
  | 0 => 3
  | t+1 => 2*threeDeficit t + 2*2^(t+1) + 1

theorem threeLine (t : Nat) : Support 3 (2^(t+1)) (threeDeficit t) := by
  induction t with
  | zero =>
    intro n c xs leg all
    have h := Grosu.twice_minus_pairs n 2 c xs leg all
    change 2*n - 3 ≤ xs.length at h
    change 2*n ≤ xs.length + 3
    omega
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm,threeDeficit]
    exact ih.double (by decide) (pairThree _)

theorem three_exact (t : Nat) : threeDeficit t + 1 = 2^(t+1)*(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [threeDeficit,Nat.pow_succ 2 (t+1), Nat.mul_comm (2^(t+1)) 2, Nat.mul_assoc,
      show t.succ+2=t+2+1 from rfl,Nat.mul_add,Nat.mul_one]
    omega

theorem three_price_constant (t : Nat) :
    threeDeficit t + 2*2^(t+1) + 1 = 2^(t+1)*(t+4) := by
  have h := three_exact t
  rw [show t+4=t+2+2 from rfl,Nat.mul_add,Nat.mul_comm _ 2]
  omega

theorem freeThree (t : Nat) {W : Word 3} (h : Plays n W) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)) := by
  rw [← three_price_constant]
  exact Support.free (threeLine t) (by decide) (pairThree _) h

theorem freeThreeOff (t : Nat) {P : Fin 4} {W : Word 4} (h : Plays n W)
    (away : Avoids P W) : Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)) := by
  rw [← three_price_constant]
  exact Support.freeOff (threeLine t) (by decide) (pairThree _) h away

theorem suffix_trim {α : Type} {as bs cs : List α} (sub : as <:+ bs ++ cs)
    (bound : as.length ≤ cs.length) : as <:+ cs := by
  induction bs with
  | nil => simpa using sub
  | cons b bs ih =>
    obtain ⟨ds,h⟩ := sub
    cases ds with
    | nil =>
      have e := congrArg List.length h
      simp at e; omega
    | cons d ds =>
      exact ih ⟨ds,(List.cons.inj h).2⟩

/-- The first letter is counted but is unavailable in the replay.
If the right arm takes the entire word the left arm has length at
most one, and all but one disk must be active on the left. -/
theorem firstThree (t : Nat) {a : Edge 3} {W : Word 3} (h : Plays n (a::W)) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  obtain ⟨c,xs,lx,all,eq⟩ := h
  obtain ⟨f⟩ := fork (by decide) c xs lx all
  rw [eq] at f
  by_cases short : f.ys.length ≤ W.length
  · have inc : word f.v f.ys <:+ W :=
      suffix_trim (bs := [a]) f.suf (by rwa [length_word])
    obtain ⟨j,V,hv,sub,pay⟩ := f.rightPrice (threeLine t) (pairThree _)
    rw [List.length_cons,three_price_constant] at pay
    exact ⟨j,V,hv,sub.trans inc.sublist,by omega⟩
  · obtain ⟨m,V,add,play,_,off⟩ := f.missing
    have hi := three_off_size play off
    have lo := (active _ _ f.left).size
    rw [length_word] at lo
    have len := f.len
    rw [List.length_cons] at len
    have enough := Nat.mul_le_mul_left (2^(t+1)) (show 2*n ≤ t+4 by omega)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at enough
    exact Score.empty (by omega)

theorem firstThreeOff (t : Nat) {P : Fin 4} {a : Edge 4} {W : Word 4}
    (h : Plays n (a::W)) (away : Avoids P (a::W)) :
    Score (2^(t+1)) W (2*2^(t+1)*n) (2^(t+1)*(t+4)+1) := by
  obtain ⟨V,play,eq⟩ := h.shrink away
  cases V with
  | nil => simp at eq
  | cons b bs =>
    have tail := (List.cons.inj eq).2
    rw [← tail]
    exact (firstThree t play).map _ (fun _ _ => lift_inj P)

end Hanoi.Replay
