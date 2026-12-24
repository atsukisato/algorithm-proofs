module

public import HanoiReplayFiveCases

@[expose] public section

/-! A first edge and a short three-peg preparation may be charged
without making either available to the replay. -/
namespace Hanoi.Replay
open Essential FrameLevels IntervalBound

variable {p n m t : Nat} {W : Word p}

theorem Plays.tail_active {a : Edge p} (h : Plays n (a::W)) :
    ∃ k, n ≤ k+1 ∧ Plays k W := by
  obtain ⟨c,xs,leg,all,eq⟩ := h
  cases xs with
  | nil => simp [word] at eq
  | cons b xs =>
    rw [word,List.cons.injEq] at eq
    have union := count_union (A := Visits xs) (B := Visits [b]) (fun i =>
      ((visits_cons ..).mp (all i)).elim (fun e => .inr ⟨_,List.mem_cons_self,e⟩) Or.inl)
    have size := (active c [b] ⟨leg.1,trivial⟩).size
    rw [length_word,List.length_singleton] at size
    exact ⟨_,by omega,eq.2 ▸ active _ _ leg.2⟩

theorem three_off_line {P : Fin 4} {U : Word 4}
    (play : Plays n U) (off : Avoids P U) (t : Nat) :
    2^(t+1)*n + 1 ≤ U.length + 2^(t+1)*(t+2) := by
  obtain ⟨V,pv,rfl⟩ := play.shrink off
  have h := Support.play (threeLine t) pv
  rw [List.length_map,← three_exact]
  omega

private theorem prep_size {a : Edge 4} {P : Fin 4} {U V : Word 4}
    (play : Plays n U) (pre : U <+: a::V) (away : Avoids P V)
    (len : V.length < 2^(t+2)) : n ≤ t+4 := by
  cases U with
  | nil => have := play.size; simp at this; omega
  | cons b U =>
    have sub := (List.cons_prefix_cons.mp pre).2
    obtain ⟨k,hi,rest⟩ := play.tail_active
    have h := three_off_line rest (away.sub sub.sublist) t
    have bound := sub.length_le
    rw [Nat.pow_succ 2 (t+1)] at len
    by_cases large : t+4 ≤ k
    · have mul := Nat.mul_le_mul_left (2^(t+1)) large
      rw [show t+4=t+2+2 from rfl,Nat.mul_add] at mul
      omega
    · omega

private theorem tri_limit (t : Nat) : tri (t+4) ≤ 2^(t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have room : t+5 ≤ tri (t+4) := by
      have h := tri_mono (show 1 ≤ t+3 by omega)
      change 1 ≤ tri (t+3) at h
      rw [tri_succ (t+3)]; omega
    change tri (t+4+1) ≤ 2^(t+4+1)
    rw [tri_succ (t+4),Nat.pow_succ 2 (t+4)]
    omega

private theorem tri_grows (t : Nat) : 2*t+5 ≤ tri (t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 2*(t+1)+5 ≤ tri (t+3+1)
    rw [tri_succ]; omega

private theorem boundary (t : Nat) :
    2^(t+1)*tri (t+4) ≤ 2^(tri (t+3)-2)+(t+4) := by
  cases t with
  | zero => decide
  | succ t =>
    have exp : (t+1+1)+(t+1+4) ≤ tri (t+1+3)-2 := by
      change _ ≤ tri (t+3+1)-2
      rw [tri_succ]; have := tri_grows t; omega
    have cost := Nat.mul_le_mul_left (2^(t+1+1)) (tri_limit (t+1))
    rw [← Nat.pow_add] at cost
    exact Nat.le_trans (Nat.le_trans cost (Nat.pow_le_pow_right (by decide) exp)) (Nat.le_add_right ..)

/-- Even allowing a different disk assignment in the prefix, the
three-peg suffix is long enough if the right arm crosses the boundary. -/
private theorem beyond (t n c m L : Nat) (big : tri (t+4) ≤ n)
    (split : m+c=n) (few : c ≤ t+4)
    (line : 2^(tri (t+3)-2)*m + 1 ≤ L + 2^(tri (t+3)-2)*(tri (t+3)-1)) :
    2*2^(t+1)*n + 1 ≤ c+L + 2^(t+1)*tri (t+4) := by
  let u := tri (t+3)
  let v := tri (t+4)
  let μ := 2^(t+1)
  let B := 2^(u-2)
  have grow : 2*μ ≤ B := by
    have small : t+1+1 ≤ u-2 := by dsimp [u]; have := tri_grows t; omega
    rw [Nat.mul_comm,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) small
  have vu : v = u+(t+4) := by unfold u v; rw [tri_succ (t+3)]; omega
  have pos : 1 ≤ u := by dsimp [u]; have := tri_grows t; omega
  let a := n-v
  let b := t+4-c
  have nval : n = v+a := by unfold a v; omega
  have cval : c+b=t+4 := by unfold b; omega
  have mval : B*m = B*(u-1) + B + B*a + B*b := by
    have e : m=(u-1)+1+a+b := by omega
    rw [e,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have step := Nat.mul_le_mul_right a grow
  have extra : b ≤ B*b := Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)
  have initial : μ*v ≤ B+(t+4) := boundary t
  change B*m+1 ≤ L+B*(u-1) at line
  change 2*μ*n + 1 ≤ c+L + μ*v
  rw [nval,Nat.mul_add,Nat.mul_assoc 2 μ v]
  omega

theorem prefixedFour (t : Nat) {a : Edge 4} {P : Fin 4} {U V : Word 4}
    (aug : Plays (n+1) ((a::U) ++ V)) (suffix : Plays n V)
    (away : Avoids P U) (len : U.length < 2^(t+2)) :
    Score (2^(t+1)) V (2*2^(t+1)*(n+1)) (freeCharge t + (a::U).length) := by
  by_cases small : n+1 < tri (t+4)
  · apply suffix.keep
    have fit := Nat.mul_le_mul_left (2^(t+1)) (show n+1+1 ≤ tri (t+4) by omega)
    unfold freeCharge
    rw [Nat.mul_assoc]
    simp only [Nat.mul_add,Nat.mul_one] at fit ⊢
    omega
  obtain ⟨c,xs,lx,all,eq⟩ := aug
  obtain ⟨f⟩ := fork (by decide) c xs lx all
  rw [eq] at f
  by_cases contained : f.ys.length ≤ V.length
  · have inc := suffix_trim f.suf (by rwa [length_word])
    obtain ⟨j,Z,pz,sub,pay⟩ := f.rightPrice (fourLine t) (pairFour t)
    rw [List.length_append,four_price_constant] at pay
    exact ⟨j,Z,pz,sub.trans inc.sublist,by unfold freeCharge; omega⟩
  have cost := f.len
  rw [List.length_append] at cost
  have pre : (word f.u f.xs).reverse <+: a::U := by
    have h := f.pre.reverse
    rw [List.reverse_append] at h
    have fit : (word f.u f.xs).reverse.reverse.length ≤ (a::U).reverse.length := by
      simp only [List.length_reverse,length_word]; omega
    simpa only [List.reverse_reverse] using (suffix_trim h fit).reverse
  have short := prep_size (active _ _ f.left).reverse pre away len
  have size := (active _ _ f.left).size
  rw [length_word] at size
  obtain ⟨m,Z,sum,hz,inc,off⟩ := f.missing
  have lim := inc.length_le
  rw [length_word] at lim
  have line := three_off_line hz off (tri (t+3)-3)
  have lo := tri_grows t
  rw [show tri (t+3)-3+1=tri (t+3)-2 by omega,show tri (t+3)-3+2=tri (t+3)-1 by omega] at line
  have enough := beyond t (n+1) _ m _ (by omega) sum short line
  exact Score.empty (by unfold freeCharge; omega)

theorem Plays.omit {k : Nat} {P : Fin (k+2)} {U : Word (k+2)} (play : Plays n U)
    (off : Avoids P U) : Plays n (U.map (renameEdge (omitPeg P))) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := play
  obtain ⟨ys,ly,_,eq,v⟩ := relabel (omitPeg P) (· ≠ P) (fun _ _ => omit_inj)
    c xs hx (fun i => off.start (all i)) off.dests
  exact ⟨_,ys,ly,fun i => v i (all i),eq⟩

theorem Avoids.mapOmit {k : Nat} {P Q : Fin (k+2)} {U : Word (k+2)}
    (away : Avoids P U) (off : Avoids Q U) (ne : P ≠ Q) :
    Avoids (omitPeg P Q) (U.map (renameEdge (omitPeg P))) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have l : omitPeg P a.1 ≠ omitPeg P Q :=
    fun h => (off a ha).1 (omit_inj (away a ha).1 ne.symm h)
  have r : omitPeg P a.2 ≠ omitPeg P Q :=
    fun h => (off a ha).2 (omit_inj (away a ha).2 ne.symm h)
  unfold renameEdge edge
  split <;> simp only <;> omega

/-- Form needed for a single extra bottom move followed by the reverse
of a three-peg gathering. Only the suffix can be used for the replay. -/
theorem prefixedFive (t : Nat) {a : Edge 5} {P Q : Fin 5} {U V : Word 5}
    (aug : Plays (n+1) ((a::U) ++ V)) (suffix : Plays n V) (ne : P ≠ Q)
    (off : Avoids P ((a::U) ++ V)) (away : Avoids Q U) (len : U.length < 2^(t+2)) :
    Score (2^(t+1)) V (2*2^(t+1)*(n+1)) (freeCharge t + (a::U).length) := by
  have su := off.sub (List.sublist_append_right ..)
  have pr := off.sub ((List.Sublist.cons a (List.Sublist.refl U)).trans
    (List.sublist_append_left ..))
  have path := aug.omit off
  rw [List.map_append,List.map_cons] at path
  have price := prefixedFour t path (suffix.omit su) (pr.mapOmit away ne)
    (by rwa [List.length_map])
  have restored := price.map (liftPeg P) (fun _ _ => lift_inj P)
  obtain ⟨c,xs,_,_,rfl⟩ := suffix
  rw [su.restore,List.length_cons,List.length_map] at restored
  exact restored

end Hanoi.Replay
