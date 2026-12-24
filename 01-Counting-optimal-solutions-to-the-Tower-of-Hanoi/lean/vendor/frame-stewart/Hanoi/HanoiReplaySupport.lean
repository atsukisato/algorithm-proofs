module

public import HanoiReplayCut

@[expose] public section

/-! Passing from prices of two projected arms to a supporting line at
twice the slope. Induction on the slope leaves the replay sizes unrestricted. -/
namespace Hanoi.Replay
open Essential GrosuCut

variable {p n μ K D : Nat} {w : Word p}

/-- A supporting line for the minimum length of an essential path. -/
def Support (p μ K : Nat) : Prop :=
  ∀ {n} (c : Board n p) (xs : List (Move n p)), LegalPath c xs →
    (∀ i, Visits xs i) → μ*n ≤ xs.length + K

def PairPrice (p μ D : Nat) : Prop :=
  ∀ {m} (c : Board m p) (xs ys : List (Move m p)) (P Q : Fin p), P ≠ Q →
    LegalPath c xs → LegalPath c ys → Avoids P (word c xs) → Avoids Q (word c ys) →
    (∀ i, Visits xs i ∨ Visits ys i) →
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word c xs) ∧
      Plays j Y ∧ Y.Sublist (word c ys) ∧
      2*μ*m + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D

theorem Support.play (s : Support p μ K) (h : Plays n w) : μ*n ≤ w.length + K := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  rw [length_word]
  exact s c xs hx all

private theorem liftPair {r : Nat} (hr : r ≤ n) (u v : Board n p)
    (xs ys : List (Move n p)) (P Q : Fin p) (diff : P ≠ Q)
    (left : LegalPath u xs) (right : LegalPath v ys)
    (loL : Covers r xs) (loR : Covers r ys)
    (seen : ∀ i, Visits xs i ∨ Visits ys i)
    (common : ∀ i : Fin n, r ≤ i.val → u i = v i)
    (offL : Avoids P (high r u xs)) (offR : Avoids Q (high r v ys))
    (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word u xs) ∧
      Plays j Y ∧ Y.Sublist (word v ys) ∧
      2*μ*n + X.length + Y.length ≤ xs.length + ys.length + μ*(i+j) + D := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hr
  subst n
  obtain ⟨as,la,ea,va⟩ := projectUpper r u xs left
  obtain ⟨bs,lb,eb,vb⟩ := projectUpper r v ys right
  have eq : upper (r := r) u = upper (r := r) v :=
    funext (fun i => common (Fin.natAdd r i) (Nat.le_add_right ..))
  rw [← eq] at lb eb
  obtain ⟨i,j,A,B,pa,sa,pb,sb,cost⟩ := q (upper u) as bs P Q diff la lb
    (by rwa [ea]) (by rwa [eb]) (fun i => (seen (Fin.natAdd r i)).imp (va i) (vb i))
  rw [ea] at sa
  rw [eb] at sb
  obtain ⟨X,px,sx,lx⟩ := reinsert r u xs left loL sa pa
  obtain ⟨Y,py,sy,ly⟩ := reinsert r v ys right loR sb pb
  rw [← ea,length_word] at lx
  rw [← eb,length_word] at ly
  refine ⟨_,_,X,Y,px,sx,py,sy,?_⟩
  simp only [Nat.mul_add,Nat.mul_assoc] at cost ⊢
  omega

/-- Replays on both sides of a fork, each still in its own arm. -/
theorem Fork.price (f : Fork n w) (q : PairPrice p μ D) :
    ∃ i j, ∃ X Y : Word p, Plays i X ∧ X.Sublist (word f.u f.xs) ∧
      Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + X.length + Y.length ≤ w.length + 1 + μ*(i+j) + D := by
  obtain ⟨i,j,X,Y,x,s,y,t,h⟩ := liftPair f.bound f.u f.v f.xs f.ys f.P f.Q f.diff
    f.left f.right f.loL f.loR f.seen f.common f.offL f.offR q
  exact ⟨i,j,X,Y,x,s,y,t,by have := f.len; omega⟩

theorem Support.double (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D) :
    Support p (2*μ) (2*K + D + 1) := by
  intro n c xs leg all
  obtain ⟨f⟩ := fork hp c xs leg all
  obtain ⟨i,j,X,Y,x,_,y,_,h⟩ := f.price q
  have a := s.play x
  have b := s.play y
  rw [length_word,Nat.mul_add] at h
  omega

/-- Keep the right-hand replay. This version can be used even if part
of the prefix is unavailable for replay. -/
theorem Fork.rightPrice (f : Fork n w) (s : Support p μ K) (q : PairPrice p μ D) :
    ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist (word f.v f.ys) ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨i,j,X,Y,x,_,y,sub,h⟩ := f.price q
  have a := s.play x
  rw [Nat.mul_add] at h
  exact ⟨j,Y,y,sub,by omega⟩

theorem Support.free (s : Support p μ K) (hp : 2 ≤ p) (q : PairPrice p μ D)
    (h : Plays n w) : ∃ j, ∃ Y : Word p, Plays j Y ∧ Y.Sublist w ∧
      2*μ*n + Y.length ≤ w.length + μ*j + (K + D + 1) := by
  obtain ⟨c,xs,hx,all,rfl⟩ := h
  obtain ⟨f⟩ := fork hp c xs hx all
  obtain ⟨j,Y,y,sub,cost⟩ := f.rightPrice s q
  exact ⟨j,Y,y,sub.trans f.suf.sublist,cost⟩

end Hanoi.Replay
