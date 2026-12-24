module
public import Hanoi.Minimum

namespace Hanoi

private theorem sum_positive {xs : List Nat} {x : Nat} (hx : x ∈ xs) (h : 0 < x) :
    0 < xs.sum := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with he | hm
    · omega
    · have := ih hm
      omega

private theorem sum_ofFn_positive {m : Nat} {f : Fin m → Nat} (i : Fin m) (h : 0 < f i) :
    0 < (List.ofFn f).sum := sum_positive (List.mem_ofFn.mpr ⟨i,rfl⟩) h

/-- Prepend a chosen legal move to any nonempty collection of completions. -/
public theorem ways_pos_of_move {n p k : Nat} {s : State n} {i : Fin n} {b : Fin p}
    (h : legal s i b) (ht : 0 < ways p k (move s i b)) :
    0 < ways p (k+1) s := by
  rw [ways]
  apply sum_ofFn_positive i
  apply sum_ofFn_positive b
  simpa only [ite_eq_left h] using ht

/-- Place the m smallest disks on one peg, keeping the larger ones fixed. -/
private def stack {n p : Nat} (s : State n) (m : Nat) (a : Fin p) : State n :=
  fun j => if j.val < m then a.val else s j

private theorem stack_same {n p : Nat} (s : State n) (m : Nat) (a : Fin p) :
    stack (stack s (m+1) a) m a = stack s (m+1) a := by
  funext j
  by_cases h : j.val < m
  · simp [stack, h, Nat.lt_succ_of_lt h]
  · simp [stack, h]

private theorem transfer {n p : Nat} (s : State n) (m : Nat) (hm : m ≤ n)
    (a b c : Fin p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (k : Nat) (ht : 0 < ways p k (stack s m b)) :
    0 < ways p (k + (2^m - 1)) (stack s m a) := by
  induction m generalizing s a b c k with
  | zero =>
    have empty (d : Fin p) : stack s 0 d = s := by
      funext j
      simp [stack]
    simpa [empty] using ht
  | succ m ih =>
    have hmn : m < n := hm
    let i : Fin n := ⟨m, hmn⟩
    have hbefore : legal (stack (stack s (m+1) a) m c) i b := by
      have h1 : a.val ≠ b.val := fun e => hab (Fin.ext e)
      have h2 : c.val ≠ a.val := fun e => hac (Fin.ext e.symm)
      have h3 : c.val ≠ b.val := fun e => hbc (Fin.ext e.symm)
      constructor
      · simpa [stack, i] using h1
      · intro j hj
        have h : j.val < m := hj
        simpa [stack, i, h] using And.intro h2 h3
    have hafter : move (stack (stack s (m+1) a) m c) i b =
        stack (stack s (m+1) b) m c := by
      funext j
      by_cases h : j = i
      · subst j
        simp [move, stack, i]
      · by_cases hlt : j.val < m
        · simp [move, stack, h, hlt]
        · have hne : j.val ≠ m := fun e => h (Fin.ext e)
          have hge : ¬ j.val < m + 1 := by omega
          simp [move, stack, h, hlt, hge]
    have hfinish := ih (stack s (m+1) b) (Nat.le_of_lt hmn) c b a
      (Ne.symm hbc) (Ne.symm hac) (Ne.symm hab) k (by rw [stack_same]; exact ht)
    have hmiddle := ways_pos_of_move hbefore (by rw [hafter]; exact hfinish)
    have hstart := ih (stack s (m+1) a) (Nat.le_of_lt hmn) a c b
      hac hab (Ne.symm hbc) _ hmiddle
    rw [stack_same] at hstart
    rw [Nat.pow_succ]
    have hp : 0 < 2^m := Nat.pow_pos (by decide)
    rw [show k + (2^m * 2 - 1) = k + (2^m - 1) + 1 + (2^m - 1) by omega]
    exact hstart

public theorem countAt_three_peg_length_pos (p n : Nat) (hp : 3 ≤ p) :
    0 < countAt p n (2^n - 1) := by
  let a : Fin p := ⟨0, by omega⟩
  let b : Fin p := ⟨1, by omega⟩
  let c : Fin p := ⟨2, by omega⟩
  let s : State n := fun _ => 0
  have h := transfer s n (Nat.le_refl n) a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
    0 (by simp [ways, stack, b])
  have hsource : stack s n a = s := by
    funext j
    simp [stack, a, s]
  simpa [countAt, hsource, s] using h

public theorem P_pos (p n : Nat) (hp : 3 ≤ p) : 0 < P p n :=
  (P_pos_iff p n).mpr ⟨_, countAt_three_peg_length_pos p n hp⟩

end Hanoi
