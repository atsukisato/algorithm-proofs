module
public import Hanoi.Counting

/-! Counting by the configuration at a fixed time. -/

namespace Hanoi

private theorem sum_map_add {α : Type} (us : List α) (f g : α → Nat) :
    (us.map fun u => f u + g u).sum = (us.map f).sum + (us.map g).sum := by
  induction us with
  | nil => simp
  | cons a us ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_comm_mul {α : Type} {m : Nat} (us : List α) (f : Fin m → α → Nat)
    (g : α → Nat) :
    (us.map fun u => (List.ofFn fun i => f i u).sum * g u).sum =
      (List.ofFn fun i => (us.map fun u => f i u * g u).sum).sum := by
  induction m with
  | zero => induction us <;> simp_all
  | succ m ih =>
    simp only [List.ofFn_succ, List.sum_cons, Nat.add_mul]
    rw [sum_map_add us (fun u => f 0 u * g u)
       (fun u => (List.ofFn fun i : Fin m => f i.succ u).sum * g u), ih]

private theorem sum_mono {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i ≤ g i) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ (f := g), List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

/-- Number of sequences using one of the listed checkpoints at step k.
Repeated checkpoints introduce multiplicity, so the theorems assume Nodup. -/
@[expose] public def viaSum {n : Nat} (p k l : Nat) (s : State n) (us : List (State n)) : Nat :=
  (us.map fun u => segment p k s u * ways p l u).sum

private theorem viaSum_succ {n : Nat} (p k l : Nat) (s : State n) (us : List (State n)) :
    viaSum p (k+1) l s us = (List.ofFn fun i : Fin n =>
      (List.ofFn fun b : Fin p =>
        if legal s i b then viaSum p k l (move s i b) us else 0).sum).sum := by
  unfold viaSum
  simp only [segment]
  rw [sum_comm_mul us (fun i u => (List.ofFn fun b : Fin p =>
        if legal s i b then segment p k (move s i b) u else 0).sum) (ways p l)]
  apply congrArg (fun f => (List.ofFn f).sum)
  funext i
  rw [sum_comm_mul us (fun b : Fin p => fun u =>
        if legal s i b then segment p k (move s i b) u else 0) (ways p l)]
  apply congrArg (fun f => (List.ofFn f).sum)
  funext b
  by_cases h : legal s i b
  · simp [h]
  · simp [h]
    induction us <;> simp_all

private theorem viaSum_zero_of_absent {n : Nat} (p l : Nat) (s : State n) (us : List (State n))
    (h : s ∉ us) : viaSum p 0 l s us = 0 := by
  induction us with
  | nil => simp [viaSum]
  | cons a us ih =>
    simp at h
    have hne : ¬ ∀ i, s i = a i := fun e => h.1 (funext e)
    change segment p 0 s a * ways p l a + viaSum p 0 l s us = 0
    simp [segment, hne, ih h.2]

private theorem viaSum_zero_of_present {n : Nat} (p l : Nat) (s : State n) (us : List (State n))
    (hd : us.Nodup) (h : s ∈ us) : viaSum p 0 l s us = ways p l s := by
  induction us with
  | nil => contradiction
  | cons a us ih =>
    have hd' := List.nodup_cons.mp hd
    change segment p 0 s a * ways p l a + viaSum p 0 l s us = ways p l s
    rcases List.mem_cons.mp h with e | hm
    · subst a
      simp [segment, viaSum_zero_of_absent p l s us hd'.1]
    · have hne : ¬ ∀ i, s i = a i := by
        intro e
        exact hd'.1 ((funext e) ▸ hm)
      simp [segment, hne, ih hd'.2 hm]

/-- The families through distinct checkpoints at the same time are disjoint. -/
public theorem viaSum_le {n : Nat} (p k l : Nat) (s : State n) (us : List (State n))
    (hd : us.Nodup) : viaSum p k l s us ≤ ways p (k+l) s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases h : s ∈ us
    · rw [viaSum_zero_of_present p l s us hd h]
      exact Nat.le_refl _
    · rw [viaSum_zero_of_absent p l s us h]
      exact Nat.zero_le _
  | succ k ih =>
    rw [viaSum_succ, Nat.succ_add, ways]
    apply sum_mono
    intro i
    apply sum_mono
    intro b
    by_cases h : legal s i b
    · simpa only [h, ↓reduceIte] using ih (move s i b)
    · simp [h]

/-- Summing over all configurations gives the exact count at any fixed cut. -/
public theorem viaSum_eq {n : Nat} (p k l : Nat) (s : State n) (us : List (State n))
    (hd : us.Nodup) (hs : ∀ i, s i < p)
    (hall : ∀ t : State n, (∀ i, t i < p) → t ∈ us) :
    viaSum p k l s us = ways p (k+l) s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add]
    exact viaSum_zero_of_present p l s us hd (hall s hs)
  | succ k ih =>
    rw [viaSum_succ, Nat.succ_add, ways]
    apply congrArg (fun f => (List.ofFn f).sum)
    funext i
    apply congrArg (fun f => (List.ofFn f).sum)
    funext b
    have hm : ∀ j, move s i b j < p := by
      intro j
      unfold move
      split
      · exact b.isLt
      · exact hs j
    rw [ih _ hm]

public theorem P_ge_viaSum {p n k l : Nat} (h : shortest p n (k+l))
    (us : List (State n)) (hd : us.Nodup) :
    viaSum p k l (fun _ => 0) us ≤ P p n := by
  rw [P_eq_countAt h]
  exact viaSum_le p k l (fun _ => 0) us hd

end Hanoi
