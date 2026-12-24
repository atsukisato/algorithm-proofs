module
public import Hanoi.FourStructureWeights

/-! Equality paths with a free initial board. -/
@[expose] public section
namespace Hanoi.FourStructure

open Grosu IntervalBound

variable {n : Nat} {Y u D : Fin 4} {c : Board n 4} {xs ys : List (Move n 4)}

theorem raw_pos (i : Nat) : 0 < raw i := by
  obtain ⟨v,e,rfl,fit,_⟩ := coordinates i
  rw [raw_level _ _ fit]
  exact Nat.two_pow_pos _

structure Tight (Y : Fin 4) (c : Board n 4) (xs : List (Move n 4)) : Prop where
  legal : LegalPath c xs
  free : ∃ u : Fin 4, u ≠ Y ∧ ∀ i, c i ≠ u ∧ c i ≠ Y
  exactCost : frameStewart 4 (n+1) = 2*(xs.length + missing (run c xs) Y n)+1

def Outside (Y : Fin 4) (c : Board n 4) (b : Fin n) : Prop :=
  c b ≠ Y ∧ ∀ i, b < i → c i=Y

theorem outside_exists (v : Board n 4) (Y : Fin 4) (ne : ∃ i, v i ≠ Y) :
    ∃ b, Outside Y v b := by
  have aux : ∀ k, k ≤ n → (∀ i : Fin n, k ≤ i.val → v i=Y) →
      ∃ b, Outside Y v b := by
    intro k
    induction k with
    | zero =>
      intro _ h
      obtain ⟨i,a⟩ := ne
      exact False.elim (a (h i (Nat.zero_le _)))
    | succ k ih =>
      intro kn h
      let b : Fin n := ⟨k,by omega⟩
      by_cases onPeg : v b=Y
      · apply ih (by omega)
        intro i hi
        by_cases eq : i=b
        · rwa [eq]
        · exact h i (by have : i.val ≠ k := fun p => eq (Fin.ext p); omega)
      · exact ⟨b,onPeg,fun i high => h i (show k < i.val from high)⟩
  exact aux n (Nat.le_refl _) (by intro i; omega)

theorem Outside.sum {b : Fin n} (h : Outside Y c b) :
    missing c Y n = missing c Y b.val + raw b.val := by
  rw [missing_fixed c Y (b.val+1) n (by omega) (Nat.le_refl _) (fun i hi _ => h.2 i hi),
    missing_succ,ite_eq_right h.1]

theorem Tight.cutoff (h : Tight Y c xs) (b : Fin n) (off : run c xs b ≠ Y) :
    b.val < tri (active n+1) := by
  obtain ⟨u,uy,free⟩ := h.free
  obtain ⟨back,hb,eb,nb⟩ := path_backwards _ _ h.legal
  have := bousch_distance n (active n) _ _ Y u hb uy.symm
    (fun i => by rw [eb]; exact (free i).symm)
  apply missing_cutoff _ _ _ _ b off
  have := half_mass n
  have := h.exactCost
  omega

theorem Tight.prefix_outside {b : Fin n} (h : Tight Y c (xs ++ ys))
    (endPeg : Outside Y (run c (xs ++ ys)) b) : ∃ i, run c xs i ≠ Y := by
  apply Classical.byContradiction
  intro all
  have same : missing (run c xs) Y n = 0 := missing_fixed _ _ 0 n (Nat.zero_le _)
    (Nat.le_refl _) (fun i _ _ => Classical.byContradiction (fun ne => all ⟨i,ne⟩))
  obtain ⟨u,uy,free⟩ := h.free
  have := deficit uy free ((legalPath_append ..).mp h.legal).1
  have := endPeg.sum
  have := raw_pos b.val
  have e := h.exactCost
  rw [List.length_append] at e
  omega

private def lock (Y : Fin 4) (b : Fin n) (c : Board n 4) : Board n 4 :=
  fun i => if b < i then Y else c i

private theorem lock_run (Y : Fin 4) (b : Fin n) (leg : LegalPath c ys) :
    ∃ us, LegalPath (lock Y b c) us ∧ run (lock Y b c) us = lock Y b (run c ys) ∧
      us.length ≤ ys.length ∧ (ys.length ≤ us.length → ∀ m ∈ ys, ¬ b < m.1) := by
  induction ys generalizing c with
  | nil => exact ⟨[],trivial,rfl,Nat.le_refl _,by simp⟩
  | cons m ys ih =>
    obtain ⟨i,a⟩ := m
    obtain ⟨us,ok,stop,len,fix⟩ := ih leg.2
    by_cases high : b < i
    · have e : lock Y b (place c i a) = lock Y b c := by
        funext j
        by_cases eq : j=i <;> simp [lock,place,eq,high]
      rw [e] at ok stop
      exact ⟨us,ok,stop,by simp; omega,by simp; omega⟩
    · have step : Legal (lock Y b c) (i,a) := by
        refine ⟨by simpa [lock,high] using leg.1.1,?_⟩
        intro j lt
        change j < i at lt
        simpa [lock,high,show ¬ b < j by omega] using leg.1.2 j lt
      have e : place (lock Y b c) i a = lock Y b (place c i a) := by
        funext j
        by_cases eq : j=i <;> simp [lock,place,eq,high]
      refine ⟨(i,a)::us,⟨step,by rwa [e]⟩,by rw [run,e,stop]; rfl,by simp [len],?_⟩
      intro le m hm
      rcases List.mem_cons.mp hm with rfl | inTail
      · exact high
      · exact fix (by simpa using le) _ inTail

theorem Tight.pin (b : Fin n) (h : Tight Y c (xs ++ ys))
    (first : ∀ i, b < i → run c xs i=Y)
    (last : ∀ i, b < i → run c (xs ++ ys) i=Y) :
    ∀ m ∈ ys, ¬ b < m.1 := by
  obtain ⟨u,uy,free⟩ := h.free
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp h.legal
  obtain ⟨us,ok,stop,_,fix⟩ := lock_run Y b ly
  have start : lock Y b (run c xs) = run c xs := by
    funext i; unfold lock; split
    · exact (first _ (by assumption)).symm
    · rfl
  have finish : lock Y b (run c (xs ++ ys)) = run c (xs ++ ys) := by
    funext i; unfold lock; split
    · exact (last _ (by assumption)).symm
    · rfl
  rw [start] at ok stop
  rw [run_append] at finish
  rw [finish] at stop
  have a := deficit uy free ((legalPath_append ..).mpr ⟨lx,ok⟩)
  have e := h.exactCost
  rw [List.length_append,run_append,stop] at a
  rw [List.length_append,run_append] at e
  exact fix (by omega)

theorem Tight.largest_step (b : Fin n) {a : Fin 4} (h : Tight Y c (xs ++ (b,a)::ys))
    (first : ∀ i, b < i → run c xs i=Y) : run c xs b = Y ∨ a=Y := by
  obtain ⟨u,uy,free⟩ := h.free
  obtain ⟨lx,step,ly⟩ := (legalPath_append ..).mp h.legal
  let v := run c xs
  by_cases e : v b=Y
  · exact .inl e
  right
  apply Classical.byContradiction
  intro ay
  let swap := fun i : Fin 4 => if i=v b then a else if i=a then v b else i
  have inj : ∀ i j, swap i = swap j → i = j := by
    intro i j; unfold swap; split <;> split <;> grind
  have y : swap Y=Y := by simp [swap,Ne.symm e,Ne.symm ay]
  have swapFree (i) : (swap ∘ c) i ≠ swap u ∧ (swap ∘ c) i ≠ Y :=
    ⟨fun h => (free i).1 (inj _ _ h), fun h => (free i).2 (inj _ _ (h.trans y.symm))⟩
  obtain ⟨us,ok,stop,len⟩ := rename_pegs swap inj _ _ lx
  have finish : swap ∘ v = place v b a := by
    funext i
    by_cases eq : i = b
    · subst i; simp [swap,place]
    by_cases lt : i < b
    · have pair : v i ≠ v b ∧ v i ≠ a := step.2 i lt
      simp [swap,place,eq,pair.1,pair.2]
    · have fixed : v i=Y := first i (by omega)
      simp [place,eq,fixed,y]
  change run (swap ∘ c) us = swap ∘ v at stop
  rw [finish] at stop
  have cost := deficit (fun h => uy (inj _ _ (h.trans y.symm))) swapFree
    ((legalPath_append _ us ys).mpr ⟨ok,by rw [stop]; exact ly⟩)
  have target := h.exactCost
  rw [List.length_append,run_append,stop] at cost
  rw [List.length_append,List.length_cons,run_append,run] at target
  unfold v at cost
  omega

end Hanoi.FourStructure
end
