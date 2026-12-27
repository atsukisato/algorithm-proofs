module

public import AMQ.Restrict
public import Mathlib.Data.List.OfFn

@[expose] public section

/-!
# Conditional entropy of ordered slots

A list prefix records exactly the observations before a given slot.
Prefixes beyond the last slot simply contain the entire observation.
-/

namespace AMQ.Law

open Finset

variable {Ω α C A : Type} {d : ℕ}

def pref (W : Ω → Fin d → α) (j : ℕ) (x : Ω) : List α :=
  (List.ofFn (W x)).take j

@[simp] theorem pref_zero (W : Ω → Fin d → α) (x : Ω) :
    pref W 0 x = [] := by simp [pref]

@[simp] theorem pref_length (W : Ω → Fin d → α) (j : ℕ) (x : Ω) :
    (pref W j x).length = min j d := by simp [pref]

theorem pref_full (W : Ω → Fin d → α) {j : ℕ} (hj : d ≤ j) (x : Ω) :
    pref W j x = List.ofFn (W x) :=
  List.take_of_length_le (by simpa using hj)

theorem pref_succ (W : Ω → Fin d → α) (a : Fin d) (x : Ω) :
    pref W (a.val+1) x = pref W a.val x ++ [W x a] := by
  unfold pref
  rw [List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn]

theorem pref_succ_eq_iff (W : Ω → Fin d → α) (a : Fin d) (x y : Ω) :
    pref W (a.val+1) x = pref W (a.val+1) y ↔
      pref W a.val x = pref W a.val y ∧ W x a = W y a := by
  rw [pref_succ, pref_succ]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp)
    exact ⟨h₁, by simpa using h₂⟩
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂]

variable [Fintype Ω] (p : Law Ω)

theorem H_pref_step (W : Ω → Fin d → α) (a : Fin d) (Z : Ω → C) :
    p.H (pref W (a.val+1)) Z =
      p.H (pref W a.val) Z + p.H (fun i => W i a) (fun i => (Z i,pref W a.val i)) := by
  rw [← p.chain]
  exact p.H_congr (fun _ _ => Iff.rfl)
    (fun x y _ => by rw [Prod.mk.injEq, pref_succ_eq_iff])

theorem H_pref (W : Ω → Fin d → α) (j : ℕ) (Z : Ω → C) :
    p.H (pref W j) Z = ∑ a ∈ univ.filter (fun a : Fin d => a.val < j),
      p.H (fun i => W i a) (fun i => (Z i,pref W a.val i)) := by
  induction j with
  | zero =>
    rw [p.H_zero (fun x y _ => by simp)]
    simp
  | succ j ih =>
    by_cases hj : j < d
    · let a : Fin d := ⟨j,hj⟩
      have hs : univ.filter (fun a : Fin d => a.val < j+1) =
          insert a (univ.filter (fun a : Fin d => a.val < j)) := by
        ext b
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a]
        omega
      rw [hs, sum_insert (by simp [a]), ← ih, add_comm (p.H _ _) (p.H _ _)]
      exact p.H_pref_step W a Z
    · have hf : pref W (j+1) = pref W j :=
        funext fun x => by rw [pref_full W (by omega), pref_full W (by omega)]
      have hs : univ.filter (fun a : Fin d => a.val < j+1) =
          univ.filter (fun a : Fin d => a.val < j) := by
        ext b
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [hf, hs, ih]

theorem H_slots (W : Ω → Fin d → α) (Z : Ω → C) :
    p.H W Z = ∑ a : Fin d,
      p.H (fun i => W i a) (fun i => (Z i,pref W a.val i)) := by
  have hs : univ.filter (fun a : Fin d => a.val < d) = univ := by
    ext a
    simp
  have he : p.H W Z = p.H (pref W d) Z := by
    refine p.H_congr (fun _ _ => Iff.rfl) (fun x y _ => ?_)
    rw [pref_full W le_rfl, pref_full W le_rfl, List.ofFn_injective.eq_iff]
  rw [he, p.H_pref, hs]

end AMQ.Law
