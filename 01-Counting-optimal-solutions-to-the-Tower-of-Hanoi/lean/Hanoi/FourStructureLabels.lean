module
public import Hanoi.FourStructureErase

/-! The unused peg of each step in the three-peg transfer supplies
the marks used in the equality argument. -/

@[expose] public section
namespace Hanoi.FourStructure

variable {k : Nat} {Y s z d : Fin 4}

def decode (Y s d z : Fin 4) (p : Fin 3) : Fin 4 :=
  if p = omitPeg Y s then s else if p=omitPeg Y d then d else z

theorem decode_peg (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    {p : Fin 4} (py : p ≠ Y) : decode Y s d z (omitPeg Y p) = p := by
  unfold decode
  split
  · exact (omit_inj py sy (by assumption)).symm
  · rename_i hs
    split
    · exact (omit_inj py dy (by assumption)).symm
    · rename_i hd
      have : p ≠ s := fun e => hs (congrArg _ e)
      have : p ≠ d := fun e => hd (congrArg _ e)
      omega

private def physical (k : Nat) (s d z : Fin 4) (i : Nat) : Fin 4 :=
  if i%3 = 0 then (if k%2 = 0 then d else z)
  else if i%3 = 1 then (if k%2 = 0 then z else d)
  else s

private theorem mod_pow (k : Nat) : 2^k%3 = if k%2=0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ]
    split at ih <;> split <;> omega

private theorem physical_last (k : Nat) (s d z : Fin 4) : physical k s d z (2^k-1)=d := by
  have := Nat.two_pow_pos k
  have h := mod_pow k
  unfold physical
  split at h <;> split <;> first | omega | (split <;> omega)

private theorem physical_adj (k i : Nat) (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z) :
    physical k s d z i ≠ physical k s d z (i+1) := by
  unfold physical
  by_cases p : k%2=0 <;> simp only [p,ite_false,ite_true] <;>
    split <;> split <;> grind

private theorem separated_map (f : Nat → Fin 4) (l : List Nat)
    (avoid : ∀ i, f i ≠ Y) (adj : ∀ i, f i ≠ f (i+1))
    (step : ∀ i, (h : i+1 < l.length) → l[i+1] = l[i]+1) :
    Separated Y (l.map f) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.map_cons]
    refine ⟨avoid i,?_,ih ?_⟩
    · intro b bs e
      cases l with
      | nil => simp at e
      | cons j l =>
        have h : j=i+1 := step 0 (by simp)
        rw [List.map_cons,h] at e
        exact (List.cons.inj e).1 ▸ adj i
    · intro j hj
      exact step (j+1) (by simpa using hj)

private theorem returns_map (k : Nat) (sd : s ≠ d) (sz : s ≠ z) (dz : d ≠ z) :
    Returns d ((List.range (2^k)).map (physical k s d z)) := by
  intro as bs eq le
  let m := bs.length-4
  have hm : m+4=bs.length := by dsimp [m]; omega
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_range,List.length_append] at len
  have atPos (i : Nat) (hi : i<bs.length) :
      bs[i] = physical k s d z (as.length+i) := by
    have p : as.length+i < ((List.range (2^k)).map (physical k s d z)).length := by
      rw [eq,List.length_append]; omega
    have e := List.getElem_of_eq eq p
    simpa [List.getElem_append_right] using e.symm
  have val : bs[m] = d := by
    rw [atPos m (by omega)]
    have same : (as.length+m)%3=(2^k-1)%3 := by omega
    simpa only [physical,same] using physical_last k s d z
  have diff : d ≠ bs[m+1] := by
    rw [←val, atPos m (by omega),atPos (m+1) (by omega), ← Nat.add_assoc]
    exact physical_adj _ _ sd sz dz
  refine ⟨bs.take m,bs[m+1],bs.drop (m+2),?_,diff⟩
  have before := List.take_append_drop m bs
  rw [List.drop_eq_getElem_cons (show m < bs.length by omega),
    List.drop_eq_getElem_cons (show m+1 < bs.length by omega),val] at before
  exact before.symm

theorem cyclic_observations (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    {us : List (Move k 3)} (opt : OptimalTransfer (omitPeg Y s) (omitPeg Y d) us) :
    let ls := (omittedPegs (fun _ => omitPeg Y s) us).map (decode Y s d z) ++ [d]
    ls.length = 2^k ∧ Separated Y ls ∧ Returns d ls := by
  let lab := fun i : Fin 3 => (decode Y s d z i).val
  have dec := @decode_peg Y s z d sd sz sy dz dy zy
  have e := optimal_three_unused (z := omitPeg Y z)
    (fun e => sd (omit_inj sy dy e)) (fun e => sz (omit_inj sy zy e))
    (fun e => dz (omit_inj dy zy e)) opt lab
  unfold lab at e
  rw [dec sy,dec dy,dec zy] at e
  have before : (omittedPegs (fun _ => omitPeg Y s) us).map (decode Y s d z) =
      (List.range (2^k-1)).map (physical k s d z) := by
    apply List.ext_getElem
    · simpa only [List.length_map] using congrArg List.length e
    intro i hi hi'
    apply Fin.ext
    have p : i < ((omittedPegs (fun _ => omitPeg Y s) us).map
        (fun x => (decode Y s d z x).val)).length := by simpa using hi
    have ep := List.getElem_of_eq e p
    simp only [List.getElem_map,List.getElem_range] at ep ⊢
    rw [ep]
    unfold physical threeUnused
    split <;> split <;> first | rfl | (split <;> rfl)
  dsimp only
  have append : (List.range (2^k-1)).map (physical k s d z) ++ [d] =
      (List.range (2^k)).map (physical k s d z) := by
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ 2^k from Nat.two_pow_pos _), List.range_succ]
    simp [physical_last]
  rw [before,append]
  exact ⟨by simp, separated_map _ _ (by intro i; unfold physical; split <;> split <;> grind)
    (fun _ => physical_adj _ _ sd sz dz) (by intro i h; simp), returns_map k sd sz dz⟩

end Hanoi.FourStructure
end
