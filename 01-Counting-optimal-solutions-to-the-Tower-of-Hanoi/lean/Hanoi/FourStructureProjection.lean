module
public import Hanoi.FourStructureLabels

/-! Simultaneously project a legal path to the intermediate ranks on
three pegs and record the restrictions each move places on smaller ranks. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu Essential

variable {n k : Nat} {Y s z d : Fin 4} {c : Board n 4} {xs : List (Move n 4)}

private theorem throughout_start {P : Board n 4 → Prop} (h : Throughout P c xs) : P c := by
  cases xs with
  | nil => exact h
  | cons _ _ => exact h.1

private theorem project_spots (b : Fin n) (f : Fin k → Fin n)
    (ord : ∀ i j, i<j → f i < f j) (large : ∀ i, b < f i)
    (lab : Fin 3 → Fin 4) (inv : ∀ p, p ≠ Y → lab (omitPeg Y p) = p)
    (leg : LegalPath c xs) (off : Throughout (LargerAvoid b Y) c xs)
    (stop : Supported (belowBoard b (run c xs)) Y d) :
    ∃ us : List (Move k 3), LegalPath (omitPeg Y ∘ c ∘ f) us ∧
      run (omitPeg Y ∘ c ∘ f) us = omitPeg Y ∘ run c xs ∘ f ∧
      us.length ≤ xs.countP (fun m => decide (b < m.1)) ∧
      Spots Y (belowBoard b c) (belowMoves b xs)
        ((omittedPegs (omitPeg Y ∘ c ∘ f) us).map lab ++ [d]) := by
  induction xs generalizing c with
  | nil => exact ⟨[],trivial,rfl,Nat.le_refl _,.see stop .nil⟩
  | cons m xs ih =>
    obtain ⟨j,a⟩ := m
    obtain ⟨us,ok,eq,len,marks⟩ := ih leg.2 off.2 stop
    rw [List.countP_cons,belowMoves,run]
    by_cases sel : ∃ i, f i=j
    · obtain ⟨i,rfl⟩ := sel
      have hi := large i
      have here := off.1
      have next := throughout_start off.2
      have ay : a ≠ Y := by simpa [place] using next (f i) hi
      have src : c (f i) ≠ Y := here (f i) hi
      have inj (x y) (h : f x=f y) : x=y := by
        by_cases lt : x<y
        · have := ord _ _ lt; omega
        by_cases gt : y<x
        · have := ord _ _ gt; omega
        omega
      have step : Legal (omitPeg Y ∘ c ∘ f) (i,omitPeg Y a) := by
        refine ⟨fun e => leg.1.1 (omit_inj src ay e),?_⟩
        intro l lt
        have low := ord _ _ lt
        have pair := leg.1.2 (f l) low
        have inPeg := here (f l) (large l)
        exact ⟨fun e => pair.1 (omit_inj inPeg src e),fun e => pair.2 (omit_inj inPeg ay e)⟩
      have repl : place (omitPeg Y ∘ c ∘ f) i (omitPeg Y a) =
          omitPeg Y ∘ place c (f i) a ∘ f := by
        funext l
        by_cases e : l=i
        · simp [place,e]
        · simp [place,e,show f l ≠ f i from fun h => e (inj _ _ h)]
      have two : Supported (belowBoard b c) Y
          (lab (thirdPeg (omitPeg Y (c (f i))) (omitPeg Y a))) := by
        intro r
        by_cases onPeg : c (belowIndex b r)=Y
        · exact .inl onPeg
        have pair := leg.1.2 (belowIndex b r)
          (Fin.lt_trans (show belowIndex b r < b from r.isLt) hi)
        have diff : omitPeg Y (c (f i)) ≠ omitPeg Y a := step.1
        have t := (thirdPeg_spec _ _ (omitPeg Y (c (belowIndex b r))) diff).2
          ⟨fun e => pair.1 (omit_inj onPeg src e),fun e => pair.2 (omit_inj onPeg ay e)⟩
        rw [t,inv _ onPeg]
        exact .inr rfl
      rw [below_place_dropped b (f i) (by omega)] at marks
      refine ⟨(i,omitPeg Y a)::us,⟨step,by rwa [repl]⟩,by rw [run,repl]; exact eq,
        by simpa [hi] using len,?_⟩
      rw [omittedPegs,repl,List.map_cons,List.cons_append,
          dite_eq_right (show ¬ (f i).val < b.val by omega)]
      exact .see two marks
    · have repl : omitPeg Y ∘ place c j a ∘ f = omitPeg Y ∘ c ∘ f := by
        funext l
        simp [place,show f l ≠ j from fun e => sel ⟨l,e⟩]
      rw [repl] at ok eq marks
      refine ⟨us,ok,eq,by omega,?_⟩
      split
      · rename_i lt
        have e : belowBoard b (place c j a) = place (belowBoard b c) ⟨j.val,lt⟩ a := by
          funext r
          simp [belowBoard,place,belowIndex,Fin.ext_iff]
        rw [e] at marks
        exact .go marks
      · rename_i lt
        rw [below_place_dropped b j lt] at marks
        exact marks

theorem intermediate_spots (b N : Fin n) (sd : s ≠ d) (sz : s ≠ z) (sy : s ≠ Y)
    (dz : d ≠ z) (dy : d ≠ Y) (zy : z ≠ Y)
    (leg : LegalPath c xs) (off : Throughout (LargerAvoid b Y) c xs)
    (stop : Supported (belowBoard b (run c xs)) Y d)
    (first : ∀ i, b < i → i < N → c i=s)
    (last : ∀ i, b < i → i < N → run c xs i=d)
    (cost : xs.countP (fun m => decide (b < m.1)) + 1 = 2^(N.val-b.val-1)) :
    ∃ ls, Spots Y (belowBoard b c) (belowMoves b xs) ls ∧
      ls.length = 2^(N.val-b.val-1) ∧ Separated Y ls ∧ Returns d ls := by
  let k := N.val-b.val-1
  let f : Fin k → Fin n := fun i => ⟨b.val+1+i.val, by dsimp [k] at i; omega⟩
  have low (i) : b < f i := by simp [f,Fin.lt_def]; omega
  have high (i) : f i < N := by simp [f,Fin.lt_def]; dsimp [k] at i; omega
  have ord (i j) (h : i < j) : f i < f j := Nat.add_lt_add_left h _
  obtain ⟨us,ok,eq,len,marks⟩ := project_spots b f ord low (decode Y s d z)
    (fun _ => decode_peg sd sz sy dz dy zy) leg off stop
  have start : omitPeg Y ∘ c ∘ f = fun _ => omitPeg Y s :=
    funext (fun i => congrArg _ (first _ (low i) (high i)))
  have finish : omitPeg Y ∘ run c xs ∘ f = fun _ => omitPeg Y d :=
    funext (fun i => congrArg _ (last _ (low i) (high i)))
  rw [start] at ok marks
  rw [start,finish] at eq
  have lower := (frame_stewart_exact 3 k (by decide) _ _
    (fun e => sd (omit_inj sy dy e))).2 us ok eq
  have opt : OptimalTransfer (omitPeg Y s) (omitPeg Y d) us := by
    refine ⟨ok,eq,?_⟩
    rw [frameStewart_recurrence.1] at lower ⊢
    change _ = 2^k at cost
    omega
  exact ⟨_,marks,cyclic_observations sd sz sy dz dy zy opt⟩

end Hanoi.FourStructure
end
