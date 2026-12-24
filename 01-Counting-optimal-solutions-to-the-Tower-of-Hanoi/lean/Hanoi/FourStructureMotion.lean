module
public import Hanoi.FourStructureTight

/-! Split equality at a move between the outside peg and Y. -/

@[expose] public section
namespace Hanoi.FourStructure

open Grosu

variable {n : Nat} {Y u D a : Fin 4} {c : Board n 4} {xs ys zs : List (Move n 4)}

theorem missing_pair (split : Supported c Y D) (ne : D ≠ Y) (k : Nat) (kn : k ≤ n) :
    missing c Y k + missing c D k = frameStewart 4 k := by
  rw [← raw_sum]
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    change missing c Y (i.val+1) + missing c D (i.val+1) = rankSum raw i.val + raw i.val
    rw [missing_succ,missing_succ]
    have h : missing c Y i.val + missing c D i.val = rankSum raw i.val := ih (by omega)
    rcases split i with e|e
    · rw [ite_eq_left e,ite_eq_right (fun v => ne (v.symm.trans e))]; omega
    · rw [ite_eq_right (fun v => ne (e.symm.trans v)),ite_eq_left e]; omega

private theorem split_budget (b : Fin n)
    (h : Tight Y c ((xs ++ ys) ++ (b,a)::zs))
    (leg : LegalPath (run c xs) ys)
    (uy : u ≠ Y)
    (free : ∀ i, i < b → run c (xs ++ ys) i ≠ u ∧ run c (xs ++ ys) i ≠ Y)
    (Q : Fin 4) (q : Q=u ∨ Q=Y) :
    let stop := run c ((xs ++ ys) ++ (b,a)::zs)
    let endCost := (belowMoves b zs).length + missing stop Y b.val
    let markCost := xs.length + missing (run c xs) Y n
    let midCost := ys.length + missing (run c xs) Q b.val
    frameStewart 4 (n+1) ≤ 2*markCost+1 ∧
    frameStewart 4 (b.val+1) ≤ 2*midCost+1 ∧
    frameStewart 4 (b.val+1) ≤ 2*endCost+1 ∧
    LegalPath (belowBoard b (run c (xs ++ ys))) (belowMoves b zs) ∧
    run (belowBoard b (run c (xs ++ ys))) (belowMoves b zs) = belowBoard b stop := by
  obtain ⟨v,vy,start⟩ := h.free
  obtain ⟨pre,_,tail⟩ := (legalPath_append ..).mp h.legal
  obtain ⟨ok,finish⟩ := project_below b _ _ tail
  rw [below_place_dropped b b (Nat.lt_irrefl _)] at ok finish
  have low (i) : belowBoard b (run c (xs ++ ys)) i ≠ u ∧
      belowBoard b (run c (xs ++ ys)) i ≠ Y :=
    free _ (show belowIndex b i < b from i.isLt)
  have e := deficit uy low ok
  rw [finish,missing_restrict] at e
  refine ⟨deficit vy start ((legalPath_append ..).mp pre).1,?_,by simpa [run_append,run] using e,
    ok,by simpa [run_append,run] using finish⟩
  obtain ⟨sub,eq⟩ := project_below b _ _ leg
  rw [← run_append] at eq
  obtain ⟨back,lb,eb,nb⟩ := path_backwards _ _ sub
  rw [eq] at lb eb
  have cost : frameStewart 4 (b.val+1) ≤
      2*(back.length + missing (run (belowBoard b (run c (xs ++ ys))) back) Q b.val)+1 := by
    rcases q with rfl|rfl
    · exact deficit uy.symm (fun i => (low i).symm) lb
    · exact deficit uy low lb
  rw [eb,missing_restrict,nb] at cost
  have := belowMoves_length_le b ys
  omega

theorem Tight.fall (b : Fin n) (h : Tight Y c ((xs ++ ys) ++ (b,Y)::zs))
    (mark : Supported (run c xs) Y D) (dy : D ≠ Y)
    (high : Outside Y (run c xs) b)
    (last : ∀ i, b < i → run c ((xs ++ ys) ++ (b,Y)::zs) i=Y)
    (base : run c (xs ++ ys) b=D) :
    let stop := run c ((xs ++ ys) ++ (b,Y)::zs)
    let initial := belowBoard b (run c (xs ++ ys))
    Tight Y c xs ∧ stop b=Y ∧ Tight Y initial (belowMoves b zs) ∧
      run initial (belowMoves b zs) = belowBoard b stop := by
  let stop := run c ((xs ++ ys) ++ (b,Y)::zs)
  obtain ⟨pre,step,_⟩ := (legalPath_append ..).mp h.legal
  obtain ⟨lx,ly⟩ := (legalPath_append ..).mp pre
  have free (i) (lt : i < b) : run c (xs ++ ys) i ≠ D ∧ run c (xs ++ ys) i ≠ Y := by
    simpa [base] using step.2 i lt
  obtain ⟨left,mid,right,leg,eq⟩ := split_budget b h ly dy free D (.inl rfl)
  have low : missing stop Y b.val ≤ missing stop Y n := by
    rw [missing_fixed stop Y (b.val+1) n (by omega) (Nat.le_refl _) (fun i hi _ => last i hi),
      missing_succ]
    omega
  have pair := missing_pair mark dy b.val (by omega)
  have move := high.sum
  have add : frameStewart 4 (b.val+1) = frameStewart 4 b.val + raw b.val := by
    unfold raw
    have := monotone (show b.val ≤ b.val+1 by omega)
    omega
  have rem := belowMoves_length_le b zs
  have cost := h.exactCost
  simp only [List.length_append,List.length_cons] at cost
  change missing (run c ((xs ++ ys) ++ (b,Y)::zs)) Y b.val ≤ _ at low
  unfold stop at low
  refine ⟨⟨lx,h.free,by omega⟩,?_,⟨leg,⟨D,dy,fun i =>
    free _ (show belowIndex b i < b from i.isLt)⟩,?_⟩,eq⟩
  · apply Classical.byContradiction
    intro ne
    have fixed := Outside.sum (show Outside Y stop b from ⟨ne,last⟩)
    unfold stop at fixed
    have := raw_pos b.val
    omega
  · rw [eq,missing_restrict]
    omega

private theorem small_rank (b : Fin n) (small : b.val < 3) :
    2*frameStewart 4 b.val < frameStewart 4 (b.val+1) + raw b.val := by
  have h0 : frameStewart 4 0 = 0 := (frameStewart_lengthFormula 4 (by decide)).1
  have h1 : frameStewart 4 1 = 1 := (frameStewart_lengthFormula 4 (by decide)).2.1
  have h2 : frameStewart 4 2 = 3 := full_price 1 1 (by decide)
  have h3 : frameStewart 4 3 = 5 := full_price 1 2 (by decide)
  unfold raw
  rcases (show b.val=0 ∨ b.val=1 ∨ b.val=2 by omega) with h|h|h <;>
    simp only [h,Nat.reduceAdd,h0,h1,h2,h3] <;> decide

theorem Tight.rise (b : Fin n) (h : Tight Y c ((xs ++ ys) ++ (b,D)::zs))
    (last : Outside Y (run c ((xs ++ ys) ++ (b,D)::zs)) b)
    (first : ∀ i, b ≤ i → run c xs i=Y)
    (base : run c (xs ++ ys) b=Y)
    (label : Supported (run c xs) Y D ∨ b.val < 3) : False := by
  obtain ⟨pre,step,_⟩ := (legalPath_append ..).mp h.legal
  obtain ⟨_,ly⟩ := (legalPath_append ..).mp pre
  have dy : D ≠ Y := by simpa [base] using step.1.symm
  have free (i) (lt : i < b) : run c (xs ++ ys) i ≠ D ∧ run c (xs ++ ys) i ≠ Y := by
    simpa [base] using (step.2 i lt).symm
  have fixed := missing_fixed (run c xs) Y b.val n (by omega) (Nat.le_refl _) (fun i hi _ => first i hi)
  have far := last.sum
  have rem := belowMoves_length_le b zs
  have cost := h.exactCost
  simp only [List.length_append,List.length_cons] at cost
  rcases label with label|label
  · obtain ⟨left,mid,right,_,_⟩ := split_budget b h ly dy free D (.inl rfl)
    have pair := missing_pair label dy b.val (by omega)
    have add : frameStewart 4 (b.val+1) = frameStewart 4 b.val + raw b.val := by
      unfold raw
      have := monotone (show b.val ≤ b.val+1 by omega)
      omega
    have := raw_pos b.val
    omega
  · obtain ⟨left,mid,right,_,_⟩ := split_budget b h ly dy free Y (.inr rfl)
    have := missing_upper (run c xs) Y b.val
    have := small_rank b label
    omega

end Hanoi.FourStructure
end
