module
public import PopStack.RecordsFinite
public import PopStack.AnchorsPaths

/-! # Transferring odd gaps through a translated interval of agreement -/
@[expose] public section
namespace PopStack
open Finset
open scoped Classical

theorem gap_bridge {n r : ℕ} {π : Equiv.Perm (Fin n)} {o : ℤ} {w : ThresholdLine}
    {J : Finset ℤ} (hJ : CutInterval J)
    (h : ∀ i ∈ J, desc (row (input π) r) (o+i) ↔ w.down r i) :
    (oddGaps (w.down r) J).card ≤ localCount π r := by
  apply le_trans _ (gapCount_le_local π r)
  have hx {i : ℤ} (hi : desc (row (input π) r) i) : i ∈ cuts n := by
    simpa using desc_mem_cuts hi
  unfold gapCount
  refine card_le_card_of_injOn (fun i => o+i) ?_ (fun i _ j _ he => add_left_cancel he)
  intro b hb
  change o+b ∈ oddGaps (desc (row (input π) r)) (cuts n)
  obtain ⟨hb,a,ha,da,db,hab,hp,hn⟩ := mem_filter.mp hb
  have h₁ := (h a ha).mpr da
  have h₂ := (h b hb).mpr db
  refine mem_filter.mpr ⟨hx h₂,o+a,hx h₁,h₁,h₂,by omega,?_,?_⟩
  · rw [Int.add_emod,Int.add_emod o b]
    omega
  · intro i hi hi' hd
    apply hn (i-o) (by omega) (by omega)
    apply (h _ (hJ a ha b hb (i-o) (by omega) (by omega))).mp
    rwa [show o+(i-o)=i by omega]

end PopStack
end
