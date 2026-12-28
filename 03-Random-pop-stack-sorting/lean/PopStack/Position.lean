module

public import PopStack.RandomLine

/-! # Positions of all labels along the random line -/

@[expose] public section
noncomputable section
namespace PopStack.IID
open Filter MeasureTheory
open scoped Classical

/-- Location after t passes of the label originating at site i.
The fallback value i is used only on a null set. -/
def position (ω : Ω) (t : ℕ) (i : ℤ) : ℤ :=
  if h : Function.Injective ((sample 0 ω).x 0) then
    ((sample 0 ω).tracking h).pos t i else i

theorem position_eq {ω : Ω} (h : Function.Injective ((sample 0 ω).x 0)) :
    position ω = ((sample 0 ω).tracking h).pos := by
  funext t i
  simp only [position, dite_eq_left h]

theorem ae_position (q : ℝ) :
    ∀ᵐ ω ∂μ, ∃ p : Tracks (sample q ω).x, p.pos = position ω ∧ (sample q ω).x 0 = x ω := by
  filter_upwards [ae_distinct,sample_start 0] with ω hd h
  have hi : Function.Injective ((sample 0 ω).x 0) := by rwa [h]
  exact ⟨(sample 0 ω).tracking hi,(position_eq hi).symm,h⟩

theorem ae_position_mirror :
    ∀ᵐ ω ∂μ, ∀ t i, position (mirror ω) t (-i) = -position ω t i := by
  filter_upwards [ae_position 0,mirror_preserving.quasiMeasurePreserving.ae (ae_position 0),
      ae_mirror (sample_start 0)] with ω h h' he
  obtain ⟨p,hp,_⟩ := h
  obtain ⟨v,hv,_⟩ := h'
  intro t i
  rw [← hp,← hv]
  apply v.distinct t
  rw [v.labels,he,he,neg_neg,neg_neg,p.labels]

end PopStack.IID
end
end
