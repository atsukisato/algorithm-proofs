module
public import Hanoi.SeedEnds

/-! Relabel arbitrary physical pegs by 0, 1 and the two possible orders
of 2 and 3. This leaves only the two orders tested in SeedNumbers. -/
@[expose] public section
namespace Hanoi.SeedProof

def inverse (s d x : Nat) : Nat :=
  if x = s then 0 else if x = d then 1 else if x = labelPeg s d 2 then 2 else 3

private theorem inverse_spec {s d : Nat} (hs : s < 4) (hd : d < 4) (sd : s ≠ d)
    (p x : Nat) (hp : p < 4) (hx : x < 4) :
    labelPeg s d p = x ↔ p = inverse s d x := by
  have test : ∀ s d p x : Fin 4, s.val ≠ d.val → (labelPeg s d p = x.val ↔ p.val = inverse s d x) := by
    decide +kernel
  exact test ⟨s,hs⟩ ⟨d,hd⟩ ⟨p,hp⟩ ⟨x,hx⟩ sd

theorem inverse_src (s d : Nat) : inverse s d s = 0 := by simp [inverse]

theorem inverse_dst {s d : Nat} (sd : s ≠ d) : inverse s d d = 1 := by
  simp [inverse,Ne.symm sd]

theorem inverse_lt (s d x : Nat) : inverse s d x < 4 := by
  unfold inverse
  repeat' first | split | omega

theorem inverse_inj {s d : Nat} (hs : s < 4) (hd : d < 4) (sd : s ≠ d)
    {i j : Nat} (hi : i < 4) (hj : j < 4) :
    inverse s d i = inverse s d j ↔ i = j := by
  have eq (a : Nat) (ha : a < 4) : labelPeg s d (inverse s d a) = a :=
    (inverse_spec hs hd sd _ _ (inverse_lt ..) ha).mpr rfl
  exact ⟨fun h => (eq i hi).symm.trans ((congrArg (labelPeg s d) h).trans (eq j hj)),
    congrArg _⟩

theorem inverse_quad {s d : Nat} (hs : s < 4) (hd : d < 4) (sd : s ≠ d)
    {i j k : Nat} (q : Quad s i j k) :
    Quad 0 (inverse s d i) (inverse s d j) (inverse s d k) := by
  obtain ⟨_,hi,hj,hk,q₁,q₂,q₃,q₄,q₅,q₆⟩ := q
  rw [← inverse_src s d]
  exact ⟨inverse_lt .., inverse_lt .., inverse_lt .., inverse_lt ..,
    mt (inverse_inj hs hd sd hs hi).mp q₁, mt (inverse_inj hs hd sd hs hj).mp q₂,
    mt (inverse_inj hs hd sd hs hk).mp q₃, mt (inverse_inj hs hd sd hi hj).mp q₄,
    mt (inverse_inj hs hd sd hi hk).mp q₅, mt (inverse_inj hs hd sd hj hk).mp q₆⟩

private theorem shape_eq {f g : Nat → Bool} (h : ∀ p, p < 4 → f p = g p) (n : Nat) :
    shape (fun _ => f) n = shape (fun _ => g) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Bool.eq_iff_iff, shape,shape,ih,union_iff,union_iff]
    apply exists_congr
    intro a
    by_cases ha : a < 4
    · rw [h a ha]
    · simp [ha]

private theorem has_iff (p i j : Nat) :
    hasPeg p (letter i j) = true ↔ p = i ∨ p = j := by
  by_cases h : i ≤ j <;>
    simp [hasPeg,letter,Nat.min_def,Nat.max_def,h] <;> omega

private theorem inner_perm {p : Nat} (hp : p < 4) : labelPeg 0 1 p = p := by
  have check : ∀ p : Fin 4, labelPeg 0 1 p = p.val := by decide +kernel
  exact check ⟨p,hp⟩

theorem cycle_eq {s d : Nat} (hs : s < 4) (hd : d < 4) (sd : s ≠ d)
    {v i j k : Nat} (hv : v < 4) (hi : i < 4) (hj : j < 4) (hk : k < 4) (n c : Nat) :
    bitword n s d (cyc v i j k c) =
      bitword n 0 1 (cyc (inverse s d v) (inverse s d i) (inverse s d j) (inverse s d k) c) := by
  induction c generalizing i j k with
  | zero => rfl
  | succ c ih =>
    have ex := ih hj hk hi
    simp only [cyc,bitword,List.map_cons] at ex ⊢
    rw [ex]
    apply congrArg (List.cons · _)
    apply shape_eq
    intro p hp
    rw [Bool.eq_iff_iff, has_iff, inner_perm hp, has_iff,
      inverse_spec hs hd sd p v hp hv, inverse_spec hs hd sd p i hp hi]

theorem entry_eq {s d a i : Nat} (hs : s < 4) (hd : d < 4) (sd : s ≠ d)
    (ha : a < 4) (hi : i < 4) (v : Five) :
    v.entry 1 (inverse s d a) (inverse s d i) = v.entry d a i := by
  rw [← inverse_dst sd]
  simp only [Five.entry,inverse_inj hs hd sd hi hd,inverse_inj hs hd sd hi ha]

end Hanoi.SeedProof
end

