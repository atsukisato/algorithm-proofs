module

public import Reversals.Basic

/-!
# A moving set of marked positions

Fix a target and an exact integer budget. The marks must meet *every* possible
first interval of a path to that target for the specified budget. We can
discard an unusable mark. After a move, carry each mark with its entry and
add the two endpoints of the move. This keeps the invariant even when
intervals nest. Positions in this file are zero-based.
-/

@[expose] public section
namespace Reversals.Coding

/-- Every possible first interval contains a marked position. -/
def Covers (x y : List ℕ) (t : ℕ) (K : List ℕ) : Prop :=
  ∀ (u v w ls : List ℕ), x = u ++ v ++ w → 2 ≤ v.length →
    Path (u ++ v.reverse ++ w) y ls →
    v.length.log2 + (ls.map Nat.log2).sum = t →
    ∃ i ∈ K, u.length ≤ i ∧ i < u.length + v.length

theorem initial (x y : List ℕ) (t : ℕ) : Covers x y t (List.range x.length) := by
  intro u v w _ h hv _ _
  subst x
  refine ⟨u.length, List.mem_range.mpr ?_, le_rfl, ?_⟩
  · simp only [List.length_append]
    omega
  · omega

/-- Transport one zero-based index through the move on [a, a+l). -/
def carry (a l i : ℕ) : ℕ :=
  if a ≤ i ∧ i < a+l then a+a+l-1-i else i

def update (a l : ℕ) (K : List ℕ) : List ℕ :=
  a :: (a+l-1) :: K.map (carry a l)

private theorem cut {a b c d : List ℕ} (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    ∃ e, c = a ++ e ∧ b = e ++ d := by
  rcases List.append_eq_append_iff.mp h with h' | ⟨e, he, _⟩
  · exact h'
  · have ha := congrArg List.length he
    rw [List.length_append] at ha
    obtain ⟨rfl, rfl⟩ := List.append_inj h (by omega)
    exact ⟨[], by simp, by simp⟩

private theorem marked_outside {a l i : ℕ} {K : List ℕ} (hi : i ∈ K)
    (hout : i < a ∨ a+l ≤ i) : i ∈ update a l K := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨i, hi, ite_eq_right (by omega)⟩

/-- Two disjoint reversals can be exchanged. The later one is to the left. -/
private theorem left {u v w y K p q r ls : List ℕ} {t : ℕ}
    (hc : Covers (u ++ v ++ w) y (v.length.log2 + t) K)
    (hv : 2 ≤ v.length) (he : u ++ v.reverse ++ w = p ++ q ++ r)
    (hq : 2 ≤ q.length) (hp : Path (p ++ q.reverse ++ r) y ls)
    (hs : q.length.log2 + (ls.map Nat.log2).sum = t)
    (hl : p.length + q.length ≤ u.length) :
    ∃ i ∈ update u.length v.length K, p.length ≤ i ∧ i < p.length + q.length := by
  rw [List.append_assoc] at he
  obtain ⟨b, hu, hr⟩ := cut he.symm (by simpa only [List.length_append] using hl)
  subst u r
  obtain ⟨i, hi, h1, h2⟩ := hc p q (b ++ v ++ w) (v.length :: ls)
    (by simp only [List.append_assoc]) hq (by
      rw [show p ++ q.reverse ++ (b ++ v ++ w) =
        (p ++ q.reverse ++ b) ++ v ++ w by simp only [List.append_assoc]]
      apply Path.cons _ _ _ hv
      simpa only [List.append_assoc] using hp) (by
      simp only [List.map_cons, List.sum_cons]
      omega)
  refine ⟨i, marked_outside hi (Or.inl ?_), h1, h2⟩
  simp only [List.length_append]
  omega

/-- Two disjoint reversals can be exchanged. The later one is to the right. -/
private theorem right {u v w y K p q r ls : List ℕ} {t : ℕ}
    (hc : Covers (u ++ v ++ w) y (v.length.log2 + t) K)
    (hv : 2 ≤ v.length) (he : u ++ v.reverse ++ w = p ++ q ++ r)
    (hq : 2 ≤ q.length) (hp : Path (p ++ q.reverse ++ r) y ls)
    (hs : q.length.log2 + (ls.map Nat.log2).sum = t)
    (hr : u.length + v.length ≤ p.length) :
    ∃ i ∈ update u.length v.length K, p.length ≤ i ∧ i < p.length + q.length := by
  rw [List.append_assoc p] at he
  obtain ⟨b, hp', hw⟩ := cut he (by simpa only [List.length_append, List.length_reverse] using hr)
  subst p w
  obtain ⟨i, hi, h1, h2⟩ := hc (u ++ v ++ b) q r (v.length :: ls)
    (by simp only [List.append_assoc]) hq (by
      rw [show u ++ v ++ b ++ q.reverse ++ r =
        u ++ v ++ (b ++ q.reverse ++ r) by simp only [List.append_assoc]]
      apply Path.cons _ _ _ hv
      simpa only [List.append_assoc] using hp) (by
      simp only [List.map_cons, List.sum_cons]
      omega)
  simp only [List.length_append, List.length_reverse] at h1 h2 ⊢
  exact ⟨i, marked_outside hi (Or.inr (by omega)), h1, h2⟩

/-- A nested move can be performed first in reflected coordinates. -/
private theorem inside {u v w y K p q r ls : List ℕ} {t : ℕ}
    (hc : Covers (u ++ v ++ w) y (v.length.log2 + t) K)
    (hv : 2 ≤ v.length) (he : u ++ v.reverse ++ w = p ++ q ++ r)
    (hq : 2 ≤ q.length) (hp : Path (p ++ q.reverse ++ r) y ls)
    (hs : q.length.log2 + (ls.map Nat.log2).sum = t)
    (h1 : u.length ≤ p.length) (h2 : p.length + q.length ≤ u.length + v.length) :
    ∃ i ∈ update u.length v.length K, p.length ≤ i ∧ i < p.length + q.length := by
  rw [List.append_assoc, List.append_assoc p] at he
  obtain ⟨a, hpa, hvr⟩ := cut he h1
  subst p
  rw [← List.append_assoc] at hvr
  obtain ⟨b, hvb, hrb⟩ := cut hvr.symm (by
    simp only [List.length_append, List.length_reverse] at h2 ⊢
    omega)
  subst r
  have hv' : v = b.reverse ++ q.reverse ++ a.reverse := by
    simpa only [List.reverse_reverse, List.reverse_append, List.append_assoc] using
      congrArg List.reverse hvb
  let z := b.reverse ++ q ++ a.reverse
  have hz : z.length = v.length := by
    rw [hv']
    simp [z]
  obtain ⟨i, hi, hi1, hi2⟩ := hc (u ++ b.reverse) q.reverse (a.reverse ++ w)
    (z.length :: ls) (by rw [hv']; simp only [List.append_assoc])
    (by simpa using hq) (by
      rw [show u ++ b.reverse ++ q.reverse.reverse ++ (a.reverse ++ w) =
         u ++ z ++ w by simp only [z, List.reverse_reverse, List.append_assoc]]
      apply Path.cons _ _ _ (show 2 ≤ z.length by omega)
      simpa only [z, List.reverse_append, List.reverse_reverse, List.append_assoc] using hp)
    (by simp only [List.length_reverse, List.map_cons, List.sum_cons, hz]; omega)
  refine ⟨carry u.length v.length i, ?_, ?_⟩
  · apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_, hi, rfl⟩
  · simp only [z, List.length_append, List.length_reverse, carry] at hz hi1 hi2 ⊢
    split <;> omega

theorem transfer {u v w y K : List ℕ} {t : ℕ}
    (hc : Covers (u ++ v ++ w) y (v.length.log2 + t) K) (hv : 2 ≤ v.length) :
    Covers (u ++ v.reverse ++ w) y t (update u.length v.length K) := by
  intro p q r ls he hq hp hs
  by_cases hl : p.length + q.length ≤ u.length
  · exact left hc hv he hq hp hs hl
  by_cases hr : u.length + v.length ≤ p.length
  · exact right hc hv he hq hp hs hr
  by_cases hp1 : p.length ≤ u.length
  · exact ⟨u.length, .head _, hp1, by omega⟩
  by_cases hp2 : u.length + v.length ≤ p.length + q.length
  · exact ⟨u.length + v.length - 1, .tail _ (.head _), by omega, by omega⟩
  exact inside hc hv he hq hp hs (by omega) (by omega)

end Reversals.Coding
end
