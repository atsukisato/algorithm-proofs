module

public import Reversals.CodeMark
public import Reversals.Bits

/-!
# Encoding the endpoint of a reversal sequence

At the first mark, either skip that mark or specify the length of a move
covering it and the offset of the mark from its left end. Transport the
marks as in CodeMark. The encoder may change the path, preserving the
integer budget and destination. The decoder needs neither the budget nor
the number of moves.
-/

@[expose] public section
namespace Reversals
namespace Coding
open scoped Classical

/-- Parse one prefix. The value on malformed input is immaterial. -/
noncomputable def parse (b : List Bool) : ℕ × List Bool :=
  if h : ∃ p : ℕ × List Bool, encNat p.1 ++ p.2 = b then h.choose else (0, [])

theorem parse_append (n : ℕ) (b : List Bool) : parse (encNat n ++ b) = (n,b) := by
  have h : ∃ p : ℕ × List Bool, encNat p.1 ++ p.2 = encNat n ++ b := ⟨(n,b), rfl⟩
  unfold parse
  rw [dite_eq_left h]
  exact Prod.ext (encNat_inj h.choose_spec).1 (encNat_inj h.choose_spec).2

def move (x : List ℕ) (a l : ℕ) : List ℕ :=
  x.take a ++ ((x.drop a).take l).reverse ++ (x.drop a).drop l

theorem move_append (u v w : List ℕ) :
    move (u ++ v ++ w) u.length v.length = u ++ v.reverse ++ w := by
  simp [move, List.append_assoc]

/-- One fuel unit per directive suffices. The bit length is always enough. -/
noncomputable def run : ℕ → List ℕ → List ℕ → List Bool → List ℕ
  | f+1, x, k::K, true::b =>
    let (l,c) := parse b
    let (d,e) := parse c
    run f (move x (k-d) l) (update (k-d) l (k::K)) e
  | f+1, x, _::K, false::b => run f x K b
  | _, x, _, _ => x

private theorem logmono {i j : ℕ} (h : i ≤ j) : i.log2 ≤ j.log2 := by
  by_cases hi : i = 0
  · subst i
    exact Nat.zero_le _
  exact (Nat.le_log2 (by omega : j ≠ 0)).mpr ((Nat.log2_self_le hi).trans h)

private theorem encode {x y K ls : List ℕ} (p : Path x y ls)
    (hc : Covers x y (ls.map Nat.log2).sum K) :
    ∃ b : List Bool, b.length ≤ K.length + 13*(ls.map Nat.log2).sum ∧
      ∀ f, b.length ≤ f → run f x K b = y := by
  classical
  generalize he : K.length + 13*(ls.map Nat.log2).sum = n
  induction n using Nat.strong_induction_on generalizing x K ls with
  | ind n ih =>
    by_cases hxy : x = y
    · refine ⟨[], Nat.zero_le _, ?_⟩
      intro f _
      cases f <;> cases K <;> simpa [run]
    cases K with
    | nil =>
      cases p with
      | nil => exact (hxy rfl).elim
      | cons u v w hv hp =>
        obtain ⟨_, hi, _⟩ := hc u v w _ rfl hv hp (by simp)
        contradiction
    | cons k K =>
      by_cases h : ∃ (u v w m : List ℕ), x = u ++ v ++ w ∧ 2 ≤ v.length ∧
          Path (u ++ v.reverse ++ w) y m ∧
          v.length.log2 + (m.map Nat.log2).sum = (ls.map Nat.log2).sum ∧
          u.length ≤ k ∧ k < u.length + v.length
      · obtain ⟨u, v, w, m, rfl, hv, hp, hs, hk, hk'⟩ := h
        rw [← hs] at hc
        have hl : 1 ≤ v.length.log2 := (Nat.le_log2 (by omega)).mpr hv
        have hh := transfer hc hv
        have hn : (update u.length v.length (k::K)).length + 13*(m.map Nat.log2).sum < n := by
          simp only [update, List.length_cons, List.length_map] at he ⊢
          omega
        obtain ⟨b, hb, hrun⟩ := ih _ hn hp hh rfl
        refine ⟨true :: (encNat v.length ++ (encNat (k-u.length) ++ b)), ?_, ?_⟩
        · have hl' := logmono (show k-u.length ≤ v.length by omega)
          have hh1 := encNat_length v.length
          have hh2 := encNat_length (k-u.length)
          simp only [update, List.length_cons, List.length_map, List.length_append] at he hb ⊢
          omega
        · intro f hf
          cases f with
          | zero => simp at hf
          | succ f =>
            rw [run, parse_append]
            simp only [parse_append, Nat.sub_sub_self hk, move_append]
            apply hrun
            simp only [List.length_cons, List.length_append] at hf
            omega
      · have hh : Covers x y (ls.map Nat.log2).sum K := by
          intro u v w m hu hv hp hs
          obtain ⟨j, hj, h1, h2⟩ := hc u v w m hu hv hp hs
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (h ⟨u, v, w, m, hu, hv, hp, hs, h1, h2⟩).elim
          exact ⟨j, hj, h1, h2⟩
        have hn : K.length + 13*(ls.map Nat.log2).sum < n := by
          rw [List.length_cons] at he
          omega
        obtain ⟨b,hb,hrun⟩ := ih _ hn p hh rfl
        refine ⟨false :: b, by rw [List.length_cons]; omega, ?_⟩
        intro f hf
        cases f with
        | zero => simp at hf
        | succ f => exact hrun f (Nat.succ_le_succ_iff.mp hf)

end Coding

/-- The cost of describing an endpoint depends on the lengths of the
reversals and the size of the starting row. The decoder is independent
of the target, the number of moves and the budget. -/
theorem coding_lemma (y : List ℕ) :
    ∃ decode : List Bool → List ℕ, ∀ (x ls : List ℕ), Path y x ls →
      ∃ bits : List Bool, decode bits = x ∧ bits.length ≤ y.length + 13 * (ls.map Nat.log2).sum := by
  refine ⟨fun b => Coding.run b.length y (List.range y.length) b, ?_⟩
  intro x ls p
  obtain ⟨b,hb,hrun⟩ := Coding.encode p (Coding.initial y x _)
  exact ⟨b, hrun b.length le_rfl, by simpa using hb⟩

end Reversals
end
