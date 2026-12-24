module
public import Hanoi.Transfer
public import Hanoi.Normalize

/-!
Sharp stage-scale asymptotics at every fixed peg count from optimal
four-peg lengths and the integer split inequalities for five or more pegs.
The proof uses intervals of propagated offsets in place of an explicit
allocation to all the four-peg arrays in Section 3.
-/

@[expose] public section
namespace Hanoi

private theorem excludes_above {u : Bool} {p k r c d : Nat}
    (hr : r ≤ span u p k) (h : d * peak u p k ≤ c * 2^k * copies p k) :
    ¬above p k r c d := by
  have bound := Nat.le_trans (Nat.mul_le_mul_left _ (log_le_peak hr)) h
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left bound (width p k))
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

theorem general_liminf_upper (recurrence : CountingRecurrence) {p a b : Nat}
    (hp : 4 ≤ p) (hb : 0 < b) (h : liminfAbove p a b) : constantAbove fourLeft a b := by
  obtain ⟨c,d,hd,gap,K,H⟩ := h
  apply Classical.byContradiction
  intro hf
  obtain ⟨J,hJ⟩ := transfer_upper (u := false) recurrence hp hb hf hd gap
  exact excludes_above (Nat.zero_le _) (hJ (max J K) (Nat.le_max_left ..))
    (H _ (Nat.le_max_right ..) 0 (Nat.zero_le _))

theorem general_limsup_upper (recurrence : CountingRecurrence) {p a b : Nat}
    (hp : 4 ≤ p) (hb : 0 < b) (h : limsupAbove p a b) : constantAbove fourMax a b := by
  obtain ⟨c,d,hd,gap,H⟩ := h
  apply Classical.byContradiction
  intro hf
  obtain ⟨J,hJ⟩ := transfer_upper (u := true) recurrence hp hb hf hd gap
  obtain ⟨k,hk,r,hr,ht⟩ := H J
  exact excludes_above (u := true) hr (hJ k hk) ht

/-- An offset maximizing a single four-peg stage gives witnesses at
arbitrarily late stages. Use the same offset per copy. -/
theorem general_limsup_lower (recurrence : CountingRecurrence) (lengths : FourOptimalLengths)
    {p a b : Nat} (hp : 4 ≤ p) (hb : 0 < b) (h : constantAbove fourMax a b) :
    limsupAbove p a b := by
  obtain ⟨j,hj,hm⟩ := h
  obtain ⟨i,hi,he⟩ := fourMax_attained j
  rw [he] at hm
  obtain ⟨c,d,hd,hc,K,bandK⟩ := propagate_witness recurrence lengths hp hj hi hb hm
  have hmid : (a+c)*d < (b+d)*c := by grind
  obtain ⟨J,hJ⟩ := near_left (i := i) hp hd hmid
  obtain ⟨L,hL⟩ := width_large hp (i+(j+1-i))
  refine ⟨a+c,b+d,by omega,by grind,fun N => ?_⟩
  let k := N+J+L+K
  have hk : N ≤ k ∧ J ≤ k ∧ L ≤ k ∧ K ≤ k := by unfold k; omega
  have hw := hL k (by omega)
  rw [Nat.add_mul] at hw
  refine ⟨k, hk.1, i * copies p k, by omega, ?_⟩
  exact hJ k (by omega) _ (Nat.le_refl _) (bandK k (by omega) _ (Nat.le_refl _) hw)

/-- The left endpoint provides the bound near zero. Its successor,
viewed at the right endpoint, provides twice that bound on the rest
of the stage. The two propagated intervals overlap eventually. -/
theorem general_liminf_lower (recurrence : CountingRecurrence) (lengths : FourOptimalLengths)
    {p a b : Nat} (hp : 4 ≤ p) (hb : 0 < b) (h : constantAbove fourLeft a b) :
    liminfAbove p a b := by
  obtain ⟨j,hj,hleft⟩ := h
  have hright : 2^((2*a)*2^j) < fourCount j (j+1)^b := by
    have hs : fourLeft j ^ 2 ≤ fourLeft (j+1) :=
      fourLower_of_lengths lengths j hj 0 (Nat.zero_le _) 0 (Nat.zero_le _) (Or.inl rfl)
    have he : fourCount j (j+1) = fourLeft (j+1) := by
      simp only [fourLeft, fourCount, triangle_succ, Nat.add_zero]
    rw [he, Nat.mul_assoc, Nat.mul_comm 2 (a * 2^j), Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left hleft (by decide : 2 ≠ 0))
      (by rw [← Nat.pow_mul, Nat.mul_comm b, Nat.pow_mul]; exact Nat.pow_le_pow_left hs _)
  obtain ⟨c,d,hd,hc,K,left⟩ :=
    propagate_witness (i := 0) recurrence lengths hp hj (Nat.zero_le _) hb hleft
  obtain ⟨e,f,hf,he,L,right⟩ :=
    propagate_witness recurrence lengths hp hj (Nat.le_refl _) hb hright
  obtain ⟨u,v,hv,hu,h₁,h₂⟩ := common_margin hb hc he
  obtain ⟨J,hJ⟩ := near_left (i := j+1) hp hd h₁
  obtain ⟨M,hM⟩ := width_large hp ((j+1)+(j+1))
  refine ⟨u,v,hv,hu,J+K+L+M,fun k hk r hr => ?_⟩
  by_cases hl : r ≤ (j+1) * copies p k
  · have hw := hM k (by omega)
    rw [Nat.add_mul] at hw
    apply hJ k (by omega) r hl
    exact left k (by omega) r (by simp) (by rw [Nat.sub_zero]; omega)
  · apply within_stage hp hf h₂ hr
    exact right k (by omega) r (by omega) (by simpa using hr)

/-- Both limits at once for all fixed p ≥ 4. Neither the constants nor
any limit are assumed. The hypotheses concern finite transfers only. -/
theorem sharp_of_recurrence (lengths : FourOptimalLengths) (recurrence : CountingRecurrence) :
    SharpAsymptotics := by
  intro p hp a b hb
  exact ⟨⟨general_liminf_upper recurrence hp hb, general_liminf_lower recurrence lengths hp hb⟩,
    ⟨general_limsup_upper recurrence hp hb, general_limsup_lower recurrence lengths hp hb⟩⟩

end Hanoi
end
