module

public import HalfSelection.Block
public import HalfSelection.Discard
public import HalfSelection.Finish
public import HalfSelection.Iteration
public import HalfSelection.Union

/-! Build the fixed wires for one step and initialize the packet induction. -/

@[expose] public section
namespace HalfSelection

/-- A single permutation is chosen before any message is supplied. -/
theorem step_exists : Progress := by
  intro N t P D j hs hn hm hw hd
  have ht : 0 < t := by have := hs.large; omega
  have half := hw.half ht
  have hP : 0 < P := by
    have hp : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hn
    by_contra! hz
    rw [show P = 0 by omega, zero_mul] at half
    omega
  let B := 2^(4*j)
  let R := (P*D)/B
  have hB : 0 < B := Nat.two_pow_pos _
  have hR : R * B ≤ P*D := Nat.div_mul_le_self _ _
  have hR' : R ≤ P*D := (Nat.le_mul_of_pos_right _ hB).trans hR
  obtain ⟨f, bad, cert, hf, hb, hc, hq, hcert⟩ :=
    exists_block j t (Fin B) (Fintype.card_fin _)
  have hv := packet_sparse hs.large half hd
  have hv' : cap N t (level t) ≤ P :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hv
  have bound := union_small hs (Nat.succ_pos _) hP hR' hd hv (cap_gap N t (level t) j) hc
  obtain ⟨g,hg,hh⟩ := exists_layer bad cert f hf hq hcert hR hv' bound
  refine ⟨R, B-bad.card, g, hg, (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans hR,
    ?_, discard_bound hs hn hm hb, fun a ha => Nat.le_of_lt_succ (hh a ha)⟩
  apply le_trans (Nat.sub_le _ _)
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [hs.range.2]

private lemma start_cap {N t : ℕ} (ht : 0 < t) :
    N / ((t+1)*2^level (t+1)) ≤ cap N t (level t) := by
  have hle := Nat.pow_le_pow_right (show 0 < 2 by decide) (level_strict t).le
  exact (Nat.div_le_div_left (Nat.mul_le_mul_left (t+1) hle)
    (by positivity) (a := N)).trans
      (Nat.div_le_div_right (Nat.le_mul_of_pos_right _ ht))

private theorem hit_single {N : ℕ} (x : Fin N → Bool) :
    hit (fun p : Fin N × Fin 1 => x p.1) = wt x := by
  simp [hit,wt]

theorem compaction (t : ℕ) (ht : 1024 ≤ t) :
    Compacts ((t+1)*2^level (t+1)) := by
  intro N
  let K := Nat.log 2 N + 1
  let L := (t+1)*2^level (t+1)
  have hnk : N < 2^K := Nat.lt_pow_succ_log_self (by decide) _
  by_cases h : level (t+1) ≤ K
  · have hlt := level_strict t
    have hn : 0 < N := by
      by_contra! hz
      have : K = 1 := by simp [K, show N = 0 by omega]
      have ha : level (t+1) > 1 := by
        unfold level
        have : 0 < (t+1)^3 := by positivity
        omega
      omega
    have hp : 2^(K-1) ≤ N := Nat.pow_log_le_self _ hn.ne'
    have hwide : Wide N t (N*1) := by rw [mul_one]; exact Wide.start _ (by omega)
    obtain ⟨k,s,f,hf,hk,hw,hs,hf'⟩ := iterate step_exists ht h hnk hp
      (show N*1 ≤ N by simp) hwide (Nat.two_pow_pos _)
    let e : Fin N × Fin 1 ≃ Fin N := Equiv.prodUnique _ _
    let out := (Equiv.refl (Fin k)).sumCongr
      (finCongr (show N-k = N*1-k by simp))
    have hcost : s ≤ k*(Nat.log 2 N+1) + N :=
      (Nat.le_add_right s _).trans (hs.trans (Nat.add_le_add_left (Nat.div_le_self _ _) _))
    refine ⟨k, s, by simpa using hk, hw, hcost, _,
      (((Net.relabel e).seq hf).seq (Net.relabel out)).weaken (by omega), ?_⟩
    intro a ha i
    exact hf' (a ∘ e) (by rw [show hit (a ∘ e) = wt a from hit_single a]
                          exact ha.trans (start_cap (by omega))) i
  · have hsmall : N < L :=
      hnk.trans_le ((Nat.pow_le_pow_right (by decide) (le_of_not_ge h)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)))
    let e : (Fin N ⊕ Fin (N-N)) ≃ Fin N := Fintype.equivOfCardEq (by simp)
    refine ⟨N, 0, le_rfl, by omega, Nat.zero_le _, _, Net.relabel e, ?_⟩
    intro a ha i
    rw [Nat.div_eq_of_lt hsmall] at ha
    apply Bool.eq_false_iff.mpr
    intro he
    exact (Nat.not_lt.mpr ha) (Finset.card_pos.mpr
      ⟨e (.inl i), Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)

end HalfSelection
