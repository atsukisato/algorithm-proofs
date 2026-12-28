module

public import HalfSelection.Budget
public import HalfSelection.Layer

/-! Iteration of compression steps. Every wire that leaves the active set
is kept as a physical output. It will be an input to a smaller selection
problem, so we account separately for the cost already spent on it. -/

@[expose] public section
namespace HalfSelection

/-- One deterministic step with the indicated loss of wires and gain in sparsity. -/
def Progress : Prop :=
  ∀ {N t P D j : ℕ}, Step t j → 2^(level t) ≤ N → P*D ≤ N →
    Wide N t (P*D) → D ≤ 2^(8192*t^2) →
    ∃ (R E : ℕ) (g : (Fin P × Fin D → Bool) →
      ((Fin R × Fin E) ⊕ Fin (P*D-R*E)) → Bool),
      Net (P*D*j) g ∧ R*E ≤ P*D ∧ E ≤ 2^(8192*(t+1)^2) ∧
      (P*D-R*E)*(level t+j+1)*(t*(t+1)) ≤ N ∧
      ∀ x, hit x ≤ cap N t (level t) → hit (g x ∘ Sum.inl) ≤ cap N (t+1) (level t+j)

/-- Out of PD currently active wires, k are certified zero at the end. -/
def Solved (N K t x P D : ℕ) : Prop :=
  ∃ (k s : ℕ) (f : (Fin P × Fin D → Bool) → (Fin k ⊕ Fin (P*D-k)) → Bool),
    Net s f ∧ k ≤ P*D ∧ N ≤ 2*k ∧ s + P*D*x ≤ k*K + N/t ∧
    ∀ a, hit a ≤ cap N t x → ∀ i, f a (.inl i) = false

variable {N K t x j P D R E : ℕ}

lemma solved_end (ht : 0 < t) (hw : Wide N t (P*D)) (hn : N < 2^K) :
    Solved N K t K P D := by
  let e : (Fin (P*D) ⊕ Fin (P*D-P*D)) ≃ (Fin P × Fin D) :=
    Fintype.equivOfCardEq (by simp)
  refine ⟨P*D, 0, _, Net.relabel e, le_rfl, hw.half ht, by simp, ?_⟩
  intro a ha i
  rw [cap_end hn] at ha
  change a (e (.inl i)) = false
  apply Bool.eq_false_iff.mpr
  intro h
  have hm : (e (.inl i)).1 ∈ Finset.univ.filter (fun p => ∃ d, a (p,d) = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e (.inl i)).2, h⟩
  exact (Nat.not_lt.mpr ha) (Finset.card_pos.mpr ⟨_,hm⟩)

lemma solved_step (ht : 0 < t)
    {g : (Fin P × Fin D → Bool) → ((Fin R × Fin E) ⊕ Fin (P*D-R*E)) → Bool}
    (hg : Net (P*D*j) g) (ha : R*E ≤ P*D)
    (hr : (P*D-R*E)*(x+j+1)*(t*(t+1)) ≤ N)
    (hq : ∀ a, hit a ≤ cap N t x → hit (g a ∘ Sum.inl) ≤ cap N (t+1) (x+j))
    (h : Solved N K (t+1) (x+j) R E) : Solved N K t x P D := by
  obtain ⟨k,s,f,hf,hk,hw,hp,hz⟩ := h
  let e : Fin (P*D-k) ≃ (Fin (R*E-k) ⊕ Fin (P*D-R*E)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let out := ((Equiv.refl (Fin k)).sumCongr e).trans (Equiv.sumAssoc _ _ _).symm
  have n := (hg.seq (hf.par (Net.id (Fin (P*D-R*E))))).seq (Net.relabel out)
  refine ⟨k, P*D*j+s, _, n.weaken (by omega), hk.trans ha, hw, pay_step ht ha hr hp, ?_⟩
  intro a h₀ i
  exact hz (g a ∘ Sum.inl) (hq a h₀) i

lemma level_strict (t : ℕ) : level t < level (t+1) := by
  unfold level
  linarith [Nat.zero_le t, Nat.zero_le (t^2)]

/-- Use a larger last increment so every block has the same type of estimate.
This avoids any rounding loss in passing the endpoint. -/
theorem iterate {N K t P D : ℕ} (hp : Progress) (ht : 1024 ≤ t)
    (hK : level (t+1) ≤ K) (hN : N < 2^K) (hK' : 2^(K-1) ≤ N)
    (hm : P*D ≤ N) (hw : Wide N t (P*D)) (hd : D ≤ 2^(8192*t^2)) :
    Solved N K t (level t) P D := by
  have hlt := level_strict t
  have hn : 2^(level t) ≤ N :=
    le_trans (Nat.pow_le_pow_right (by decide) (show level t ≤ K-1 by omega)) hK'
  let j := if level (t+2) ≤ K then level (t+1) - level t else K - level t
  have hs : Step t j := by
    have hnext : level (t+1) < level (t+2) := level_strict (t+1)
    constructor
    · exact ht
    · unfold j; split <;> omega
    · unfold j; split <;> omega
  obtain ⟨R,E,g,hg,ha,he,hr,hq⟩ := hp hs hn hm hw hd
  have ht' : 0 < t := by omega
  have hw' := hw.next ht' ha hr
  apply solved_step ht' hg ha hr hq
  by_cases h : level (t+2) ≤ K
  · rw [show level t + j = level (t+1) by unfold j; simp only [ite_true, h]; omega]
    exact iterate hp (show 1024 ≤ t+1 by omega) h hN hK' (ha.trans hm) hw' he
  · rw [show level t + j = K by unfold j; simp only [ite_false, h]; omega]
    exact solved_end (by omega) hw' hN
termination_by K - level t
decreasing_by omega

end HalfSelection
