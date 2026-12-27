module

public import AMQ.GhostPack

@[expose] public section

/-! The two constructions give a pointwise upper bound for every deletion budget. -/

namespace AMQ

open Real Filter Topology

private theorem compression_parameters {n K : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hK : 4 ≤ K) (hp : 0 < ε)
    (hℓ : (K : ℝ) ≤ Real.log (1 / ε)) :
    ∃ M r : ℕ, 0 < M ∧ r + n = n * K ∧ r ≤ M ∧
      ((n : ℝ) + r) / M ≤ ε ∧
      (M : ℝ) ≤ n * (K + 1 : ℝ) * Real.exp (Real.log (1 / ε)) := by
  let M := ⌈(n : ℝ) * K / ε⌉₊
  let r := n*K - n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hround : (n : ℝ) * K / ε ≤ M := Nat.le_ceil _
  have hM : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hround
  have hunit : 1 ≤ (1 : ℝ) / ε := by
    rw [← Real.exp_log (show 0 < (1 : ℝ) / ε by positivity)]
    exact Real.one_le_exp (hk.le.trans hℓ)
  have hr : r + n = n * K :=
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))
  have hr' : (r : ℝ) + n = n * (K : ℝ) := by exact_mod_cast hr
  refine ⟨M, r, by exact_mod_cast hM, hr, ?_, ?_, ?_⟩
  · have hbound : (r : ℝ) ≤ M := by
      apply le_trans _ hround
      rw [div_eq_mul_one_div]
      exact (show (r : ℝ) ≤ n * (K : ℝ) by linarith).trans
        (le_mul_of_one_le_right (by positivity) hunit)
    exact_mod_cast hbound
  · rw [div_le_iff₀ hM, mul_comm ε, add_comm, hr', ← div_le_iff₀ hp]
    exact hround
  · have hceil : (M : ℝ) < (n : ℝ) * K / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [Real.exp_log (by positivity)]
    rw [div_eq_mul_one_div] at hceil
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (1 : ℝ) / ε by positivity)]


/-- The argument for the compressed representation only needs the regime
where the deletion term is at most the fingerprint overhead. -/
theorem optimalBits_compressed_nats (u : ℕ) {n K D : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hK : 4 ≤ K) (hKn : K ≤ n) (hp : 0 < ε)
    (hℓ : (K : ℝ) ≤ Real.log (1 / ε)) (hd : (D : ℝ) * Real.log (1 / ε) ≤ n) :
    (optimalBits u n D ε : ℝ) * Real.log 2 ≤
      (n + (D : ℝ)) * Real.log (1 / ε) + n * compressionOverhead n K
      + Real.log (n + 2) + Real.log 2 := by
  obtain ⟨M,r,hM,hr,hrM,hε,hM'⟩ := compression_parameters hn hK hp hℓ
  let ℓ := Real.log (1 / ε)
  let t := ⌊n * ℓ / (ℓ + 2 * Real.log K)⌋₊
  have ht : t = ⌊n * ℓ / (ℓ + 2 * Real.log K)⌋₊ := rfl
  have hb := threshold_bounds hK hKn hℓ ht
  let s := n + D - t
  have hs : s + t = n + D := Nat.sub_add_cancel (hb.2.trans (Nat.le_add_right n D))
  obtain ⟨C,hC,hcost⟩ := cover_code_space hn hK hKn hℓ hd hr hrM hM' ht hs
  let N := coverCodeCount M r t D s C
  have hN : 0 < N := Nat.add_pos_left (Nat.choose_pos (Nat.le_add_left t M)) _
  have hfeas : Feasible u n D ε (Nat.clog 2 N) :=
    Ghosts.feasible u n D (Ghosts.blocksOfCovers C hC) hb.1 hM hs hε
      (Nat.le_pow_clog (by decide) N)
  have hopt : (optimalBits u n D ε : ℝ) ≤ Nat.clog 2 N := by
    exact_mod_cast optimalBits_le hfeas
  apply (mul_le_mul_of_nonneg_right hopt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).trans
  exact (clog_cost hN).trans (add_le_add_left hcost _)

/-- The cost of choosing the cover, the support size, the auxiliary
multisets, and rounding the number of bits vanishes per slot. -/
private theorem overhead_eventually {ι : Type*} {l : Filter ι} {n K : ι → ℕ}
    (hn : Tendsto n l atTop) (hK : Tendsto K l atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, (n i : ℝ) * compressionOverhead (n i) (K i)
      + Real.log (n i + 2) + Real.log 2 ≤ (n i : ℝ) * η := by
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hK' : Tendsto (fun i => (K i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hK
  have hlog : Tendsto (fun i => Real.log ((n i : ℝ) + 2) / (n i : ℝ)) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ (2 : ℝ) hn')
  have hround : Tendsto (fun i => Real.log 2 / (n i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn'
  have ho := ((compressionOverhead_tendsto hn' hK').add hlog).add hround
  simp only [add_zero] at ho
  filter_upwards [ho.eventually_lt_const hη, hn'.eventually (eventually_gt_atTop 0)] with i hi hpos
  have hi' := mul_le_mul_of_nonneg_left hi.le hpos.le
  change (0 : ℝ) < n i at hpos
  simp only [mul_add, mul_div_cancel₀ _ hpos.ne'] at hi'
  exact hi'

/-- Uniform upper bound in nats. The second summand is the smaller of the
deletion and fingerprint costs. No universe-size assumption is needed. -/
theorem upper_eventually {ι : Type*} {l : Filter ι}
    (u D : ι → ℕ) {n : ι → ℕ} {ε : ι → ℝ}
    (hn : Tendsto n l atTop) (hε : Tendsto ε l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < ε i) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, (optimalBits (u i) (n i) (D i) (ε i) : ℝ) * Real.log 2 ≤
      (n i : ℝ) * Real.log (1 / ε i) + min ((D i : ℝ) * Real.log (1 / ε i)) (n i : ℝ)
        + (n i : ℝ) * η := by
  let ℓ := fun i => Real.log (1 / ε i)
  have herr : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hε,hp⟩
  have hℓ : Tendsto ℓ l atTop := by
    simpa [ℓ, Function.comp_def, one_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp herr)
  let K := fun i => min (n i) ⌊ℓ i⌋₊
  have hK : Tendsto K l atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [hn.eventually (eventually_ge_atTop b),
      (tendsto_nat_floor_atTop.comp hℓ).eventually (eventually_ge_atTop b)] with i hi hi'
    exact le_min hi hi'
  filter_upwards [hK.eventually (eventually_ge_atTop 4),
    hn.eventually (eventually_ge_atTop 1), hp,
    hℓ.eventually (eventually_ge_atTop 0), overhead_eventually hn hK hη,
    fingerprint_eventually u D hn hε hp hη] with i hk hi hpi hl hc hf
  have hkn : K i ≤ n i := min_le_left _ _
  have hkl : (K i : ℝ) ≤ ℓ i :=
    (show (K i : ℝ) ≤ (⌊ℓ i⌋₊ : ℝ) by exact_mod_cast min_le_right (n i) ⌊ℓ i⌋₊).trans
      (Nat.floor_le hl)
  rcases le_total ((D i : ℝ) * Real.log (1 / ε i)) (n i : ℝ) with hd | hd
  · rw [min_eq_left hd]
    apply (optimalBits_compressed_nats (u i) hi hk hkn hpi hkl hd).trans
    linarith only [hc]
  · rw [min_eq_right hd]
    linarith only [hf]

end AMQ
