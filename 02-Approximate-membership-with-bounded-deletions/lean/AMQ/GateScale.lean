module

public import AMQ.Gate
public import AMQ.StepScale

@[expose] public section

/-!
# Uniform estimates over all trimming choices

At fixed depth each restriction has a fixed positive probability threshold.
The number trimmed can still depend on the sample and parameters. Selecting
a violating count whenever one exists gives uniformity in that count.
-/

namespace AMQ.Sizes

open Filter Topology Real Arena

variable {ι : Type*} {l : Filter ι} {n b d K : ι → ℕ} {H : ι → ℝ} {H₀ K₀ C : ℝ}

private theorem all_trims {B : ι → ℕ} {P : ι → ℕ → Prop}
    (h : ∀ e : ι → ℕ, (∀ᶠ i in l, e i ≤ B i) → ∀ᶠ i in l, P i (e i)) :
    ∀ᶠ i in l, ∀ j ≤ B i, P i j := by
  classical
  have hex : ∀ i, ∃ j ≤ B i, P i j → ∀ t ≤ B i, P i t := by
    intro i
    by_cases hi : ∀ t ≤ B i, P i t
    · exact ⟨0, Nat.zero_le _, fun _ => hi⟩
    push Not at hi
    obtain ⟨j,hj,hbad⟩ := hi
    exact ⟨j, hj, fun hgood => (hbad hgood).elim⟩
  choose e he hp using hex
  filter_upwards [h e (Eventually.of_forall he)] with i hi
  exact hp i hi

private theorem band_cost (hs : Sizes l n b d K H H₀ K₀) {r : ι → ℝ}
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0)) (C η : ℝ) :
    Tendsto (fun i => (r i + log 2) / band C η / (b i * (d i : ℝ))) l (𝓝 0) := by
  have hc : Tendsto (fun i => log 2 / (b i * (d i : ℝ))) l (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_one,mul_zero] using hs.inv.const_mul (log 2)
  have ht := (hr.add hc).div tendsto_const_nhds (band_pos C η).ne'
  rw [add_zero,zero_div] at ht
  refine ht.congr' ?_
  filter_upwards with i
  rw [Pi.div_apply, ← add_div, div_right_comm]

/-- Every choice of successive removal counts satisfies the required
numerical constraints once the parameters are large enough. -/
theorem gate (hs : Sizes l n b d K H H₀ K₀) (k h : ℕ) {N : ι → ℕ} {r : ι → ℝ}
    (hN : Tendsto (fun i => (N i : ℝ) / n i) l (𝓝 1))
    (hle : ∀ᶠ i in l, N i ≤ n i)
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0))
    (s₀ : ℝ) (hC : 1 ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, Gate (n i) k (b i) (d i) (K i) (H i) s₀ C h (N i) (r i) δ := by
  induction h generalizing N r δ with
  | zero =>
    simp only [Gate]
    exact hs.endgame k hN hr hδ
  | succ h ih =>
    simp only [Gate]
    refine (hs.step k h hN hle (hs.band_cost hr C _) C (jumpError_pos hC hδ)).and
      ((hs.remove hN (jumpCap s₀ C) h).and (all_trims ?_))
    intro e he
    exact ih (hs.remain hN (jumpCap s₀ C) he)
      (hle.mono fun i hi => (Nat.sub_le _ (e i)).trans hi)
      (hs.nextErr hN hle hr (jumpCap s₀ C) h he (band_pos _ _) (jumpProb_pos s₀ hC hδ))
      (by positivity)

/-- The single-step constraints hold uniformly for up to one block
of removals. -/
theorem oneGate (hs : Sizes l n b d K H H₀ K₀) {r : ι → ℝ}
    (hr : Tendsto (fun i => r i / (b i * (d i : ℝ))) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, OneGate (n i) (b i) (d i) (K i) (H i) (r i) δ := by
  have hn : Tendsto (fun i => (n i : ℝ) / n i) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs.cap.eventually (eventually_gt_atTop 0)] with i hi
    exact (div_self (by positivity : (n i : ℝ) ≠ 0)).symm
  have hle : ∀ᶠ i in l, n i ≤ n i := Eventually.of_forall fun _ => le_rfl
  have hd := hs.remove hn 1 0
  simp only [one_mul,zero_mul,add_zero] at hd
  unfold OneGate
  refine (hs.step 1 0 hn hle (hs.band_cost hr 1 _) 1 (largeError_pos hδ)).and
    (hd.and (all_trims ?_))
  intro e he
  have heb : ∀ᶠ i in l, e i ≤ 1 * d i := by simpa only [one_mul] using he
  exact hs.endgame 1 (hs.remain hn 1 heb)
    (hs.nextErr hn hle hr 1 0 heb (band_pos _ _) (largeProb_pos hδ)) one_pos

end AMQ.Sizes
