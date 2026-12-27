module

public import AMQ.BlockComparison
public import AMQ.PrefixLoss

@[expose] public section

namespace AMQ
open Finset Real

/-- Summation by parts for the number of unexposed positions. -/
private theorem prefix_sum (f : ℕ → ℝ) (N : ℝ) (J : ℕ) :
    ∑ j ∈ range J, (N-j) * (f (j+1) - f j) =
      (∑ j ∈ range J, f (j+1)) + (N-J) * f J - N * f 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    push_cast
    ring

/-- All positions up to the last allowed prefix can use the same comparison
error. Remaining terms are bounded by the monotonicity of the second profile. -/
private theorem prefix_estimate {f g : ℕ → ℝ} {N ξ : ℝ} {J M : ℕ}
    (hJM : J ≤ M) (hfg : ∀ j ≤ J, f j ≤ g j + ξ)
    (hg : ∀ j < M, J ≤ j → g J ≤ g j) :
    ∑ j ∈ range J, (N-j) * (f (j+1) - f j) ≤
      (∑ j ∈ range M, g j) + (g J - g 0) + M * ξ - N * f 0 + (N-M)*f J := by
  have hshift : (∑ j ∈ range J, g (j+1)) =
      (∑ j ∈ range J, g j) + (g J - g 0) := by
    have h₁ := sum_range_sub g J
    rw [sum_sub_distrib] at h₁
    linarith
  have hfront : (∑ j ∈ range J, f (j+1)) ≤
      (∑ j ∈ range J, g j) + (g J - g 0) + J*ξ := by
    have h := sum_le_sum (s := range J)
      (f := fun j => f (j+1)) (g := fun j => g (j+1)+ξ)
      (fun j hj => hfg (j+1) (mem_range.mp hj))
    rw [sum_add_distrib, hshift, sum_const, card_range, nsmul_eq_mul] at h
    exact h
  have htail : ((M:ℝ)-J)*f J ≤ (∑ j ∈ range M, g j) -
      (∑ j ∈ range J, g j) + (M-J : ℝ)*ξ := by
    have h := sum_le_sum (s := range (M-J))
      (f := fun _ => f J) (g := fun j => g (J+j)+ξ) (fun j hj => by
        have hj' := mem_range.mp hj
        exact le_trans (hfg J le_rfl) (add_le_add_left (hg _ (by omega) (by omega)) ξ))
    have ht := sum_range_add g J (M-J)
    rw [Nat.add_sub_of_le hJM] at ht
    rw [sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_sub hJM] at h
    linarith
  rw [prefix_sum]
  linarith

end AMQ

namespace AMQ.Law
noncomputable section
open Finset Real
open scoped Classical


private theorem log_desc_add {N q l : ℕ} (h : q+l ≤ N) :
    log (N.descFactorial (q+l)) =
      log (N.descFactorial q) + log ((N-q).descFactorial l) := by
  have h₁ : (0:ℝ) < N.descFactorial q := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show q ≤ N by omega)
  have h₂ : (0:ℝ) < (N-q).descFactorial l := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show l ≤ N-q by omega)
  rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_right q l),
    Nat.add_sub_cancel_left, Nat.cast_mul, log_mul h₂.ne' h₁.ne', add_comm]

variable {Ω α A : Type} [Fintype Ω] (p : Law Ω) {M d J : ℕ}
    {Y : Ω → Finset α} (hY : ∀ x, (Y x).card = M) (C : Ω → A)
    [DecidableEq α] (W : Ω → Fin d → α) (S : Ω → Finset α)

theorem reveal_cost (hS : ∀ i, (S i).card = M+d) (hy : ∀ i, Y i = S i \ univ.image (W i))
    {ξ : ℝ} (href : d * log (M+d : ℕ) - p.H W (fun i => (C i,S i)) ≤ d*ξ)
    (j : ℕ) (hj : j < M) :
    d * log (M-j+d : ℕ) -
      (p.shuffle M).H (fun z => W z.1) (fun z => (prefixData hY C j z,S z.1)) ≤
      d*(ξ + d / ((M-j : ℕ):ℝ)) := by
  have h := p.H_reveal hY C W S hS hy j hj.le
  have h₁ := log_desc_add (N := M+d) (q := d) (l := j) (by omega)
  have h₂ := log_desc_add (N := M+d) (q := j) (l := d) (by omega)
  rw [add_comm d j, Nat.add_sub_cancel] at h₁
  rw [show M+d-j=M-j+d by omega] at h₂
  have h₃ : log ((M+d).descFactorial d) ≤ d * log (M+d : ℕ) := by
    rw [← log_pow]
    exact log_le_log (by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : d ≤ M+d))
      (by exact_mod_cast Nat.descFactorial_le_pow (M+d) d)
  have hpos : (0:ℝ) < (M-j : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have h₄ : (d:ℝ) * log (M-j : ℕ) ≤ log ((M-j+d).descFactorial d) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast (Nat.pow_le_pow_left (show M-j ≤ M-j+d+1-d by omega) d).trans
      (Nat.pow_sub_le_descFactorial (M-j+d) d)
  have h₅ : log (M-j+d : ℕ) - log (M-j : ℕ) ≤ d / ((M-j : ℕ):ℝ) := by
    rw [Nat.cast_add, ← log_div (by positivity) hpos.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div,div_self hpos.ne']
    linarith
  linarith only [h,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg d),href]

omit [Fintype Ω] [DecidableEq α] in
theorem low_prefix {f g L : ℕ → ℝ} {c B ξ θ : ℝ}
    (hJ : 0 < J) (hJM : J < M) (hξ : 0 ≤ ξ)
    (hfg : ∀ j ≤ J, f j ≤ g j + d*ξ)
    (hg : ∀ j < M, J ≤ j → g J ≤ g j)
    (hL : ∀ j < J, (1-θ)*L j ≤ (M-j : ℝ)*(f (j+1)-f j)+d*ξ)
    (h0 : g J - g 0 ≤ d*c)
    (htotal : (∑ j ∈ range M, g j) - M*f 0 ≤ d*B) :
    ∃ j < J, J * ((1-θ)*L j) ≤ d*(B+c+2*M*ξ) := by
  have h := prefix_estimate (N := M) hJM.le hfg hg
  have hl := sum_le_sum (s := range J) fun j hj => hL j (mem_range.mp hj)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hl
  by_contra! hf
  have hv := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne')
    fun j hj => hf j (mem_range.mp hj)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hv
  have hu := lt_of_mul_lt_mul_left hv (by positivity)
  linarith only [h,hl,h0,htotal,hu,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJM.le : (J:ℝ) ≤ M)
      (show 0 ≤ (d:ℝ)*ξ by positivity)]


def entryH (W : Ω → Fin d → α) (j : Fin M) :=
  (p.shuffle M).H (entry hY j) (fun z => (prefixData hY C j.val z,W z.1))

set_option maxHeartbeats 800000 in
/-- There is a single reveal length with the desired expected loss, so
we do not have to carry a mixture of prefix lengths into the next stage. -/
theorem prefix_bound (V : A → Finset α) (safe : A → (Fin d → α) → Finset α)
    (hS : ∀ i, (S i).card = M+d) (hy : ∀ i, Y i = S i \ univ.image (W i))
    (hw : ∀ i a, W i a ∈ S i) (hsafe : ∀ i, Y i ⊆ safe (C i) (W i))
    {ξ ρ θ K scale t B : ℝ}
    (hV : ∀ i, S i ⊆ V (C i)) (hK : ∀ i, ((V (C i)).card:ℝ) ≤ K)
    (hJ : 0 < J) (hJM : J < M) (hξ : 0 ≤ ξ)
    (hs : 0 < scale) (ht : 0 < t) (ht' : 2*t ≤ 1)
    (href : d * log (M+d : ℕ) - p.H W (fun i => (C i,S i)) ≤ d*ρ)
    (hpar : ∀ j ≤ J, ρ + d / ((M-j : ℕ):ℝ) + charge (M-j) d K scale t ≤ t*ξ ∧
      ρ + d / ((M-j : ℕ):ℝ) ≤ ξ ∧ d * (exp 1 - 1) / ((M : ℝ) + d - j) ≤ θ)
    (hbudget : M * p.H W C - d * (∑ j, p.entryH hY C W j) ≤ d * B) :
    ∃ j < J, J*((1-θ)*p.prefixLoss hY C W S safe j) ≤ d*(B+log K+2*M*ξ) := by
  let q := p.shuffle M
  let X := fun z : Shuffled Ω M => W z.1
  let f := fun j => - q.H X (prefixData hY C j)
  let g := fun j => if h : j < M then -((d:ℝ) * p.entryH hY C W ⟨j,h⟩) else 0
  have h0 : 0 < M := by omega
  apply low_prefix (f := f) (g := g) hJ hJM hξ
  · intro j hj
    have hj' := hj.trans_lt hJM
    have hE := p.reveal_cost hY C W S hS hy href j hj'
    rw [p.H_prefixR hY C W S hy] at hE
    have hh := q.block_comparison X (prefixData hY C j) (prefixR hY S j)
      (fun z => Y z.1 \ ((order hY z).take j).toFinset)
      (fun z => V z.1) (entry hY ⟨j,hj'⟩) hs ht ht' (Nat.sub_pos_of_lt hj')
      (fun z => hV _ (show entry hY ⟨j,hj'⟩ z ∈ S z.1 from
        (show Y z.1 ⊆ S z.1 by rw [hy]; exact sdiff_subset) (entry_mem hY _ z)))
      (fun z => hK z.1) (prefixR_block hY W S hy hw j)
      (prefixR_card hY W S hS hy j hj'.le)
      (fun z => by rw [prefixR_tail hY W S hy]; exact sdiff_subset)
      (fun z => by rw [card_sdiff_of_subset (prefix_subset hY j z), hY,
        List.toFinset_card_of_nodup (order_nodup hY z).take, List.length_take,
        order_length, min_eq_left hj'.le])
      (p.prefix_uniform hY C W j hj')
    simp only [f,g,dite_eq_left hj',entryH,q,X] at *
    apply le_of_mul_le_mul_left _ ht
    linarith only [hh,hE,mul_le_mul_of_nonneg_left (hpar j hj).1 (Nat.cast_nonneg d)]
  · intro j hj hj'
    simp only [g,dite_eq_left hJM,dite_eq_left hj,neg_le_neg_iff,entryH]
    exact mul_le_mul_of_nonneg_left
      (p.H_entries_antitone hY C W (show (⟨J,hJM⟩ : Fin M) ≤ ⟨j,hj⟩ from hj'))
      (Nat.cast_nonneg d)

  · intro j hj
    have hj' := hj.trans hJM
    have hl := p.prefix_loss hY C W S safe hS hy hw hsafe j hj'
    have hE := p.reveal_cost hY C W S hS hy href j hj'
    rw [Nat.cast_add,Nat.cast_sub hj'.le, show (M:ℝ)-j+d=M+d-j by ring] at hE
    have hnn : 0 ≤ p.prefixLoss hY C W S safe j := by
      unfold prefixLoss avg
      exact sum_nonneg fun v _ => mul_nonneg ((p.prefixPair hY C j).pos v).le (by positivity)
    simp only [f,q,X]
    have hm := (hpar j hj.le).2.1
    rw [Nat.cast_sub hj'.le] at hm
    linarith only [hl,hE,mul_le_mul_of_nonneg_right (hpar j hj.le).2.2 hnn,
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)]
  · let j : Fin M := ⟨0,h0⟩
    have ha := q.H_code (entry hY j) (fun z => (prefixData hY C 0 z,W z.1))
      (fun c => V c.1.1) (fun z => hV z.1
        ((show Y z.1 ⊆ S z.1 by rw [hy]; exact sdiff_subset) (entry_mem hY _ z)))
    have hv (z : Shuffled Ω M) : (0:ℝ) < (V (C z.1)).card := by
      have hn := (show (Y z.1).Nonempty from ⟨_,entry_mem hY j z⟩).mono
        ((show Y z.1 ⊆ S z.1 by rw [hy]; exact sdiff_subset).trans (hV z.1))
      exact_mod_cast card_pos.mpr hn
    have hb := ha.trans (q.avg_mono (g := fun _ => log K) fun z =>
      log_le_log (hv z) (hK z.1))
    rw [avg_const] at hb
    have hc := q.H_nonneg (entry hY ⟨J,hJM⟩) (fun z => (prefixData hY C J z,W z.1))
    simp only [g,dite_eq_left hJM,dite_eq_left h0,entryH, q, j] at hb hc ⊢
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d),
      mul_nonneg (Nat.cast_nonneg d) hc]
  · have hf : f 0 = -p.H W C := by
      unfold f q X
      congr 1
      rw [← p.H_shuffle M W C]
      apply H_congr _ _ (fun _ _ _ => Iff.rfl)
      simp [prefixData]
    rw [hf,← Fin.sum_univ_eq_sum_range]
    simp only [g,dite_eq_left (Fin.isLt _),sum_neg_distrib,← mul_sum]
    linarith only [hbudget]
end
end AMQ.Law
