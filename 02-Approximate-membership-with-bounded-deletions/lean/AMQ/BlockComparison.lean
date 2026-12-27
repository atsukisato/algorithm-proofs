module

public import AMQ.Tilt
public import AMQ.Slots
public import AMQ.TailLoss

@[expose] public section

namespace AMQ.Law
noncomputable section

open Finset Real
open scoped Classical
variable {Ω α A : Type} [Fintype Ω] [DecidableEq α] {m d : ℕ} (p : Law Ω)

def charge (m d : ℕ) (K scale t : ℝ) :=
  (d + 17*t^2*((m+d : ℕ)+scale))/m + t*(K/scale)

/-- The conditional reference population may include all the preceding
deletion letters. Keeping them in the population costs only the difference
between sampling with replacement and without replacement. -/
theorem block_comparison (W : Ω → Fin d → α) (Z : Ω → A) (R U : Ω → Finset α)
    (V : A → Finset α) (y : Ω → α) {t K scale : ℝ}
    (hs : 0 < scale) (ht : 0 < t) (ht' : 2*t ≤ 1) (hm : 0 < m)
    (hv : ∀ i, y i ∈ V (Z i)) (hK : ∀ i, ((V (Z i)).card : ℝ) ≤ K)
    (hx : ∀ i a, W i a ∈ R i) (hr : ∀ i, (R i).card = m+d)
    (hu : ∀ i, U i ⊆ R i) (hm' : ∀ i, (U i).card = m)
    (hy : p.TailUniform Z W U y m) :
    t * (d * p.H y (fun i => (Z i,W i)) - p.H W Z) ≤
      d * log (m+d : ℕ) - p.H W (fun i => (Z i,R i)) + d * charge m d K scale t := by
  have step (a : Fin d) :
      t * (p.H y (fun i => (Z i,W i)) -
        p.H (fun i => W i a) (fun i => (Z i,pref W a.val i))) ≤
      log (m+d : ℕ) -
        p.H (fun i => W i a) (fun i => ((Z i,R i),pref W a.val i)) +
          charge m d K scale t := by
    let X := fun i => W i a
    let C := fun i => (Z i,pref W a.val i)
    let D := fun i => ((Z i,R i),pref W a.val i)
    have hc : p.H y (fun i => (Z i,W i)) ≤ p.H y C := by
      apply p.H_refine
      intro i j h
      rw [Prod.mk.injEq] at h
      simp only [C,pref,h.1,h.2]

    have hd (i) : (R i \ U i).card ≤ d := by
      rw [card_sdiff_of_subset (hu i),hr,hm']
      omega
    have he := p.letter X C scale y D (fun p => (p.1.1,p.2))
      (fun z => V z.1) (fun z => z.1.2) U hs ht ht' hm (fun i => rfl)
      hv hK (fun i => hx i a) hr hu hm' hd
      (fun f => hy (fun z w _ x => f (z,(List.ofFn w).take a.val) x))
    change t * (_ - p.H X C) ≤ _ - p.H X D + _
    unfold charge
    linarith only [he, mul_le_mul_of_nonneg_left hc ht.le]
  have total := sum_le_sum (s := univ) (fun a _ => step a)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at total
  rw [p.H_slots W Z, p.H_slots W (fun i => (Z i,R i))]
  exact total
end
end AMQ.Law
