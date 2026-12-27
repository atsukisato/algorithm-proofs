module

public import AMQ.Reveal
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Entropy budget for a shuffled tail

Charge the machine state, the inserted blocks, the future labels, the
extra record, and the first block, in that order. The joint entropy of
the two groups of deletion labels cancels the loss from shortening the
uniform ordering of the old set.
-/

namespace AMQ.Law

open Real Finset
open scoped Classical

noncomputable section

variable {Ω α β τ : Type} [Fintype Ω] (p : Law Ω)

section Codes

variable {X₀ C₀ D₀ B₀ : Type}

/-- Pay for revealing B and retain any information D recoverable from
the pair (C,B). -/
private theorem expose (X : Ω → X₀) (C : Ω → C₀) (B : Ω → B₀) (D : Ω → D₀)
    (h : ∀ x y, C x = C y → B x = B y → D x = D y) :
    p.H X C ≤ p.H B C + p.H X D := by
  have he := p.H_swap X B C
  rw [chain,chain] at he
  have hr : p.H X (fun x => (C x,B x)) ≤ p.H X D := by
    refine p.H_refine X ?_
    intro x y hxy
    exact h x y (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2
  linarith only [he, hr, p.H_nonneg B (fun x => (C x,X x))]

private theorem vector_cost {l K : ℕ} (X : Ω → Fin l → α) (C : Ω → C₀)
    (A : C₀ → Finset α) (ha : ∀ x j, X x j ∈ A (C x))
    (hK : ∀ x, (A (C x)).card ≤ K) :
    p.H X C ≤ l * log K := by
  have h := p.H_le_const X C (fun c => Fintype.piFinset (fun _ : Fin l => A c))
    (K := K^l) (fun x => Fintype.mem_piFinset.mpr (ha x))
    (fun x => by rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left (hK x) _)
  rwa [Nat.cast_pow, Real.log_pow] at h

private theorem block_count {k i d K v : ℕ} (A V : Finset α) (hi : i ≤ k)
    (hK : A.card ≤ K) (hv : V.card = v) :
    (Fintype.piFinset (fun j : Fin k => Fintype.piFinset (fun _ : Fin d =>
      if j.val < i then A else V))).card ≤ K^(i*d) * v^((k-i)*d) := by
  let f (j : ℕ) := (if j < i then A else V).card ^ d
  rw [Fintype.card_piFinset]
  simp only [Fintype.card_piFinset_const]
  rw [Fin.prod_univ_eq_prod_range f k, show k = i + (k-i) by omega,
    prod_range_add, Nat.add_sub_cancel_left]
  have hh : ∏ j ∈ range i, f j = ∏ _j ∈ range i, A.card ^ d := by
    refine prod_congr rfl fun j hj => ?_
    simp only [f, mem_range.mp hj, ↓reduceIte]
  rw [hh]
  simp only [f, not_lt.mpr (Nat.le_add_right i _), ↓reduceIte, hv, prod_const, card_range]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm d i,Nat.mul_comm d (k-i)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)

private theorem blocks_cost {k i d K v : ℕ} (Z : Ω → Fin k → Fin d → α)
    (C : Ω → C₀) (A : C₀ → Finset α) (V : Finset α)
    (hi : i ≤ k) (hv : V.card = v) (hv0 : 0 < v) (hK0 : 0 < K)
    (hK : ∀ x, (A (C x)).card ≤ K)
    (ha : ∀ x (j : Fin k), j.val < i → ∀ a, Z x j a ∈ A (C x))
    (hall : ∀ x j a, Z x j a ∈ V) :
    p.H Z C ≤ i * (d : ℝ) * log K + ((k : ℝ)-i) * d * log v := by
  let L := fun c => Fintype.piFinset (fun j : Fin k => Fintype.piFinset
    (fun _ : Fin d => if j.val < i then A c else V))
  have hmem (x) : Z x ∈ L (C x) := by
    refine Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mpr fun a => ?_
    split
    · exact ha x j ‹_› a
    · exact hall x j a
  have h := p.H_le_const Z C L hmem (fun x => block_count _ V hi (hK x) hv)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow, Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi] at h
  exact h

end Codes


variable [DecidableEq α] {m k d q : ℕ}

/-- Stage data. U reserves the future labels, W is the first block, and
Y is the part of S left to shuffle. Neither the tape nor the extra record
needs a finite ambient type. -/
structure EntropyBudget (T : Ω → τ) (F : Ω → Fin (2^m))
    (Z : Ω → Fin k → Fin d → α) (U : Ω → Fin q → α) (W : Ω → Fin d → α)
    (E : Ω → β) (S Y : Ω → Finset α) (A : τ → Fin (2^m) → Finset α) (V : Finset α)
    (N M i v K : ℕ) (c r : ℝ) : Prop where
  sizes : M + q + d = N
  stage : i ≤ k
  positive : 0 < v
  inhabited : 0 < K
  universeSize : V.card = v
  alphabet : ∀ x, (A (T x) (F x)).card ≤ K
  accepted : ∀ x, S x ⊆ A (T x) (F x)
  inserted : ∀ x (j : Fin k), j.val < i → ∀ a, Z x j a ∈ A (T x) (F x)
  allLabels : ∀ x j a, Z x j a ∈ V
  future : ∀ x a, U x a ∈ S x
  first : ∀ x a, W x a ∈ S x
  residual : ∀ x, Y x = S x \ (univ.image (U x) ∪ univ.image (W x))
  tailSize : ∀ x, (Y x).card = M
  source : ((N : ℝ) + k * (d : ℝ)) * log v - log N.factorial - r ≤
    p.H (fun x => (S x,Z x)) T
  extra : p.H E (fun x => (T x,F x,Z x,U x)) ≤ c

namespace EntropyBudget

variable {p} {T : Ω → τ} {F : Ω → Fin (2^m)}
  {Z : Ω → Fin k → Fin d → α} {U : Ω → Fin q → α} {W : Ω → Fin d → α}
  {E : Ω → β} {S Y : Ω → Finset α} {A : τ → Fin (2^m) → Finset α} {V : Finset α}
  {N M i v K : ℕ} {c r : ℝ} (B : p.EntropyBudget T F Z U W E S Y A V N M i v K c r)

include B

private theorem reconstruct (x : Ω) :
    S x = Y x ∪ (univ.image (U x) ∪ univ.image (W x)) := by
  rw [B.residual]
  symm
  apply sdiff_union_of_subset
  apply union_subset
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact B.future x j
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact B.first x j

/-- Lower bound with an arbitrary conditional entropy guarantee L for the
joint labels. All size charges are in nats. -/
theorem entropy {L : ℝ} (hL : L ≤ p.H (fun x => (U x,W x))
    (fun x => (T x,F x,Z x,S x))) :
    ((N : ℝ) + i * (d : ℝ)) * log v - log N.factorial + log M.factorial
       - m * log 2 - ((q : ℝ) + d + i * (d : ℝ)) * log K - c - r + L ≤
    log M.factorial + p.H Y (fun x => ((T x,F x,Z x,U x,E x),W x)) := by
  let C₁ := fun x => (T x,F x)
  let C₂ := fun x => (T x,F x,Z x)
  let C₃ := fun x => (T x,F x,Z x,U x)
  let C₄ := fun x => (T x,F x,Z x,U x,E x)
  let C₅ := fun x => (C₄ x,W x)
  let X := fun x => (S x,Z x)
  let D := fun x => (U x,W x)
  let I := fun x => (X x,D x)
  have hs : p.H X T ≤ p.H F T + p.H X C₁ :=
    p.expose X T F C₁ (fun _ _ h e => Prod.ext h e)
  have hf : p.H F T ≤ m * log 2 := by
    have h := p.H_le_const F T (fun _ => univ) (K := 2^m)
      (fun _ => mem_univ _) (fun _ => by simp)
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hjoint : p.H X C₁ + L ≤ p.H I C₁ := by
    unfold I
    rw [p.chain X D C₁]
    refine add_le_add_right (hL.trans_eq ?_) _
    refine p.H_congr ?_ (fun _ _ _ => Iff.rfl)
    intro x y
    simp only [X,C₁,Prod.mk.injEq]
    tauto
  have hz : p.H Z C₁ ≤ i * (d : ℝ) * log K + ((k : ℝ)-i) * d * log v :=
    p.blocks_cost Z C₁ (fun z => A z.1 z.2) V B.stage B.universeSize B.positive
      B.inhabited B.alphabet B.inserted B.allLabels
  have hu : p.H U C₂ ≤ q * log K :=
    p.vector_cost U C₂ (fun z => A z.1 z.2.1)
      (fun x a => B.accepted x (B.future x a)) B.alphabet
  have hw : p.H W C₄ ≤ d * log K :=
    p.vector_cost W C₄ (fun z => A z.1 z.2.1)
      (fun x a => B.accepted x (B.first x a)) B.alphabet
  have h₁ := p.expose I C₁ Z C₂ (by simp only [C₁,C₂,Prod.mk.injEq]; tauto)
  have h₂ := p.expose I C₂ U C₃ (by simp only [C₂,C₃,Prod.mk.injEq]; tauto)
  have h₃ := p.expose I C₃ E C₄ (by simp only [C₃,C₄,Prod.mk.injEq]; tauto)
  have h₄ := p.expose I C₄ W C₅ (fun _ _ h e => Prod.ext h e)
  have h₅ : p.H I C₅ ≤ p.H Y C₅ := by
    have he : p.H I (fun x => (C₅ x,Y x)) = 0 := by
      refine p.H_zero ?_
      intro x y h
      simp only [C₅,C₄,I,X,D,Prod.mk.injEq] at h ⊢
      rw [B.reconstruct x, B.reconstruct y, h.2, h.1.1.2.2.2.1, h.1.2, h.1.1.2.2.1]
      exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
    have hx := p.expose I C₅ Y (fun x => (C₅ x,Y x)) (fun _ _ h e => Prod.ext h e)
    simpa only [he, add_zero] using hx
  have hsrc : ((N : ℝ) + k * (d : ℝ)) * log v - log N.factorial - r ≤ p.H X T := B.source
  have he : p.H E C₃ ≤ c := B.extra
  change _ ≤ log M.factorial + p.H Y C₅
  linarith only [hsrc,he,hs,hf,hjoint,hz,hu,hw,h₁,h₂,h₃,h₄,h₅]


/-- Keeping the information in both U and W cancels all factorial
terms. In particular the error is independent of log N per removed key. -/
theorem sharp {ε r₂ : ℝ} (he : 0 < ε)
    (hL : log (N.descFactorial (q+d)) - r₂ ≤ p.H (fun x => (U x,W x))
      (fun x => (T x,F x,Z x,S x))) :
    M * log (ε * v) - (m * log 2 - ((N : ℝ) + i * (d : ℝ)) * log (1/ε))
      - (((q : ℝ) + d + i * (d : ℝ)) * log (K / (ε * v)) + c + r + r₂) ≤
    log M.factorial + p.H Y (fun x => ((T x,F x,Z x,U x,E x),W x)) := by
  have hn := B.sizes
  have hq : q+d ≤ N := by omega
  have hv : (0 : ℝ) < v := by exact_mod_cast B.positive
  have hk : (0 : ℝ) < K := by exact_mod_cast B.inhabited
  have hf : log M.factorial + log (N.descFactorial (q+d)) = log N.factorial := by
    have h₁ : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
    have h₂ : (0 : ℝ) < N.descFactorial (q+d) := by exact_mod_cast Nat.descFactorial_pos.mpr hq
    rw [← Real.log_mul h₁.ne' h₂.ne', ← Nat.cast_mul]
    have hfact := Nat.factorial_mul_descFactorial hq
    rw [show N-(q+d) = M by omega] at hfact
    rw [hfact]
  have hN : (N : ℝ) = (M : ℝ) + q + d := by exact_mod_cast hn.symm
  have h := B.entropy hL
  rw [Real.log_div one_ne_zero he.ne', Real.log_one,
    Real.log_div hk.ne' (mul_pos he hv).ne', Real.log_mul he.ne' hv.ne']
  rw [hN] at h ⊢
  linarith only [h,hf]


/-- The same budget expressed as a sum of conditional entropies along
the random order. The context omits W until the next-label test. -/
theorem tail {ε r₂ : ℝ} (he : 0 < ε)
    (hL : log (N.descFactorial (q+d)) - r₂ ≤ p.H (fun x => (U x,W x))
      (fun x => (T x,F x,Z x,S x))) :
    let C := fun x => (T x,F x,Z x,U x,E x)
    M * log (ε * v) - (m * log 2 - ((N : ℝ) + i * (d : ℝ)) * log (1/ε))
      - (((q : ℝ) + d + i * (d : ℝ)) * log (K / (ε * v)) + c + r + r₂) ≤
    ∑ j : Fin M, (p.shuffle M).H (entry B.tailSize j)
      (fun z => (prefixData B.tailSize C j.val z,W z.1)) := by
  intro C
  let R := fun x => Y x ∪ univ.image (W x)
  have hy (x : Ω) : Y x = R x \ univ.image (W x) := by
    ext a
    simp only [R, B.residual, mem_sdiff, mem_union]
    tauto
  have hw (x : Ω) (a : Fin d) : W x a ∈ R x :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hr : p.H R (fun x => (C x,W x)) = p.H Y (fun x => (C x,W x)) := by
    refine p.H_congr (fun _ _ => Iff.rfl) ?_
    intro x y h
    have ew := (Prod.mk.inj h).2
    constructor
    · intro hh
      rw [hy x,hy y,hh,ew]
    · intro hh
      simp only [R,hh,ew]
  rw [p.H_entries_sum B.tailSize C W R hy hw, p.H_swap R W C,
    p.chain W R C, add_sub_cancel_left, hr, add_comm _ (log M.factorial)]
  exact B.sharp he hL

end EntropyBudget
end
end AMQ.Law
