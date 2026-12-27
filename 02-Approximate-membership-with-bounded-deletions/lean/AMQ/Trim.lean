module

public import AMQ.Restrict
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Entropy after removing an arbitrary subset

The choice of removed keys can depend on every variable, including
future labels. For the source entropy, specify the omitted keys in the
universe. For the label entropy, the original set is already known, so
only positions inside that set must be specified.
-/

namespace AMQ.Law

open Finset Real
open scoped Classical

variable {Ω α τ β γ : Type} [Fintype Ω] (p : Law Ω)
    {N e K d q v : ℕ}

include p in
theorem sample_exists : Nonempty Ω := by
  by_contra! h
  have ht := p.total
  simp at ht

theorem log_choose_upper {j : ℕ} (hj : j ≤ v) :
    log (v.choose j) ≤ j*log v - log j.factorial := by
  have hf : (0:ℝ) < j.factorial := by positivity
  have hb : (0:ℝ) < v.choose j := by exact_mod_cast Nat.choose_pos hj
  have he : (j.factorial:ℝ) * v.choose j ≤ (v:ℝ)^j := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose v j).symm.le.trans
      (Nat.descFactorial_le_pow v j)
  have hh := log_le_log (mul_pos hf hb) he
  rw [log_mul hf.ne' hb.ne', log_pow] at hh
  linarith

/-- The price of encoding an unordered subset of d keys. -/
theorem H_subset (B : Ω → Finset α) (C : Ω → γ) (A : γ → Finset α)
    (hB : ∀ x, (B x).card = d) (hs : ∀ x, B x ⊆ A (C x))
    (hA : ∀ x, (A (C x)).card ≤ K) : p.H B C ≤ log (K.choose d) := by
  refine p.H_le_const B C (fun c => (A c).powersetCard d)
    (fun x => mem_powersetCard.mpr ⟨hs x,hB x⟩) ?_
  intro x
  rw [card_powersetCard]
  exact Nat.choose_le_choose d (hA x)

variable [DecidableEq α]

omit [Fintype Ω] in
private theorem removed_size (S S' : Ω → Finset α) (he : e ≤ N)
    (hN : ∀ x, (S x).card = N) (hN' : ∀ x, (S' x).card = N-e)
    (hs : ∀ x, S' x ⊆ S x) (x : Ω) : (S x \ S' x).card = e := by
  rw [card_sdiff_of_subset (hs x), hN, hN']
  omega

/-- In the code for the whole input the missing keys are named within V.
The insertion data Z can have any type. -/
theorem trim_source_raw (T : Ω → τ) (Z : Ω → β) (S S' : Ω → Finset α) (V : Finset α)
    (he : e ≤ N) (hN : ∀ x, (S x).card = N) (hN' : ∀ x, (S' x).card = N-e)
    (hs : ∀ x, S' x ⊆ S x) (hv : V.card = v) (hV : ∀ x, S x ⊆ V)
    {z r : ℝ} (h : (N+z)*log v - log N.factorial - r ≤ p.H (fun x => (S x,Z x)) T) :
    (((N-e : ℕ):ℝ)+z)*log v - log (N-e).factorial - r - log (v.choose e) +
      e*log v - log (N.descFactorial e) ≤ p.H (fun x => (S' x,Z x)) T := by
  let X (x : Ω) := (S x,Z x)
  let Y (x : Ω) := (S' x,Z x)
  let E (x : Ω) := S x \ S' x
  have hcost := p.H_subset E (fun x => (T x,Y x)) (fun _ => V)
    (removed_size S S' he hN hN' hs) (fun x => sdiff_subset.trans (hV x)) (fun _ => hv.le)
  have hre : p.H X (fun x => (T x,Y x,E x)) = 0 := by
    apply p.H_zero
    intro x y hxy
    simp only [Prod.mk.injEq, Y, E] at hxy
    have h₁ := sdiff_union_of_subset (hs x)
    rw [hxy.2.2, hxy.2.1.1, sdiff_union_of_subset (hs y)] at h₁
    exact Prod.ext h₁.symm hxy.2.1.2
  have h₁ : p.H X T ≤ p.H Y T + p.H E (fun x => (T x,Y x)) := by
    have ht := p.H_swap X (fun x => (Y x,E x)) T
    rw [p.chain X _ T, p.chain _ X T, p.chain Y E T, hre] at ht
    linarith only [ht, p.H_nonneg (fun x => (Y x,E x)) (fun x => (T x,X x))]
  have hf : (0:ℝ) < N.descFactorial e := by exact_mod_cast Nat.descFactorial_pos.mpr he
  have hh : log N.factorial = log (N-e).factorial + log (N.descFactorial e) := by
    rw [← Nat.factorial_mul_descFactorial he, Nat.cast_mul, log_mul (by positivity) hf.ne']
  rw [Nat.cast_sub he]
  change _ ≤ p.H X T at h
  change _ ≤ p.H Y T
  linarith only [h,h₁,hcost,hh]

/-- The factorials cancel the unordered omission cost down to the log
of a binomial coefficient involving the old set size alone. -/
theorem trim_source (T : Ω → τ) (Z : Ω → β) (S S' : Ω → Finset α) (V : Finset α)
    (he : e ≤ N) (hN : ∀ x, (S x).card = N) (hN' : ∀ x, (S' x).card = N-e)
    (hs : ∀ x, S' x ⊆ S x) (hv : V.card = v) (hV : ∀ x, S x ⊆ V)
    {z r : ℝ} (h : (N+z)*log v - log N.factorial - r ≤ p.H (fun x => (S x,Z x)) T) :
    (((N-e : ℕ):ℝ)+z)*log v - log (N-e).factorial - (r + log (N.choose e)) ≤
      p.H (fun x => (S' x,Z x)) T := by
  obtain ⟨x⟩ := p.sample_exists
  have hvN := card_le_card (hV x)
  rw [hv,hN] at hvN
  have hcost := log_choose_upper (he.trans hvN)
  have hc : (0:ℝ) < N.choose e := by exact_mod_cast Nat.choose_pos he
  have hr := p.trim_source_raw T Z S S' V he hN hN' hs hv hV h
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    log_mul (by positivity) hc.ne'] at hr
  linarith only [hcost,hr]

omit [DecidableEq α] in
/-- If the new conditioning can be computed by revealing B, its cost in
conditional entropy is no larger than the conditional entropy of B. -/
theorem H_change (X : Ω → α) (Y : Ω → τ) (Z : Ω → β) (B : Ω → γ)
    (h : ∀ x y, Y x = Y y → B x = B y → Z x = Z y) :
    p.H X Y - p.H B Y ≤ p.H X Z := by
  have hr : p.H X (fun x => (Y x,B x)) ≤ p.H X Z :=
    p.H_refine X (fun x y hh => h x y (Prod.mk.inj hh).1 (Prod.mk.inj hh).2)
  have hi := (p.I_symm X B Y).le.trans (p.I_le_H B X Y)
  unfold I at hi
  linarith only [hi,hr]

/-- Changing the state and deleting a subset reveals at most the set
of transition labels and the subset of old positions that was lost.
The transition can use an arbitrary state type. -/
theorem trim_labels (T : Ω → τ) (F G : Ω → γ) (Z : Ω → β)
    (S S' B : Ω → Finset α) (A : τ → γ → Finset α) (U : Ω → Fin q → α)
    (he : e ≤ N) (hN : ∀ x, (S x).card = N) (hN' : ∀ x, (S' x).card = N-e)
    (hs : ∀ x, S' x ⊆ S x) (hB : ∀ x, (B x).card = d)
    (hb : ∀ x, B x ⊆ A (T x) (F x)) (hA : ∀ x, (A (T x) (F x)).card ≤ K)
    (hG : ∀ x y, T x = T y → F x = F y → Z x = Z y → B x = B y → G x = G y)
    (hU : ∀ x, Function.Injective (U x)) (hu : ∀ x i, U x i ∈ S' x)
    {r : ℝ} (h : log (N.descFactorial q) - r ≤ p.H U (fun x => (T x,F x,Z x,S x))) :
    log ((N-e).descFactorial q) - r - log (K.choose d) - log (N.choose e) ≤
      p.H U (fun x => (T x,G x,Z x,S' x)) := by
  let C (x : Ω) := (T x,F x,Z x,S x)
  let D (x : Ω) := (T x,G x,Z x,S' x)
  let E (x : Ω) := S x \ S' x
  have hr (x : Ω) : S' x = S x \ E x := by
    ext a
    simp only [E, mem_sdiff]
    specialize hs x
    exact ⟨fun ha => ⟨hs ha, fun h' => h'.2 ha⟩, fun h' => by
      by_contra hnot
      exact h'.2 ⟨h'.1,hnot⟩⟩
  have ht : p.H U C - p.H (fun x => (B x,E x)) C ≤ p.H U D := by
    apply p.H_change
    intro x y hxy hbe
    simp only [C,Prod.mk.injEq] at hxy hbe
    have hg := hG x y hxy.1 hxy.2.1 hxy.2.2.1 hbe.1
    unfold D
    rw [hxy.1,hg,hxy.2.2.1,hr x,hr y,hxy.2.2.2,hbe.2]
  have hcost := p.H_subset B C (fun c => A c.1 c.2.1) hB hb hA
  have hdel := p.H_subset E (fun x => (C x,B x)) (fun c => c.1.2.2.2)
    (removed_size S S' he hN hN' hs) (fun _ => sdiff_subset) (fun x => (hN x).le)
  rw [p.chain B E C] at ht
  obtain ⟨x⟩ := p.sample_exists
  have hq : q ≤ N-e := by
    have hsub : univ.image (U x) ⊆ S' x := image_subset_iff.mpr (fun _ _ => hu x _)
    simpa only [card_image_of_injective _ (hU x),card_univ,Fintype.card_fin,hN']
      using card_le_card hsub
  have hpos : (0:ℝ) < (N-e).descFactorial q := by exact_mod_cast Nat.descFactorial_pos.mpr hq
  have hlog := log_le_log hpos (Nat.cast_le.mpr (Nat.descFactorial_le q (Nat.sub_le N e)))
  change _ ≤ p.H U C at h
  change _ ≤ p.H U D
  linarith only [ht, hcost, hdel, hlog, h]

end AMQ.Law
