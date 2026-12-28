module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Sampling without replacement

All probabilities here are ratios of natural numbers. We count finite sets of
permutations directly, including products of independent uniform permutations.
-/

@[expose] public section
namespace HalfSelection

open Finset

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Permutations that send all the prescribed inputs into the target. -/
def confined (A B : Finset α) : Finset (Equiv.Perm α) :=
  univ.filter fun σ => ∀ a ∈ A, σ a ∈ B

@[simp] theorem mem_confined {A B : Finset α} {σ : Equiv.Perm α} :
    σ ∈ confined A B ↔ ∀ a ∈ A, σ a ∈ B := by simp [confined]

/-- Count restrictions to the prescribed inputs. For a fixed restriction, taking
the quotient with any one extension leaves a permutation supported off `A`. -/
theorem card_confined (A B : Finset α) :
    (confined A B).card ≤
      (Fintype.card α - A.card).factorial * B.card.descFactorial A.card := by
  classical
  let res : ↥(confined A B) → (↥A ↪ ↥B) := fun σ =>
    ⟨fun x => ⟨σ.val x, mem_confined.mp σ.property _ x.property⟩,
      fun _ _ h => Subtype.ext (σ.val.injective (congrArg Subtype.val h))⟩
  have hc : (univ : Finset (↥A ↪ ↥B)).card = B.card.descFactorial A.card := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  rw [← hc, ← card_compl, ← card_perms_of_finset, ← Fintype.card_coe (confined A B),
      ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := res) (fun _ _ => mem_univ _) _ ?_
  intro b _
  let S := univ.filter fun σ => res σ = b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h | ⟨τ, hτ⟩
  · simp [h]
  have ht : res τ = b := (mem_filter.mp hτ).2
  refine card_le_card_of_injOn (fun σ => σ.val.trans τ.val.symm) ?_ ?_
  · intro σ hσ
    have he : res σ = res τ := (mem_filter.mp hσ).2.trans ht.symm
    refine mem_perms_of_finset_iff.mpr ?_
    intro a ha
    refine mem_compl.mpr fun h => ha ?_
    have hx : σ.val a = τ.val a :=
      congrArg Subtype.val (DFunLike.congr_fun he ⟨a, h⟩)
    change τ.val.symm (σ.val a) = a
    rw [hx, τ.val.symm_apply_apply]
  · intro σ _ ρ _ he
    exact Subtype.ext (Equiv.ext fun a => τ.val.symm.injective (Equiv.congr_fun he a))

/-- Compare corresponding factors of the two falling factorials. -/
private theorem descFactorial_bound {b m k : ℕ} (hb : b ≤ m) (hk : k ≤ m) :
    (b.descFactorial k : ℚ) ≤ (m.descFactorial k : ℚ) * (b / (m : ℚ)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm : 0 < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have ht : ((b - k : ℕ) : ℚ) ≤ ((m - k : ℕ) : ℚ) * ((b : ℚ) / m) := by
      rw [← mul_div_assoc, le_div_iff₀ hm]
      exact_mod_cast (show (b - k) * m ≤ (m - k) * b by
        by_cases h : k ≤ b
        · rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm b m]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hb) _
        · simp [Nat.sub_eq_zero_of_le (le_of_not_ge h)])
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
      pow_succ]
    exact (mul_le_mul ht (ih (by omega)) (by positivity) (by positivity)).trans_eq
      (by ring)

/-- Without-replacement bound in counting form, valid even for an empty universe. -/
theorem confined_bound (A B : Finset α) :
    ((confined A B).card : ℚ) ≤ (Fintype.card (Equiv.Perm α) : ℚ) *
      (B.card / (Fintype.card α : ℚ)) ^ A.card := by
  rw [Fintype.card_perm, ← Nat.factorial_mul_descFactorial A.card_le_univ,
      Nat.cast_mul, mul_assoc]
  refine le_trans (Nat.cast_le.mpr (card_confined A B)) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (descFactorial_bound B.card_le_univ A.card_le_univ)
    (by positivity)

/-- A finite union bound stated using rational upper bounds for individual events. -/
theorem exists_avoid {Ω : Type*} [Fintype Ω] [Nonempty Ω] (s : Finset ι)
    (E : ι → Finset Ω) (p : ι → ℚ)
    (hp : ∀ i ∈ s, ((E i).card : ℚ) ≤ Fintype.card Ω * p i)
    (h : ∑ i ∈ s, p i < 1) : ∃ ω, ∀ i ∈ s, ω ∉ E i := by
  classical
  have hsmall : ((s.biUnion E).card : ℚ) < Fintype.card Ω := calc
    _ ≤ ((∑ i ∈ s, (E i).card : ℕ) : ℚ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ i ∈ s, (Fintype.card Ω : ℚ) * p i := by
      rw [Nat.cast_sum]
      exact sum_le_sum hp
    _ = (Fintype.card Ω : ℚ) * ∑ i ∈ s, p i := (mul_sum ..).symm
    _ < _ := mul_lt_of_lt_one_right (by exact_mod_cast Fintype.card_pos) h
  by_contra! hfail
  have hall : s.biUnion E = univ := eq_univ_of_forall fun ω =>
    mem_biUnion.mpr (hfail ω)
  rw [hall, card_univ] at hsmall
  exact (lt_irrefl _ hsmall)

/-- One permutation works for all pairs in the family. -/
theorem exists_perm_avoid (s : Finset ι) (A B : ι → Finset α)
    (h : ∑ i ∈ s, ((B i).card / (Fintype.card α : ℚ)) ^ (A i).card < 1) :
    ∃ σ : Equiv.Perm α, ∀ i ∈ s, ∃ a ∈ A i, σ a ∉ B i := by
  obtain ⟨σ, hσ⟩ := exists_avoid s (fun i => confined (A i) (B i)) _
      (fun i _ => confined_bound (A i) (B i)) h
  exact ⟨σ, fun i hi => by simpa using hσ i hi⟩

/-- Taking a product of `k` independent permutations raises the bound to the
`k`th power. There is an escaping coordinate for every pair, possibly different
for each pair. -/
theorem exists_perms_avoid (k : ℕ) (s : Finset ι) (A B : ι → Finset α)
    (h : ∑ i ∈ s, ((B i).card / (Fintype.card α : ℚ)) ^ ((A i).card * k) < 1) :
    ∃ σ : Fin k → Equiv.Perm α, ∀ i ∈ s, ∃ j, ∃ a ∈ A i, σ j a ∉ B i := by
  classical
  let E (i : ι) := univ.filter fun σ : Fin k → Equiv.Perm α =>
    ∀ j, σ j ∈ confined (A i) (B i)
  let p (i : ι) := ((B i).card / (Fintype.card α : ℚ)) ^ ((A i).card * k)
  have hcount (i : ι) : (E i).card ≤ (confined (A i) (B i)).card ^ k := by
    let f : ↥(E i) → (Fin k → ↥(confined (A i) (B i))) :=
      fun σ j => ⟨σ.val j, (mem_filter.mp σ.property).2 j⟩
    have hf : Function.Injective f := fun _ _ he =>
      Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  have hp (i : ι) (_ : i ∈ s) :
      ((E i).card : ℚ) ≤ Fintype.card (Fin k → Equiv.Perm α) * p i := by
    refine le_trans (Nat.cast_le.mpr (hcount i)) ?_
    unfold p
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, pow_mul,
      ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (confined_bound (A i) (B i)) k
  obtain ⟨σ, hσ⟩ := exists_avoid s E p hp h
  exact ⟨σ, fun i hi => by simpa [E] using hσ i hi⟩

section Shuffle

variable {P D R B v u q : ℕ}

/-- A set of blocks and one witness in each of them. The block index is
retained when taking the union, so distinct blocks contribute distinct wires. -/
private abbrev Pattern (R B : ℕ) :=
  Σ U : Finset (Fin R), (i : Fin R) → i ∈ U → Finset (Fin B)

private def patterns (R u : ℕ) (cert : Finset (Finset (Fin B))) :
    Finset (Pattern R B) :=
  (univ.powersetCard u).sigma fun U => U.pi fun _ => cert

private theorem card_patterns (R u : ℕ) (cert : Finset (Finset (Fin B))) :
    (patterns R u cert).card = R.choose u * cert.card ^ u := by
  unfold patterns
  rw [card_sigma]
  refine (sum_congr rfl (g := fun _ => cert.card ^ u) ?_).trans ?_
  · intro U hU
    rw [card_pi, prod_const, (mem_powersetCard.mp hU).2]
  · simp [card_powersetCard]

private def wires (e : Fin R × Fin B ↪ Fin P × Fin D) (t : Pattern R B) :
    Finset (Fin P × Fin D) :=
  let index : (Σ _ : ↥t.1, Fin B) ↪ Fin P × Fin D :=
    ⟨fun p => e (p.1.val, p.2), by
      rintro ⟨i, a⟩ ⟨j, b⟩ he
      obtain ⟨hij, rfl⟩ := Prod.mk.inj (e.injective he)
      rw [show i = j from Subtype.ext hij]⟩
  (t.1.attach.sigma fun i => t.2 i.val i.property).map index

private theorem card_wires (e : Fin R × Fin B ↪ Fin P × Fin D)
    {cert : Finset (Finset (Fin B))} (hc : ∀ s ∈ cert, s.card = q)
    {t : Pattern R B} (ht : t ∈ patterns R u cert) :
    (wires e t).card = q * u := by
  obtain ⟨hU, hf⟩ := mem_sigma.mp ht
  simp only [wires, card_map, card_sigma]
  rw [sum_congr rfl (g := fun _ => q)
    (fun i _ => hc _ (mem_pi.mp hf i.val i.property))]
  rw [sum_const, card_attach, (mem_powersetCard.mp hU).2, Nat.nsmul_eq_mul, mul_comm]

/-- The fixed-size reshuffling estimate in Lemma 5. If the union bound is less
than one, a single wiring works for every set of at most `v` old bundles.
It is impossible for `u` distinct blocks each to have an entire witness there. -/
theorem exists_shuffle (e : Fin R × Fin B ↪ Fin P × Fin D)
    (cert : Finset (Finset (Fin B))) (hc : ∀ s ∈ cert, s.card = q) (hv : v ≤ P)
    (h : (R.choose u : ℚ) * cert.card ^ u * P.choose v * ((v : ℚ) / P) ^ (q * u) < 1) :
    ∃ σ : Equiv.Perm (Fin P × Fin D), ∀ V : Finset (Fin P), V.card ≤ v →
      ∀ U : Finset (Fin R),
        (∀ i ∈ U, ∃ s ∈ cert, ∀ a ∈ s, (σ (e (i,a))).1 ∈ V) → U.card < u := by
  classical
  let S := patterns R u cert ×ˢ (univ : Finset (Fin P)).powersetCard v
  let X := fun i : Pattern R B × Finset (Fin P) => wires e i.1
  let Y := fun i : Pattern R B × Finset (Fin P) => i.2 ×ˢ (univ : Finset (Fin D))
  have hprob : ∑ i ∈ S, ((Y i).card / (Fintype.card (Fin P × Fin D) : ℚ)) ^
      (X i).card < 1 := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => ((v : ℚ) / P) ^ (q * u)) ?_) ?_
    · intro i hi
      obtain ⟨ht, hV⟩ := mem_product.mp hi
      unfold X Y
      rw [card_wires e hc ht, card_product, (mem_powersetCard.mp hV).2,
        card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_mul]
      apply pow_le_pow_left₀ (by positivity)
      by_cases hD : D = 0
      · simp [hD]
        positivity
      · rw [mul_div_mul_right _ _ (by exact_mod_cast hD)]
    · simpa only [sum_const, nsmul_eq_mul, S, card_product, card_patterns,
        card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow] using h
  obtain ⟨σ, hσ⟩ := exists_perm_avoid S X Y hprob
  refine ⟨σ, fun V hV U hU => ?_⟩
  by_contra! hlarge
  obtain ⟨V', hVV, hV', hcardV⟩ :=
    exists_subsuperset_card_eq (subset_univ V) hV (by simpa)
  obtain ⟨U', hUU, hcardU⟩ := exists_subset_card_eq hlarge
  have hsel (i : Fin R) (hi : i ∈ U') := hU i (hUU hi)
  choose f hf hg using hsel
  let t : Pattern R B := ⟨U', f⟩
  have ht : t ∈ patterns R u cert :=
    mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcardU⟩, mem_pi.mpr hf⟩
  obtain ⟨x, hx, hn⟩ := hσ (t, V') (mem_product.mpr
    ⟨ht, mem_powersetCard.mpr ⟨hV', hcardV⟩⟩)
  obtain ⟨⟨i, a⟩, hia, rfl⟩ := mem_map.mp hx
  exact hn (mem_product.mpr ⟨hVV (hg i.val i.property a (mem_sigma.mp hia).2), mem_univ _⟩)

end Shuffle

section Matching

/-- A set of relative size at least `1/L` is missed in `L` independent draws
with probability at most one half. -/
private theorem miss_bound {L : ℕ} {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h : 1 ≤ L * x) : (1 - x) ^ L ≤ 1 / 2 := by
  have h₁ : (2 : ℚ) ≤ (1 + x) ^ L :=
    le_trans (by linarith) (one_add_mul_le_pow (by linarith) L)
  have h₂ : ((1 + x) * (1 - x)) ^ L ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg x])
  rw [mul_pow] at h₂
  linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg (sub_nonneg.mpr hx') L)]

/-- Failure for a fixed pair has probability at most `8^(-n)`. -/
private theorem pair_bound {n a b L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (ha : n / L < a) (hb : n / L < b) (hbn : b ≤ n) :
    (((n - b : ℕ) : ℚ) / n) ^ (a * (3 * L * L)) ≤ ((1 : ℚ) / 2) ^ (3 * n) := by
  have ha' := (Nat.div_lt_iff_lt_mul hL).mp ha
  have hb' := (Nat.div_lt_iff_lt_mul hL).mp hb
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have hx : (b : ℚ) / n ≤ 1 := by
    rw [div_le_iff₀ hn', one_mul]
    exact_mod_cast hbn
  have hLx : (1 : ℚ) ≤ L * ((b : ℚ) / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn', one_mul, mul_comm]
    exact_mod_cast hb'.le
  have hmiss := miss_bound (by positivity) hx hLx
  have he : (((n - b : ℕ) : ℚ) / n) = 1 - (b : ℚ) / n := by
    rw [Nat.cast_sub hbn, sub_div, div_self hn'.ne']
  rw [he, show a * (3 * L * L) = L * (3 * (a * L)) by ring, pow_mul]
  exact le_trans (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx) L) hmiss _)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left 3 ha'.le))

/-- A fixed number of perfect matchings suffices for all sizes in Lemma 3. Every
pair of large subsets is joined by at least one edge. In fact `3*L*L` layers
work, since at most `4^n` pairs have to be considered. -/
theorem exists_matchings (L : ℕ) (hL : 0 < L) :
    ∃ k : ℕ, ∀ n : ℕ, ∃ σ : Fin k → Equiv.Perm (Fin n),
      ∀ A B : Finset (Fin n), n / L < A.card → n / L < B.card →
        ∃ j a, a ∈ A ∧ σ j a ∈ B := by
  refine ⟨3 * L * L, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨fun _ => Equiv.refl _, fun A B hA => ?_⟩
    have h := A.card_le_univ
    simp at h
    simp [h] at hA
  let S := univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
    n / L < p.1.card ∧ n / L < p.2.card
  have hcard : (S.card : ℚ) ≤ 2 ^ n * 2 ^ n := by
    have he := S.card_le_univ
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin] at he
    exact_mod_cast he
  have hfail : ∑ p ∈ S, ((p.2ᶜ).card / (Fintype.card (Fin n) : ℚ)) ^
      (p.1.card * (3 * L * L)) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => ((1 : ℚ) / 2) ^ (3 * n)) ?_) ?_
    · intro p hp
      obtain ⟨ha, hb⟩ := (mem_filter.mp hp).2
      rw [card_compl, Fintype.card_fin]
      exact pair_bound (Nat.pos_of_ne_zero hn) hL ha hb
        (by simpa using p.2.card_le_univ)
    · rw [sum_const, nsmul_eq_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard (by positivity)) ?_
      rw [pow_mul, ← mul_pow, ← mul_pow]
      exact pow_lt_one₀ (by norm_num) (by norm_num) hn
  obtain ⟨σ, hσ⟩ := exists_perms_avoid (3 * L * L) S Prod.fst (fun p => p.2ᶜ) hfail
  refine ⟨σ, fun A B hA hB => ?_⟩
  obtain ⟨j, a, ha, hb⟩ := hσ (A, B) (mem_filter.mpr ⟨mem_univ _, hA, hB⟩)
  exact ⟨j, a, ha, by simpa using hb⟩

end Matching

end HalfSelection
