module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
Finite covers for the one-time compression of the multiset of fingerprints.
The greedy argument chooses a block covering at least the mean number of
remaining supports. No bound on the preprocessing time is needed.
-/

namespace AMQ
open Finset Real

section Cover

variable {α : Type*} [DecidableEq α] {U : Finset α} {a r : ℕ}

/-- A family of r-subsets of U containing every a-subset in some block. -/
def Covers (U : Finset α) (a r : ℕ) (C : Finset (Finset α)) : Prop :=
  C ⊆ U.powersetCard r ∧ ∀ S ∈ U.powersetCard a, ∃ P ∈ C, S ⊆ P

private theorem greedy_step (ha : a ≤ r) (hr : r ≤ U.card)
    {R : Finset (Finset α)} (hR : R ⊆ U.powersetCard a) :
    ∃ P ∈ U.powersetCard r, ((R.filter (fun S => ¬ S ⊆ P)).card : ℝ) ≤
      R.card * Real.exp (-(r.choose a : ℝ) / U.card.choose a) := by
  let B := U.powersetCard r
  let f := fun (P : Finset α) => (R.filter (· ⊆ P)).card
  have sum : ∑ P ∈ B, f P = R.card * (U.card - a).choose (r - a) := by
    calc
      _ = ∑ P ∈ B, ∑ S ∈ R, if S ⊆ P then (1 : ℕ) else 0 := by simp [f]
      _ = ∑ S ∈ R, (B.filter (S ⊆ ·)).card := by rw [Finset.sum_comm]; simp
      _ = _ := by
        apply sum_const_nat
        intro S hS
        obtain ⟨hSU,hSa⟩ := mem_powersetCard.mp (hR hS)
        rw [card_filter_powersetCard_subset S U r hSU (hSa ▸ ha : S.card ≤ r), hSa]
  obtain ⟨P,hP,hmax⟩ := exists_max_image B f (powersetCard_nonempty.mpr hr)
  have hbound : R.card * (U.card - a).choose (r - a) ≤ U.card.choose r * f P := by
    rw [← sum, ← card_powersetCard]
    simpa only [smul_eq_mul] using sum_le_card_nsmul B f (f P) hmax
  have hcount : R.card * r.choose a ≤ U.card.choose a * f P := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hr)
    calc
      _ = U.card.choose a * (R.card * (U.card - a).choose (r-a)) := by
        rw [← mul_assoc, mul_comm (U.card.choose r), mul_assoc, Nat.choose_mul ha]
        ring
      _ ≤ U.card.choose a * (U.card.choose r * f P) := Nat.mul_le_mul_left _ hbound
      _ = _ := by ring
  have hcast : (R.card : ℝ) * r.choose a ≤ (U.card.choose a : ℝ) * f P := by
    exact_mod_cast hcount
  have hu : (0 : ℝ) < U.card.choose a := by exact_mod_cast Nat.choose_pos (ha.trans hr)
  have hm : (R.card : ℝ) * ((r.choose a : ℝ) / U.card.choose a) ≤ f P := by
    rw [← mul_div_assoc, div_le_iff₀ hu, mul_comm (f P : ℝ)]
    exact hcast
  have hc : (f P : ℝ) + (R.filter (fun S => ¬ S ⊆ P)).card = R.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := R) (· ⊆ P))
  refine ⟨P,hP,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [neg_div]
  linarith

private theorem greedy_prefix (ha : a ≤ r) (hr : r ≤ U.card) (k : ℕ) :
    ∃ C R : Finset (Finset α), C ⊆ U.powersetCard r ∧ C.card ≤ k ∧
      R ⊆ U.powersetCard a ∧
      (∀ S ∈ U.powersetCard a, S ∈ R ∨ ∃ P ∈ C, S ⊆ P) ∧
      (R.card : ℝ) ≤ U.card.choose a * Real.exp (k * (-(r.choose a : ℝ) / U.card.choose a)) := by
  induction k with
  | zero => exact ⟨∅, U.powersetCard a, by simp⟩
  | succ k ih =>
    obtain ⟨C,R,hC,hk,hR,hcov,hsize⟩ := ih
    obtain ⟨P,hP,hrem⟩ := greedy_step ha hr hR
    refine ⟨insert P C, R.filter (fun S => ¬ S ⊆ P), insert_subset hP hC,
      (card_insert_le P C).trans (Nat.succ_le_succ hk), (filter_subset _ _).trans hR, ?_, ?_⟩
    · intro S hS
      rcases hcov S hS with h | ⟨Q,hQ,hSQ⟩
      · by_cases hSP : S ⊆ P
        · exact Or.inr ⟨P,mem_insert_self _ _,hSP⟩
        · exact Or.inl (mem_filter.mpr ⟨h,hSP⟩)
      · exact Or.inr ⟨Q,mem_insert_of_mem hQ,hSQ⟩
    · rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
      exact hrem.trans (mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le)


/-- The number of possible compressed supports is at most the covering
ratio times one plus the logarithm of a block's degree, rounded up. -/
theorem exists_cover (ha : a ≤ r) (hr : r ≤ U.card) :
    ∃ C : Finset (Finset α), Covers U a r C ∧ (C.card : ℝ) ≤
      ((U.card.choose a : ℝ) / r.choose a) * (1 + Real.log (r.choose a)) + 1 := by
  let N : ℝ := U.card.choose a
  let B : ℝ := r.choose a
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.choose_pos (ha.trans hr)
  have hB : 0 < B := by dsimp [B]; exact_mod_cast Nat.choose_pos ha
  have h1 : 1 ≤ B := by dsimp [B]; exact_mod_cast (Nat.choose_pos ha : 1 ≤ r.choose a)
  let k := ⌈N / B * Real.log B⌉₊
  obtain ⟨C,R,hC,hk,hR,hcover,hsize⟩ := greedy_prefix ha hr k
  have hrest : (R.card : ℝ) ≤ N / B := by
    have hb : (k : ℝ) * (-B / N) ≤ -Real.log B := by
      calc
        _ ≤ (N / B * Real.log B) * (-B / N) :=
          mul_le_mul_of_nonpos_right (Nat.le_ceil _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le)
        _ = _ := by field_simp
    calc
      _ ≤ N * Real.exp (k * (-B / N)) := hsize
      _ ≤ N * Real.exp (-Real.log B) := by gcongr
      _ = N / B := by rw [Real.exp_neg, Real.exp_log hB, div_eq_mul_inv]
  have hex : ∀ s : ↥R, ∃ P, s.val ⊆ P ∧ P ⊆ U ∧ P.card = r := by
    intro s
    obtain ⟨hs,hs'⟩ := mem_powersetCard.mp (hR s.property)
    exact exists_subsuperset_card_eq hs (hs' ▸ ha) hr
  choose P hP using hex
  let E := R.attach.image P
  refine ⟨C ∪ E, ⟨union_subset hC ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    exact mem_powersetCard.mpr (hP s).2
  · intro S hS
    rcases hcover S hS with hs | ⟨p,hp,hsp⟩
    · let s : ↥R := ⟨S,hs⟩
      exact ⟨P s, mem_union_right _ (mem_image_of_mem _ (mem_attach _ _)), (hP s).1⟩
    · exact ⟨p,mem_union_left _ hp,hsp⟩
  · have hs : (C ∪ E).card ≤ k + R.card :=
      (card_union_le _ _).trans (Nat.add_le_add hk (card_image_le.trans card_attach.le))
    have hsc : ((C ∪ E).card : ℝ) ≤ k + (R.card : ℝ) := by exact_mod_cast hs
    have hceil : (k : ℝ) < N / B * Real.log B + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (div_nonneg hN.le hB.le) (Real.log_nonneg h1))
    change ((C ∪ E).card : ℝ) ≤ N / B * (1 + Real.log B) + 1
    linarith

end Cover


/-- Estimate one multiset term by a single term of the binomial expansion. -/
theorem weighted_log_choose {N k : ℕ} (hk : k ≤ N) (x : ℝ) :
    Real.log (N.choose k) ≤ k * x + N * Real.exp (-x) := by
  have hpos : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  have hs : Real.exp (-x) ^ k * (N.choose k : ℝ) ≤ (Real.exp (-x) + 1) ^ N := by
    rw [add_pow]
    simpa only [one_pow, mul_one] using
      (single_le_sum (s := range (N+1))
        (f := fun m => Real.exp (-x) ^ m * 1 ^ (N-m) * (N.choose m : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hlog := Real.log_le_log (by positivity) hs
  rw [Real.log_mul (by positivity) hpos.ne', Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  have hx := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-x) + 1 by positivity)
  linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) N)]

private theorem log_choose_ratio {M r a : ℕ} (ha : a ≤ r) (hr : r ≤ M)
    (hM : 0 < M) :
    Real.log ((M.choose a : ℝ) / r.choose a) ≤
      a * Real.log ((M : ℝ) / (r + 1 - a : ℕ)) := by
  have hq : 0 < r + 1 - a := by omega
  have hu : (0 : ℝ) < M.choose a := by exact_mod_cast Nat.choose_pos (ha.trans hr)
  have hl : (0 : ℝ) < r.choose a := by exact_mod_cast Nat.choose_pos ha
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hq' : (0 : ℝ) < (r + 1 - a : ℕ) := by exact_mod_cast hq
  have hL : (↑(r + 1 - a : ℕ) : ℝ)^a ≤ (a.factorial : ℝ) * r.choose a := by
    exact_mod_cast ((Nat.pow_sub_le_descFactorial r a).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose r a))
  have hU : (a.factorial : ℝ) * M.choose a ≤ (M : ℝ)^a := by
    exact_mod_cast ((Nat.descFactorial_eq_factorial_mul_choose M a).symm.le.trans
      (Nat.descFactorial_le_pow M a))
  have hL' := Real.log_le_log (by positivity) hL
  have hU' := Real.log_le_log (by positivity) hU
  rw [Real.log_pow, Real.log_mul hf.ne' hl.ne'] at hL'
  rw [Real.log_pow, Real.log_mul hf.ne' hu.ne'] at hU'
  rw [Real.log_div hu.ne' hl.ne', Real.log_div hm.ne' hq'.ne']
  linarith

/-- A bound on the index of a covering set. The extra logarithm accounts
for the multiplicative loss of the set-cover lemma. -/
theorem exists_cover_log {α : Type*} [DecidableEq α] (U : Finset α) {a r : ℕ}
    (ha : a ≤ r) (hr : r ≤ U.card) (hU : 0 < U.card) :
    ∃ C : Finset (Finset α), Covers U a r C ∧
      Real.log C.card ≤ a * Real.log ((U.card : ℝ) / (r + 1 - a : ℕ)) + Real.log (2 + r) := by
  obtain ⟨C,hC,hsize⟩ := exists_cover ha hr
  let q := (U.card.choose a : ℝ) / r.choose a
  have hl : (0 : ℝ) < r.choose a := by exact_mod_cast Nat.choose_pos ha
  have hq : 1 ≤ q := by
    unfold q; rw [one_le_div hl]
    exact_mod_cast Nat.choose_le_choose a hr
  have hn : 0 < (C.card : ℝ) := by
    obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr (ha.trans hr)
    obtain ⟨P,hP,_⟩ := hC.2 S hS
    exact_mod_cast (Finset.card_pos.mpr ⟨P,hP⟩)
  have hpow : (r.choose a : ℝ) ≤ 2^r := by exact_mod_cast Nat.choose_le_two_pow r a
  have hlog : Real.log (r.choose a) ≤ r := by
    calc
      _ ≤ Real.log ((2 : ℝ)^r) := Real.log_le_log hl hpow
      _ = r * Real.log 2 := Real.log_pow 2 r
      _ ≤ r := by
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) r)
  have hq' : 0 < q := by linarith
  refine ⟨C,hC,?_⟩
  calc
    Real.log C.card ≤ Real.log (q * (2 + r)) := by
      apply Real.log_le_log hn
      apply hsize.trans
      change q * (1 + Real.log (r.choose a)) + 1 ≤ _
      nlinarith [mul_le_mul_of_nonneg_left hlog hq'.le]
    _ = Real.log q + Real.log (2 + r) := Real.log_mul hq'.ne' (by positivity)
    _ ≤ _ := add_le_add_left (log_choose_ratio ha hr hU) _


section Costs

/-- Overhead above the leading terms, in nats per available slot. Here
K is bounded by both n and ℓ, with Dℓ ≤ n. -/
noncomputable def compressionOverhead (n K : ℝ) :=
  9 / K + K * Real.exp (-K) + 2 * Real.log (n + 2) / n +
    (4 * (Real.log K)^2 + 6 * Real.log K) / K

private theorem support_ratio {M n K r a : ℕ} {ℓ : ℝ}
    (hn : 1 ≤ n) (hK : 4 ≤ K)
    (hM : (M : ℝ) ≤ n * (K + 1 : ℝ) * Real.exp ℓ)
    (hpos : 0 < M) (hr : r + n = n*K) (ha : a ≤ n) :
    Real.log ((M : ℝ) / (r + 1 - a : ℕ)) ≤ ℓ + 6 / K := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0 : ℝ) < K := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hr' : (r : ℝ) + n = n * (K : ℝ) := by exact_mod_cast hr
  have ha' : (a : ℝ) ≤ n := by exact_mod_cast ha
  have hmin : n * ((K : ℝ) - 2) ≤ ((r + 1 - a : ℕ) : ℝ) := by
    have hr0 : a ≤ r + 1 := by nlinarith
    rw [Nat.cast_sub hr0, Nat.cast_add, Nat.cast_one]
    linarith
  have hden : 0 < ((r+1-a : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hn0 (by linarith)) hmin
  have hnum : (0 : ℝ) < M := by exact_mod_cast hpos
  have ratio : (K : ℝ) + 1 ≤ (1 + 6 / K) * ((K : ℝ) - 2) := by
    field_simp
    linarith
  have exp0 := Real.exp_pos ℓ
  have ratio' : (M : ℝ) / (r + 1 - a : ℕ) ≤ Real.exp ℓ * (1 + 6 / K) := by
    refine (div_le_iff₀ hden).mpr (hM.trans ?_)
    calc
      _ ≤ n * ((1 + 6 / (K : ℝ)) * (K - 2)) * Real.exp ℓ := by gcongr
      _ = Real.exp ℓ * (1 + 6 / K) * (n * ((K : ℝ)-2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)
  have hlog := Real.log_le_log (div_pos hnum hden) ratio'
  rw [Real.log_mul exp0.ne' (by positivity), Real.log_exp] at hlog
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 6 / (K : ℝ) by positivity)]

private theorem size_large_alphabet {M K n y : ℕ} {ℓ : ℝ}
    (hK : 4 ≤ K) (hℓ : 0 ≤ ℓ)
    (hM : (M : ℝ) ≤ n * (K + 1 : ℝ) * Real.exp ℓ) (hy : y ≤ 2*n) :
    Real.log ((M+y).choose y) ≤ y * (ℓ + 2 * Real.log K) + 2 * n / K := by
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hk : (0 : ℝ) < K := by linarith
  have hy' : (y : ℝ) ≤ 2 * n := by exact_mod_cast hy
  have hey : (y : ℝ) ≤ 2 * n * Real.exp ℓ :=
    hy'.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hℓ))
  have htotal : (M : ℝ) + y ≤ 2 * n * K * Real.exp ℓ := by
    have h' := mul_le_mul_of_nonneg_left (show (K : ℝ) + 3 ≤ 2 * K by linarith)
      (show 0 ≤ n * Real.exp ℓ by positivity)
    linarith
  have he : Real.exp (ℓ + 2 * Real.log K) = Real.exp ℓ * (K : ℝ)^2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hk, sq]
  apply (weighted_log_choose (Nat.le_add_left y M) (ℓ + 2 * Real.log K)).trans
  gcongr
  rw [Nat.cast_add, Real.exp_neg, he, ← div_eq_mul_inv]
  field_simp
  linarith

private theorem size_small_alphabet {r K n D : ℕ} (hK : 4 ≤ K)
    (hr : r + n = n*K) (hD : D ≤ n) :
    Real.log ((r+D).choose D) ≤ D * (2 * Real.log K) + (n : ℝ) / K := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have htotal : ((r+D : ℕ) : ℝ) ≤ (n : ℝ) * K := by exact_mod_cast (show r+D ≤ n*K by omega)
  apply (weighted_log_choose (Nat.le_add_left D r) (2 * Real.log K)).trans
  gcongr
  rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hk, ← div_eq_mul_inv]
  field_simp
  linarith


private theorem extra_cost {n K s D : ℕ} {ℓ : ℝ}
    (hn : 1 ≤ n) (hKn : K ≤ n) (hK : 4 ≤ K) (hℓ : (K : ℝ) ≤ ℓ)
    (hS : (s : ℝ) * ℓ ≤ n * (2 * Real.log K + 1) + ℓ)
    (hd : (D : ℝ) * ℓ ≤ n) :
    2 * ((s : ℝ) + D) * Real.log K ≤
      n * ((4 * (Real.log K)^2 + 6 * Real.log K) / K) := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hkn : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hs : (s : ℝ) * K ≤ n * (2 * Real.log K + 2) := by
    by_cases h : (s : ℝ) ≤ 1
    · nlinarith [mul_nonneg hn'.le hlog]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hℓ)]
  have hd' : (D : ℝ) * K ≤ n := (mul_le_mul_of_nonneg_left hℓ (by positivity)).trans hd
  rw [← mul_div_assoc, le_div_iff₀ hk]
  linarith [mul_le_mul_of_nonneg_right hs hlog, mul_le_mul_of_nonneg_right hd' hlog]

/-- Finite storage estimate. The logarithms are natural. Precompression uses
the first binomial, and postcompression uses the cover index and three
multisets (repeated values, deleted ranks, and subsequent insertions).
The support size is a, and z = t - a. -/
theorem compressed_space {α : Type*} [DecidableEq α] (U : Finset α)
    {n K r t a z s D : ℕ} {ℓ : ℝ} (hn : 1 ≤ n) (hK : 4 ≤ K) (hKn : K ≤ n)
    (hℓ : (K : ℝ) ≤ ℓ) (hd : (D : ℝ) * ℓ ≤ n)
    (hr : r + n = n*K) (hrU : r ≤ U.card)
    (hM : (U.card : ℝ) ≤ n * (K + 1 : ℝ) * Real.exp ℓ)
    (ht : t = ⌊n * ℓ / (ℓ + 2 * Real.log K)⌋₊)
    (ha : a + z = t) (hs : s + t = n + D) :
    ∃ C : Finset (Finset α), Covers U a r C ∧
      max (Real.log ((U.card + t).choose t))
        (Real.log C.card + Real.log ((r + z).choose z) + Real.log ((r + D).choose D)
          + Real.log ((U.card + s).choose s)) ≤
      (n + (D : ℝ)) * ℓ + n * compressionOverhead n K := by
  have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hlog := Real.log_nonneg hk1
  have hℓ' : 0 < ℓ := hk.trans_le hℓ
  have hden : 0 < ℓ + 2 * Real.log K := by positivity
  have ht' : (t : ℝ) * (ℓ + 2 * Real.log K) ≤ n * ℓ := by
    rw [ht]
    exact (le_div_iff₀ hden).mp (Nat.floor_le (by positivity))
  have hfloor : n * ℓ < ((t : ℝ) + 1) * (ℓ + 2 * Real.log K) := by
    rw [ht]
    exact (div_lt_iff₀ hden).mp (Nat.lt_floor_add_one _)
  have htn' : (t : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ hℓ'
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hlog]
  have htn : t ≤ n := by exact_mod_cast htn'
  have hdn' : (D : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hdn : D ≤ n := by exact_mod_cast hdn'
  have hrn : n ≤ r := by nlinarith
  have har : a ≤ r := by omega
  have hU : 0 < U.card := by omega
  obtain ⟨C,hC,hindex⟩ := exists_cover_log U har hrU hU
  refine ⟨C,hC,?_⟩
  have hrn' : (r : ℝ) + n = n * (K : ℝ) := by exact_mod_cast hr
  have hkn : (K : ℝ) ≤ n := by exact_mod_cast hKn
  have hx : Real.log (2 + r) ≤ 2 * Real.log (n + 2) := by
    rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    nlinarith
  have han : (a : ℝ) ≤ n := by exact_mod_cast (show a ≤ n by omega)
  have hidx : Real.log C.card ≤ a * ℓ + 6 * n / K + 2 * Real.log (n + 2) := by
    apply hindex.trans
    have hu := mul_le_mul_of_nonneg_left (support_ratio hn hK hM hU hr (a := a) (by omega))
      (Nat.cast_nonneg (α := ℝ) a)
    have hm := mul_le_mul_of_nonneg_right han (show 0 ≤ 6 / (K : ℝ) by positivity)
    simp only [div_eq_mul_inv] at hm hu ⊢
    linarith only [hm, hu, hx]
  have hdup : Real.log ((r + z).choose z) ≤ z * ℓ + n * (K * Real.exp (-(K : ℝ))) := by
    apply (weighted_log_choose (Nat.le_add_left z r) ℓ).trans
    rw [← mul_assoc]
    have hz : ((r + z : ℕ) : ℝ) ≤ n * (K : ℝ) := by exact_mod_cast (show r+z ≤ n*K by omega)
    gcongr
  have hearly := size_large_alphabet hK hℓ'.le hM (y := t) (by omega)
  have hlate := size_large_alphabet hK hℓ'.le hM (y := s) (by omega)
  have hdel := size_small_alphabet hK hr hdn
  have hst : (s : ℝ) + t = n + (D : ℝ) := by exact_mod_cast hs
  have haz : (a : ℝ) + z = (t : ℝ) := by exact_mod_cast ha
  have hsex : (s : ℝ) * ℓ ≤ n * (2 * Real.log K + 1) + ℓ := by
    have ht1 : (t : ℝ) + 1 ≤ n ∨ Real.log K = 0 := by
      rcases lt_or_eq_of_le htn with hlt | heq
      · exact Or.inl (by exact_mod_cast Nat.succ_le_of_lt hlt)
      · right
        rw [heq] at ht'
        exact le_antisymm (le_of_mul_le_mul_left (by linarith : (n : ℝ) * Real.log K ≤ n * (0 : ℝ)) hn') hlog
    have htl : ((t : ℝ) + 1) * Real.log K ≤ n * Real.log K := by
      rcases ht1 with h | h
      · exact mul_le_mul_of_nonneg_right h hlog
      · simp [h]
    linarith only [congrArg (· * ℓ) hst, htl, hfloor, hd]
  have hextra := extra_cost hn hKn hK hℓ hsex hd
  have hlogn : 0 ≤ Real.log (n + 2) := Real.log_nonneg (by linarith)
  have hcost :
      n * compressionOverhead n K =
        9 * n / K + n * (K * Real.exp (-(K : ℝ))) + 2 * Real.log (n + 2)
          + n * ((4 * (Real.log K)^2 + 6 * Real.log K) / K) := by
    unfold compressionOverhead
    field_simp
  rw [hcost]
  simp only [div_eq_mul_inv] at hearly hlate hidx hdel hextra ⊢
  apply max_le
  · linarith only [hearly, ht', hextra, hlogn, mul_nonneg hn'.le (mul_nonneg hk.le (Real.exp_pos (-(K : ℝ))).le),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hℓ'.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hlog,
      mul_pos hn' (inv_pos.mpr hk)]
  · linarith only [hlate, hidx, hdup, hdel, hextra, congrArg (· * ℓ) hst, congrArg (· * ℓ) haz]

end Costs


open Filter Topology

/-- The overhead per slot vanishes whenever both the capacity and the
auxiliary factor increase. -/
theorem compressionOverhead_tendsto {ι : Type*} {l : Filter ι} {n K : ι → ℝ}
    (hn : Tendsto n l atTop) (hK : Tendsto K l atTop) :
    Tendsto (fun i => compressionOverhead (n i) (K i)) l (𝓝 0) := by
  have h0 : Tendsto (fun i => 9 / K i) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hK
  have h1 : Tendsto (fun i => K i * Real.exp (- K i)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hK
  have h2 : Tendsto (fun i => Real.log (n i + 2) / n i) l (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ (2 : ℝ) hn)
  have h3 : Tendsto (fun i => Real.log (K i) ^ 2 / K i) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hK
  have h4 : Tendsto (fun i => Real.log (K i) / K i) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hK
  simpa [compressionOverhead, add_div, mul_div_assoc] using
    (((h0.add h1).add (h2.const_mul 2)).add ((h3.const_mul 4).add (h4.const_mul 6)))

end AMQ
