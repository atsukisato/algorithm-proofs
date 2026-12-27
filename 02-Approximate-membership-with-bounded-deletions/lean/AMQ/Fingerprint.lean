module

public import AMQ.Model
public import AMQ.Cover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A multiset of fingerprints

Hash functions serve as the random tape. The machine stores one hash value
for each current key. Padding with a blank symbol gives a fixed-length
representation counted by stars and bars.
-/

namespace AMQ.Fingerprint

variable {u n D m r : ℕ} {ε : ℝ}

/-- The state consists of exactly n slots, with blank slots allowed. -/
abbrev Store (r n : ℕ) := Sym (Option (Fin r)) n

theorem card_store (r n : ℕ) : Fintype.card (Store r n) = (r + n).choose n := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

def blank (r n : ℕ) : Store r n := ⟨Multiset.replicate n none, by simp⟩

/-- The overflow case only totalizes the transition on illegal inputs. -/
def pad (n : ℕ) (s : Multiset (Fin r)) : Store r n :=
  if h : s.card ≤ n then
    ⟨s.map some + Multiset.replicate (n - s.card) none, by simp [h]⟩
  else blank r n

def unpad (s : Store r n) : Multiset (Fin r) := s.val.filterMap id

theorem unpad_pad (s : Multiset (Fin r)) (h : s.card ≤ n) :
    unpad (pad n s) = s := by
  have blanks (k : ℕ) :
      (Multiset.replicate k (none : Option (Fin r))).filterMap id = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ rfl]
      exact ih
  simp [unpad, pad, h, Multiset.filterMap_add, Multiset.filterMap_map, blanks]

/-- Each update uses just the fingerprint of the input key. -/
def machine (u n r : ℕ) : Machine u (Fin u → Fin r) (Store r n) where
  init _ := pad n 0
  step h s a := match a with
    | .ins x => pad n (h x ::ₘ unpad s)
    | .del x => pad n ((unpad s).erase (h x))
  query h s x := decide (h x ∈ unpad s)

/-- Erasing one copy preserves the hashes of all other keys, including those
that collide with the deleted key. -/
theorem invariant {w : List (Update u)} {S : Finset (Fin u)} {d : ℕ}
    (hw : Legal n D w S d) (h : Fin u → Fin r) :
    unpad ((machine u n r).run h w) = S.val.map h := by
  induction hw with
  | empty =>
    change unpad (pad n (0 : Multiset (Fin r))) = _
    rw [unpad_pad _ (by simp)]
    simp
  | @ins w S d x _ hx hs ih =>
    change unpad (pad n (h x ::ₘ unpad ((machine u n r).run h w))) = _
    rw [ih, Finset.insert_val_of_notMem hx, Multiset.map_cons, unpad_pad]
    simpa using Nat.succ_le_of_lt hs
  | @del w S d x hw hx _ ih =>
    change unpad (pad n ((unpad ((machine u n r).run h w)).erase (h x))) = _
    rw [ih, Finset.erase_val, ← Multiset.map_erase_of_mem h S.val hx, unpad_pad]
    rw [Multiset.card_map, ← Finset.erase_val]
    exact Finset.card_erase_le.trans hw.card_le

theorem query_eq {w : List (Update u)} {S : Finset (Fin u)} {d : ℕ}
    (hw : Legal n D w S d) (h : Fin u → Fin r) (x : Fin u) :
    (machine u n r).query h ((machine u n r).run h w) x = true ↔ h x ∈ S.image h := by
  change decide (_ ∈ _) = true ↔ _
  rw [invariant hw]
  simp only [decide_eq_true_eq, Multiset.mem_map, Finset.mem_val, Finset.mem_image]

/-- Exchange the queried hash with a spare independent uniform value. -/
def exchange (x : Fin u) :
    ((Fin u → Fin r) × Fin r) ≃ ((Fin u → Fin r) × Fin r) :=
  let f := fun p : (Fin u → Fin r) × Fin r => (Function.update p.1 x p.2, p.1 x)
  have invol : Function.Involutive f := by
    rintro ⟨h, z⟩
    simp [f, Function.update_idem]
  ⟨f, f, invol, invol⟩

theorem image_update {S : Finset (Fin u)} {x : Fin u} (hx : x ∉ S)
    (h : Fin u → Fin r) (z : Fin r) : S.image (Function.update h x z) = S.image h := by
  apply Finset.image_congr
  intro y hy
  exact Function.update_of_ne (by rintro rfl; exact hx hy) _ _

/-- The random tape chooses a hash function uniformly. -/
noncomputable def weight (_h : Fin u → Fin r) : ℝ :=
  (Fintype.card (Fin u → Fin r) : ℝ)⁻¹

/-- If at most k choices of the queried hash can cause an event when all
other hashes are fixed, the probability is at most k/r. -/
theorem exchange_bound (x : Fin u) (event : (Fin u → Fin r) → Bool)
    (A : (Fin u → Fin r) → Finset (Fin r)) {k : ℕ} (hr : 0 < r)
    (hit : ∀ h z, event (Function.update h x z) = true → z ∈ A h)
    (small : ∀ h, (A h).card ≤ k) :
    (∑ h, if event h then weight h else 0) ≤ (k : ℝ) / r := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hT : (0 : ℝ) < Fintype.card (Fin u → Fin r) := by
    exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  let F := fun p : (Fin u → Fin r) × Fin r => if event p.1 then weight p.1 else 0
  rw [le_div_iff₀ hr']
  calc
    _ = ∑ p, F p := by
      rw [Fintype.sum_prod_type_right]
      simp [F, mul_comm]
    _ = ∑ p, F (exchange x p) := ((exchange x).sum_comp F).symm
    _ ≤ ∑ h : Fin u → Fin r, ∑ z : Fin r, if z ∈ A h then weight h else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun z _ => ?_
      change (if event (Function.update h x z) then weight h else 0) ≤ _
      split
      · rw [ite_eq_left (hit _ _ ‹_›)]
      · split
        · exact inv_nonneg.mpr hT.le
        · exact le_rfl
    _ ≤ ∑ h : Fin u → Fin r, (k : ℝ) * weight h := by
      apply Finset.sum_le_sum
      intro h _
      simp only [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast small h) (inv_nonneg.mpr hT.le)
    _ = _ := by
      simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_comm (k : ℝ), ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

theorem collision_bound {S : Finset (Fin u)} {x : Fin u} (hx : x ∉ S)
    (hr : 0 < r) :
    (∑ h : Fin u → Fin r, if h x ∈ S.image h then weight h else 0) ≤ (S.card : ℝ) / r := by
  have h := exchange_bound x (fun h => decide (h x ∈ S.image h)) (fun h => S.image h)
    hr (by intro h z; simp [image_update hx]) (fun _ => Finset.card_image_le)
  simpa using h

theorem correct (u n D : ℕ) (hr : 0 < r) (hε : (n : ℝ) / r ≤ ε) :
    Correct n D ε (machine u n r) weight := by
  let _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hT : (0 : ℝ) < Fintype.card (Fin u → Fin r) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨fun _ => inv_nonneg.mpr hT.le, ?_, ?_, ?_⟩
  · simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hT.ne']
  · intro w S d hw x hx h
    exact (query_eq hw h x).2 (Finset.mem_image_of_mem h hx)
  · intro w S d hw x hx
    simp only [query_eq hw]
    exact (collision_bound hx hr).trans
      ((div_le_div_of_nonneg_right (by exact_mod_cast hw.card_le)
        (by positivity : (0 : ℝ) ≤ r)).trans hε)

end AMQ.Fingerprint

namespace AMQ

/-- Fixed-length fingerprint bound, with no restriction on the number of updates. -/
theorem feasible_fingerprint (u n D : ℕ) {r m : ℕ} {ε : ℝ}
    (hr : 0 < r) (hε : (n : ℝ) / r ≤ ε) (hc : (r + n).choose n ≤ 2 ^ m) :
    Feasible u n D ε m := by
  let _ : Nonempty (Fingerprint.Store r n) := ⟨Fingerprint.blank r n⟩
  exact (Fingerprint.correct u n D hr hε).pack (by rw [Fingerprint.card_store]; exact hc)

theorem optimalBits_le_fingerprint (u n D : ℕ) {r : ℕ} {ε : ℝ}
    (hr : 0 < r) (hε : (n : ℝ) / r ≤ ε) :
    optimalBits u n D ε ≤ Nat.clog 2 ((r + n).choose n) :=
  optimalBits_le (feasible_fingerprint u n D hr hε (Nat.le_pow_clog (by decide) _))

end AMQ
namespace AMQ
open Real Filter Topology

/-- Converting a count of states to bits costs at most one bit. -/
theorem clog_cost {N : ℕ} (hN : 0 < N) :
    (Nat.clog 2 N : ℝ) * log 2 ≤ log N + log 2 := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [← Real.natCeil_logb_natCast]
  push_cast
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1)
  apply (mul_le_mul_of_nonneg_right h.le h2.le).trans
  rw [Real.logb, add_mul, div_mul_cancel₀ _ h2.ne', one_mul]

/-- A finite upper bound in nats, including range rounding and bit rounding. -/
theorem optimalBits_fingerprint_nats (u D : ℕ) {n : ℕ} {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) :
    (optimalBits u n D ε : ℝ) * log 2 ≤
      n * log (1 / ε) + n + ((n : ℝ) + 1) * ε + log 2 := by
  let r := ⌈(n : ℝ) / ε⌉₊
  have hr : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hfp : (n : ℝ) / r ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hε]
    exact Nat.le_ceil _
  have hopt : (optimalBits u n D ε : ℝ) ≤ Nat.clog 2 ((r+n).choose n) := by
    exact_mod_cast optimalBits_le_fingerprint u n D hr hfp
  have hc : n ≤ r+n := Nat.le_add_left _ _
  apply (mul_le_mul_of_nonneg_right hopt (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le).trans
  apply (clog_cost (Nat.choose_pos hc)).trans
  apply add_le_add_left
  apply (weighted_log_choose hc (log (1 / ε))).trans
  rw [one_div, log_inv, neg_neg, exp_log hε]
  push_cast
  have hs : (r : ℝ) < (n : ℝ) / ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hu := mul_le_mul_of_nonneg_right hs.le hε.le
  rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul] at hu
  linarith

/-- Uniform over all universes and deletion budgets as the error goes to zero.
The allowance η is measured in nats per key. -/
theorem fingerprint_eventually {ι : Type*} {l : Filter ι}
    (u D : ι → ℕ) {n : ι → ℕ} {ε : ι → ℝ}
    (hn : Tendsto n l atTop) (hε : Tendsto ε l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < ε i) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, (optimalBits (u i) (n i) (D i) (ε i) : ℝ) * log 2 ≤
      (n i : ℝ) * log (1 / ε i) + (n i : ℝ) * (1 + η) := by
  have hround := (tendsto_const_div_atTop_nhds_zero_nat (log 2)).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hp,
      hε.eventually_lt_const (by positivity : 0 < η / 4),
      hround.eventually_lt_const (by positivity : 0 < η / 2)] with i hi hpi hei hri
  have hi' : (1 : ℝ) ≤ n i := by exact_mod_cast hi
  have hri' : log 2 < η / 2 * n i :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < n i)).mp hri
  apply (optimalBits_fingerprint_nats (u i) (D i) hi hpi).trans
  linarith [mul_le_mul_of_nonneg_left hei.le (Nat.cast_nonneg (n i) : (0 : ℝ) ≤ n i),
    mul_le_mul_of_nonneg_right hi' hpi.le]

end AMQ
