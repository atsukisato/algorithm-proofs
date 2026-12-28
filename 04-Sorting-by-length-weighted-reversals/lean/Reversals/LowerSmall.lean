module

public import Reversals.Count
public import Reversals.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Lower bounds away from the transition at exponent one

The code forces both many moves and high logarithmic cost. For large
exponents it suffices to restrict to pairs and use a quadratic estimate.
The bounds below apply to a single hard permutation and to the total
over all permutations.
-/

@[expose] public section
namespace Reversals.LB
open Finset

variable {n : ℕ} {a : ℝ} {π ls : List ℕ}

private theorem length_bounds {x y : List ℕ} (hp : Path x y ls) :
    x.length = y.length ∧ ∀ l ∈ ls, 2 ≤ l ∧ l ≤ y.length := by
  induction hp with
  | nil => simp
  | cons u v w hv ht ih =>
    obtain ⟨he, hb⟩ := ih
    simp only [List.length_append, List.length_reverse] at he ⊢
    refine ⟨he, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with hl | hl
    · subst l
      exact ⟨hv, by omega⟩
    · exact hb l hl

private theorem lengths (hp : Path π (List.range n) ls) : ∀ l ∈ ls, 2 ≤ l ∧ l ≤ n := by
  simpa only [List.length_range] using (length_bounds hp).2

private theorem cost_cons (a : ℝ) (l : ℕ) (ls : List ℕ) :
    cost a (l :: ls) = (l : ℝ)^a + cost a ls := rfl

private theorem cost_nn (a : ℝ) (ls : List ℕ) : 0 ≤ cost a ls := by
  induction ls with
  | nil => simp [cost]
  | cons l ls ih =>
    rw [cost_cons]
    exact add_nonneg (by positivity) ih

private theorem log_cost (ha : 0 ≤ a) (h : ∀ l ∈ ls, 2 ≤ l ∧ l ≤ n) :
    (((ls.map Nat.log2).sum : ℕ) : ℝ) ≤ n.log2 * cost a ls ∧
      a * (((ls.map Nat.log2).sum : ℕ) : ℝ) ≤ 2 * cost a ls := by
  induction ls with
  | nil => simp [cost]
  | cons l ls ih =>
    obtain ⟨hl, hn⟩ := h l List.mem_cons_self
    obtain ⟨hc, he⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hlog : (l.log2:ℝ) ≤ n.log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact_mod_cast Nat.log_mono_right hn
    have hx : (l.log2:ℝ) ≤ n.log2 * (l:ℝ)^a :=
      hlog.trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ l by omega)) ha))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, cost_cons, mul_add]
    exact ⟨add_le_add hx hc, add_le_add (Dyad.natlog_rpow hl a ha) he⟩

private theorem smallBound (hn : 2 ≤ n) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hp : Path π (List.range n) ls)
    (hlog : (n:ℝ) * n.log2 / 32768 ≤ (((ls.map Nat.log2).sum:ℕ):ℝ)) :
    scale n a ≤ 500000000 * cost a ls := by
  obtain ⟨hc, he⟩ := log_cost ha (lengths hp)
  obtain ⟨h₁, h₂, h₃⟩ := Dyad.natlog hn
  have hlength : (n:ℝ) ≤ 32768 * cost a ls := by
    apply le_of_mul_le_mul_left _ (show 0 < (n.log2:ℝ) by linarith)
    linarith only [hc, hlog]
  have hp' := mul_le_mul_of_nonneg_left hlog ha
  have hl : lg n ≤ 2 * n.log2 := by linarith only [h₁, h₃]
  have hw := Dyad.window_big (u := lg n) (show 1/2 ≤ 1-a by linarith)
  have hlg : 0 ≤ lg n := by linarith only [h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ) * a by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hw (show 0 ≤ (n:ℝ) * a * lg n by positivity)
  rw [scale, ite_eq_left (show a ≤ 1 by linarith)]
  linarith only [hlength, h₄, h₅, hp', he, cost_nn a ls]

theorem smallOne {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {π ls : List ℕ} (hp : Path π (List.range n) ls)
    (hlog : (n:ℝ) * n.log2 / 32768 ≤ (((ls.map Nat.log2).sum:ℕ):ℝ)) :
    scale n a ≤ 1000000000 * cost a ls := by
  linarith only [smallBound hn ha ha' hp hlog, cost_nn a ls]

theorem small (hc : Coding) {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ls : List ℕ → List ℕ) (hp : ∀ π ∈ words (List.range n), Path π (List.range n) (ls π)) :
    scale n a * (words (List.range n)).card ≤
      1000000000 * ∑ π ∈ words (List.range n), cost a (ls π) := by
  obtain ⟨s, hs, ht, hh⟩ := Count.hard hc n hn (List.range n) List.nodup_range List.length_range
  have hall : ∀ π ∈ s, scale n a ≤ 500000000 * cost a (ls π) := by
    intro π hπ
    have h := hp π (hs hπ)
    apply smallBound hn ha ha' h
    linarith only [hh π hπ (ls π) h, show (0:ℝ) ≤ n * (n.log2:ℝ) by positivity]
  have hsum := Finset.sum_le_sum hall
  rw [sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hle : ∑ π ∈ s, cost a (ls π) ≤ ∑ π ∈ words (List.range n), cost a (ls π) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun π _ _ => cost_nn a (ls π))
  have hnn : 0 ≤ scale n a := by
    rw [scale, ite_eq_left (show a ≤ 1 by linarith)]
    obtain ⟨h₁, h₂, _⟩ := Dyad.natlog hn
    have hl := h₁.trans h₂
    have hw : 1 ≤ window (lg n) (1-a) := Dyad.window_ge hl (by linarith) (by linarith)
    have : 0 ≤ lg n := by linarith
    have : 0 ≤ window (lg n) (1-a) := by linarith
    positivity
  have ht' : ((words (List.range n)).card:ℝ) ≤ 2 * s.card := by exact_mod_cast ht
  linarith only [mul_le_mul_of_nonneg_left ht' hnn, hsum, hle]

/-- For x ≤ y, raising the larger base to the larger power maximizes the product. -/
private theorem cross {x y a b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hab : a ≤ b) :
    y^a * x^b ≤ y^b * x^a := by
  have hy := hx.trans_le hxy
  have h := Real.rpow_le_rpow hx.le hxy (sub_nonneg.mpr hab)
  have eqx : x^b = x^a * x^(b-a) := by rw [← Real.rpow_add hx, add_sub_cancel]
  have eqy : y^b = y^a * y^(b-a) := by rw [← Real.rpow_add hy, add_sub_cancel]
  rw [eqx, eqy]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ y^a * x^a by positivity)]

private theorem pairPoint (hn : 2 ≤ n) (ha : 3/2 ≤ a) {l : ℕ} (hl : 2 ≤ l) (hl' : l ≤ n) :
    scale n a * ψ 16 (2 / n * l) ≤ 16 * (l:ℝ)^a := by
  have hn' : (0:ℝ) < n := by positivity
  have hl₀ : (0:ℝ) < l := by positivity
  have hψ : ψ 16 (2 / n * l) ≤ (2 / n * (l:ℝ))^2 := min_le_left _ _
  rw [scale, ite_eq_right (show ¬a ≤ 1 by linarith)]
  split
  next ha' =>
    have hlgn : 1 ≤ lg n := (Dyad.natlog hn).1.trans (Dyad.natlog hn).2.1
    have hw₁ : 1 ≤ window (lg n) (a-1) := Dyad.window_ge hlgn (by linarith) (by linarith)
    have hw₂ := Dyad.window_big (u := lg n) (show 1/2 ≤ a-1 by linarith)
    have hw : window (lg n) (a-1) ^ 2 ≤ 4 := by nlinarith only [hw₁, hw₂]
    have hcross := cross hl₀ (show (l:ℝ) ≤ n by exact_mod_cast hl') ha'
    rw [Real.rpow_two, Real.rpow_two] at hcross
    apply (mul_le_mul_of_nonneg_left hψ (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (n:ℝ)^a by positivity)) (by positivity)).trans
    field_simp
    linarith only [hcross]
  next ha' =>
    have hcross := cross (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ l by exact_mod_cast hl)
      (show 2 ≤ a by linarith)
    rw [Real.rpow_two, Real.rpow_two] at hcross
    apply (mul_le_mul_of_nonneg_left hψ (by positivity)).trans
    field_simp
    linarith only [hcross]

private theorem pairPath (hn : 2 ≤ n) (ha : 3/2 ≤ a)
    (h : ∀ l ∈ ls, 2 ≤ l ∧ l ≤ n) :
    scale n a * (ls.map fun l : ℕ => ψ 16 (2 / n * l)).sum ≤ 16 * cost a ls := by
  induction ls with
  | nil => simp [cost]
  | cons l ls ih =>
    obtain ⟨hl, hl'⟩ := h l List.mem_cons_self
    specialize ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, cost_cons, mul_add]
    exact add_le_add (pairPoint hn ha hl hl') ih

private theorem large_nn (n : ℕ) (ha : 3/2 ≤ a) : 0 ≤ scale n a := by
  rw [scale, ite_eq_right (show ¬a ≤ 1 by linarith)]
  split <;> positivity

theorem largeOne {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 3/2 ≤ a)
    {π ls : List ℕ} (hp : Path π (List.range n) ls)
    (hψ : 2/32768 ≤ (ls.map fun l : ℕ => ψ 16 (2 / n * l)).sum) :
    scale n a ≤ 1000000000 * cost a ls := by
  have h := (mul_le_mul_of_nonneg_left hψ (large_nn n ha)).trans (pairPath hn ha (lengths hp))
  linarith only [h, cost_nn a ls]

theorem large {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 3/2 ≤ a) (ls : List ℕ → List ℕ)
    (hp : ∀ π ∈ words (List.range n), Path π (List.range n) (ls π))
    (hψ : 2/32768 * ((words (List.range n)).card:ℝ) ≤
      ∑ π ∈ words (List.range n), ((ls π).map fun l : ℕ => ψ 16 (2 / n * l)).sum) :
    scale n a * (words (List.range n)).card ≤
      1000000000 * ∑ π ∈ words (List.range n), cost a (ls π) := by
  have h := Finset.sum_le_sum (fun π hπ => pairPath hn ha (lengths (hp π hπ)))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have hle := (mul_le_mul_of_nonneg_left hψ (large_nn n ha)).trans h
  have hnn : 0 ≤ ∑ π ∈ words (List.range n), cost a (ls π) :=
    Finset.sum_nonneg (fun π _ => cost_nn a (ls π))
  linarith only [hle, hnn]

end Reversals.LB
end
