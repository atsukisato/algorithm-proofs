module

public import HalfSelection.Schedule
public import HalfSelection.Choose

/-!
# The numerical reshuffling inequality

For a scheduled block, write `q = 2^j` and `x = v/P`. The two binomial
coefficients consume `u+v` of the `qu` factors of `x`. The remaining exponent
beats the cost of specifying the witnesses even for the smallest allowed gap.
-/

@[expose] public section
namespace HalfSelection

variable {t j P R D v u c : ℕ}

/-- The gap hypothesis leaves enough powers of `v/P` to pay for every
other factor after expanding the two binomial bounds. -/
private theorem exponent_budget (hs : Step t j) (hu : 0 < u)
    (hgap : v * (t+1)^2 ≤ u * 2^j * (t * (t+2))) :
    ∃ e : ℕ, 2^j * u = u + v + e ∧
      (2 + 8192*t^2 + j + (4*j + 2*t*2^j)) * u + 2*v < 32*t^3*e := by
  let q := 2^j
  let g := (t+1)^2
  have ht := hs.large
  have hbig : 8192*t^2 + 5*j + 2 ≤ q := hs.big
  have hg : g ≤ 2*t^2 := by unfold g; nlinarith
  have hsmall : 2*g*u ≤ q*u := Nat.mul_le_mul_right _ (by omega)
  have hv : g*v + q*u ≤ g*(q*u) := by unfold g q; nlinarith only [hgap]
  have hcons : u + v ≤ q*u := by
    apply Nat.le_of_mul_le_mul_left (c := g) _ (by unfold g; positivity)
    nlinarith only [hsmall, hv, Nat.zero_le (g*u)]
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hcons
  have hleft : q*u ≤ 4*t^2*e := calc
    _ ≤ 2*g*e := by nlinarith only [hsmall, hv, congrArg (g * ·) he]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hpos : 0 < e := by
    have hqu : 0 < q*u := by unfold q; positivity
    by_contra! hn
    rw [show e = 0 by omega, mul_zero] at hleft
    omega
  refine ⟨e, he, ?_⟩
  change (2 + 8192*t^2 + j + (4*j + 2*t*q)) * u + 2*v < _
  calc
    _ ≤ (2*t+3) * (q*u) := by
      nlinarith only [Nat.mul_le_mul_right u hbig, show v ≤ q*u by omega]
    _ ≤ (2*t+3) * (4*t^2*e) := Nat.mul_le_mul_left _ hleft
    _ < 32*t^3*e := by
      rw [← mul_assoc]
      apply Nat.mul_lt_mul_of_pos_right _ hpos
      nlinarith [Nat.mul_le_mul_right (t^2) ht, show 0 < t^2 by positivity]

/-- Pay for each block, witness and old bundle using powers of the sampling
ratio. This helper separates the cardinality estimates from the exponent budget. -/
private theorem rescale {q M N e : ℕ} (hu : 0 < u) (hv : 0 < v) (hP : 0 < P)
    (hr : R ≤ P*D) (hcost : 4*D*q*c ≤ 2^N) (hsize : v*2^M ≤ P)
    (he : q*u = u+v+e) (hbudget : N*u + 2*v < M*e) :
    (R.choose u : ℚ) * c^u * P.choose v * ((v : ℚ)/P)^(q*u) < 1 := by
  let x : ℚ := (v : ℚ) / P
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 / (2:ℚ)^M := by
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hsize
  have hblocks : (R.choose u : ℚ) * c^u * x^u ≤ (2:ℚ)^(N*u) := by
    have hrv : R * v ≤ P*D*(q*u) := Nat.mul_le_mul hr (by omega)
    have h₁ : (4 * (R:ℚ) / u) * c * x ≤ 2^N := calc
      _ ≤ 4 * (D : ℚ) * q * c := by
        have hrv' : (R:ℚ) * v ≤ P * (D:ℚ) * (q * (u:ℚ)) := by exact_mod_cast hrv
        unfold x
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hrv' (Nat.cast_nonneg (α := ℚ) c)]
      _ ≤ _ := by exact_mod_cast hcost
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (choose_bound R u hu) (by positivity))
      (by positivity)).trans ?_
    rw [← mul_pow, ← mul_pow, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  have hbundles : (P.choose v : ℚ) * x^v ≤ (2:ℚ)^(2*v) := by
    refine (mul_le_mul_of_nonneg_right (choose_bound P v hv) (by positivity)).trans ?_
    rw [← mul_pow, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    unfold x
    field_simp
    norm_num
  calc
    _ = ((R.choose u : ℚ) * c^u * x^u) * (P.choose v * x^v) * x^e := by
      rw [he, pow_add, pow_add]
      unfold x
      ring
    _ ≤ (2:ℚ)^(N*u) * 2^(2*v) * (1/2^M)^e :=
      mul_le_mul (mul_le_mul hblocks hbundles (by positivity) (by positivity))
        (pow_le_pow_left₀ hx.le hx' _) (by positivity) (by positivity)
    _ < 1 := by
      rw [← pow_add, div_pow, one_pow, ← pow_mul, mul_one_div, div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) hbudget

/-- The fixed-size union bound is strictly less than one at every scheduled
step. All estimates are rational. -/
theorem union_small (hs : Step t j) (hu : 0 < u) (hP : 0 < P)
    (hr : R ≤ P*D) (hd : D ≤ 2^(8192*t^2)) (hv : v*2^(32*t^3) ≤ P)
    (hgap : v*(t+1)^2 ≤ u * 2^j * (t*(t+2))) (hc : c ≤ 2^(4*j+2*t*2^j)) :
    (R.choose u : ℚ) * c ^ u * P.choose v * ((v : ℚ) / P) ^ (2^j * u) < 1 := by
  rcases v.eq_zero_or_pos with rfl | hv'
  · simp [zero_pow (show 2^j * u ≠ 0 by positivity)]
  obtain ⟨e, he, hb⟩ := exponent_budget hs hu hgap
  refine rescale hu hv' hP hr ?_ hv he hb
  rw [pow_add, pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)) hc

end HalfSelection
