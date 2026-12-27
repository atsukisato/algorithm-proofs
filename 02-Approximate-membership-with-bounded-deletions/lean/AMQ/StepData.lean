module

public import AMQ.Spent
public import AMQ.Scale

@[expose] public section
namespace AMQ.Arena
noncomputable section
open Real Finset Terminal Law
open scoped Classical
variable {τ Ω : Type} {u m k b d h N M J : ℕ} {a : Arena τ u m k b d} [Fintype Ω]
  {p : Law Ω} {x : Ω → a.Row (h+1)} {hk : h+1 ≤ k} {r l z η ρ ξ θ t scale : ℝ}

def StepOK (n k b d h N K : ℕ) (H r C η : ℝ) : Prop :=
  ∃ (M J : ℕ) (L w ρ t scale θ ξ : ℝ),
    M+h*(b*d)+d=N ∧ M ≤ n ∧ h*(b*d)+b*d < N ∧
    0 < L ∧ r+((h+1:ℕ):ℝ)*log (K.choose d) + b*(d:ℝ)*spread N h b d ≤ b*(d:ℝ)*w ∧
    L*w ≤ η ∧ (C+2)/L+w ≤ ρ ∧
    0 < J ∧ J < M ∧ 0 ≤ ξ ∧ 0 < scale ∧ 0 < t ∧ 2*t ≤ 1 ∧
    (∀ j ≤ J, ρ + d / ((M-j : ℕ):ℝ) + charge (M-j) d K scale t ≤ t*ξ ∧
      ρ + d / ((M-j : ℕ):ℝ) ≤ ξ ∧ d * (exp 1 - 1) / ((M : ℝ) + d - j) ≤ θ) ∧
    ∀ D X : ℝ, D ≤ 2 → 0 ≤ X →
      J*((1-θ)*X) ≤ d*(n*(D+waste n k b d h M K H r ρ)+log K+2*M*ξ) → X/d ≤ D+η/2

end
end AMQ.Arena

namespace AMQ
open Filter Topology Real
structure Sizes {ι : Type*} (l : Filter ι) (n b d K : ι → ℕ) (H : ι → ℝ)
    (H₀ K₀ : ℝ) : Prop where
  cap : Tendsto n l atTop
  pos : ∀ᶠ i in l, 0 < d i ∧ 0 < b i
  hH : 0 < H₀
  hK : 0 < K₀
  Hratio : Tendsto (fun i => H i/n i) l (𝓝 H₀)
  Kratio : Tendsto (fun i => (K i:ℝ)/n i) l (𝓝 K₀)
  bd : Tendsto (fun i => b i*(d i:ℝ)/n i) l (𝓝 0)
  inv : Tendsto (fun i => 1/(b i*(d i:ℝ))) l (𝓝 0)
  small : Tendsto (fun i => (d i:ℝ)/(b i*(d i:ℝ))) l (𝓝 0)
  code : ∀ B : ℕ, Tendsto (fun i => log ((K i).choose (B*d i))/(b i*(d i:ℝ))) l (𝓝 0) ∧
    Tendsto (fun i => log ((n i).choose (B*d i))/(b i*(d i:ℝ))) l (𝓝 0)
end AMQ
