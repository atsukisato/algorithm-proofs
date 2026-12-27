module

public import AMQ.Terminal
public import AMQ.Condition

@[expose] public section
namespace AMQ

noncomputable section
open Real Finset Terminal
open scoped Classical

/-- An update experiment with k stages of d deletions and insertions.
The branching factor is b. Only the initial experiment invokes correctness. -/
structure Arena (τ : Type) (u m k b d : ℕ) where
  n : ℕ
  V : Finset (Fin u)
  A : τ → Fin (2^m) → Finset (Fin u)
  advance : τ → Fin (2^m) → Finset (Fin u) → (Fin d → Fin u) → Fin (2^m)
  K : ℕ
  ε : ℝ
  P : ℝ
  hn : 0 < n
  hv : 0 < V.card
  hK : 0 < K
  he : 0 < ε
  hb : 0 < b
  hd : 0 < d
  hP : -1 ≤ P
  cap : log K - log (ε*V.card) ≤ P

namespace Arena
variable {τ : Type} {u m k b d h N : ℕ} (a : Arena τ u m k b d)
abbrev H := a.ε * a.V.card
theorem pos : 0 < a.H := mul_pos a.he (by exact_mod_cast a.hv)

def rate (h N : ℕ) :=
  (m * log 2 - ((N:ℝ) + ((k-h:ℕ):ℝ)*d)*log (1/a.ε))/a.n

structure Row (a : Arena τ u m k b d) (h : ℕ) where
  T : τ
  F : Fin (2^m)
  Z : Fin k → Fin d → Fin u
  S : Finset (Fin u)
  R : Terminal.R u b d h

variable {a}
namespace Row
variable (x : a.Row h)
def score (hk : h ≤ k) := avgCost a.A a.advance a.K a.H a.P x.T x.F x.Z x.R hk
def low (hk : h ≤ k) := minCost a.A a.advance a.K a.H a.P x.T x.F x.Z x.R hk
def keep (hk : h ≤ k) := Safe a.A a.advance x.T x.F x.Z x.R hk

theorem low_le (hk : h ≤ k) : x.low hk ≤ x.score hk :=
  minCost_le_avg _ _ _ _ _ _ _ _ _ _ a.hb
theorem floor (hk : h ≤ k) : -1 ≤ x.low hk :=
  minCost_lower _ _ _ _ _ _ _ _ _ _ a.hb a.pos a.hP

theorem good (hk : h ≤ k) (hx : x.score hk < a.P) : (a.A x.T x.F).card ≤ a.K := by
  by_contra! h'
  have hr : (a.K:ℝ) < (a.A x.T x.F).card := by exact_mod_cast h'
  unfold score at hx
  cases h <;> rw [avgCost,ite_eq_left hr] at hx <;> exact lt_irrefl _ hx

structure Valid (hk : h ≤ k) (N : ℕ) : Prop where
  size : x.S.card = N
  old : x.S ⊆ a.V
  ins : ∀ i j, x.Z i j ∈ a.V
  sep : ∀ i j, x.Z i j ∉ x.S
  labels : Terminal.Valid x.S x.R
  safe : x.S ⊆ x.keep hk
  past : ∀ i : Fin k, i.val < k-h → ∀ j, x.Z i j ∈ x.keep hk
  future : FreshOK a.A a.advance x.T x.F x.Z x.R hk

end Row

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (x : Ω → a.Row h)
/-- Source and reservoir entropy deficits are both measured in nats. -/
structure Rich (N : ℕ) (r : ℝ) : Prop where
  source : (N+k*(d:ℝ))*log a.V.card - log N.factorial - r ≤
    p.H (fun i => ((x i).S,(x i).Z)) (fun i => (x i).T)
  labels : log (N.descFactorial (h*(b*d))) - r ≤ p.H (fun i => flat (x i).R)
    (fun i => ((x i).T,(x i).F,(x i).Z,(x i).S))

variable {p x}
theorem Rich.restrict {hk : h ≤ k} {r : ℝ} (hr : Rich p x N r)
    (hx : ∀ i, (x i).Valid hk N) {E : Ω → Prop} (hz : 0 < p.prob E) :
    Rich (p.restrict E hz) (fun i => x i) N ((r+log 2)/p.prob E) := by
  constructor
  · exact p.condition_source E hz (fun i => (x i).T) (fun i => (x i).Z)
      (fun i => (x i).S) a.V (fun i => (hx i).size) rfl
      (fun i => (hx i).old) (fun i => (hx i).ins) hr.source
  · exact p.condition_labels E hz (fun i => (x i).T) (fun i => (x i).F)
      (fun i => (x i).Z) (fun i => (x i).S) (fun i => flat (x i).R) (fun i => (hx i).size)
      (fun i => (hx i).labels.inj) (fun i => (hx i).labels.mem) hr.labels

end Arena
end
end AMQ
