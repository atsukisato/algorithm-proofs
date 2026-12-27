module

public import AMQ.Advance
public import AMQ.Jump
public import AMQ.RateScale

@[expose] public section
namespace AMQ
noncomputable section
open Arena Real

/-- Numerical conditions for the terminal entropy test. -/
def TerminalOK (n k d K N : ℕ) (H r δ : ℝ) : Prop :=
  ∀ R z : ℝ, -1 ≤ z → N ≤ n → R+z ≤ -δ →
    ¬ 0 ≤ n*R + N*z + k*(d:ℝ)*log (K/H) + r

/-- Backward induction may encounter any removal count up to the cap. -/
def Gate (n k b d K : ℕ) (H s₀ C : ℝ) : ℕ → ℕ → ℝ → ℝ → Prop
  | 0, N, r, δ => TerminalOK n k d K N H r δ
  | h+1, N, r, δ =>
    let η := jumpError C δ
    let τ := band C η
    StepOK n k b d h N K H ((r+log 2)/τ) C η ∧
    jumpCap s₀ C * d + h*(b*d) ≤ N ∧
    ∀ e ≤ jumpCap s₀ C*d,
      Gate n k b d K H s₀ C h (N-e)
        (nextErr r τ h K N d e (jumpProb s₀ C δ)) (δ/4)

def OneGate (n b d K : ℕ) (H r δ : ℝ) : Prop :=
  let η := largeError δ
  let τ := band 1 η
  StepOK n 1 b d 0 n K H ((r+log 2)/τ) 1 η ∧ d ≤ n ∧
  ∀ e ≤ d, TerminalOK n 1 d K (n-e) H (nextErr r τ 0 K n d e (largeProb δ)) 1
end
end AMQ
