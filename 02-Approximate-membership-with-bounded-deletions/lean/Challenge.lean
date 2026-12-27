module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Approximate membership with bounded deletions

Standalone specification for Palomar's Comparator. The two proof
placeholders mark the statements compared with the proofs in AMQ.Main.
This file and the proof library are built separately.

The random tape is fixed throughout each history. The state holds at
most m bits. Queries leave the state unchanged. We measure the excess
over n log₂(1/ε) in bits per key.
-/

@[expose] public section

namespace AMQ

/-- A key is inserted only when absent and deleted only when present. -/
inductive Update (u : ℕ) where
  | ins (x : Fin u)
  | del (x : Fin u)

/-- Legal histories, with newest update first. The last index is the number
of deletions already used. A deleted key can be inserted again. -/
inductive Legal {u : ℕ} (n D : ℕ) :
    List (Update u) → Finset (Fin u) → ℕ → Prop where
  | empty : Legal n D [] ∅ 0
  | ins {w S d x} (hw : Legal n D w S d) (hx : x ∉ S) (space : S.card < n) :
      Legal n D (.ins x :: w) (insert x S) d
  | del {w S d x} (hw : Legal n D w S d) (hx : x ∈ S) (budget : d < D) :
      Legal n D (.del x :: w) (S.erase x) (d + 1)

variable {u : ℕ}

/-- The update function sees the tape, current memory and next update only. -/
structure Machine (u : ℕ) (Tape State : Type) where
  init : Tape → State
  step : Tape → State → Update u → State
  query : Tape → State → Fin u → Bool

variable {Tape State : Type}

/-- Evaluate updates in chronological order. -/
def Machine.run (M : Machine u Tape State) (r : Tape) : List (Update u) → State
  | [] => M.init r
  | a :: l => M.step r (M.run r l) a

/-- Pointwise correctness for every history fixed independently of the tape.
The false-positive bound also applies to keys previously deleted. -/
structure Correct [Fintype Tape] (n D : ℕ) (ε : ℝ) (M : Machine u Tape State)
    (μ : Tape → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ μ r
  total : ∑ r, μ r = 1
  accepts : ∀ ⦃w S d⦄, Legal n D w S d →
    ∀ ⦃x⦄, x ∈ S → ∀ r, M.query r (M.run r w) x = true
  error : ∀ ⦃w S d⦄, Legal n D w S d → ∀ ⦃x⦄, x ∉ S →
    (∑ r, if M.query r (M.run r w) x then μ r else 0) ≤ ε

/-- The writable state is one of exactly 2^m bit patterns. -/
def Feasible (u n D : ℕ) (ε : ℝ) (m : ℕ) : Prop :=
  ∃ (Tape : Type) (_ : Fintype Tape) (μ : Tape → ℝ)
    (M : Machine u Tape (Fin (2 ^ m))), Correct n D ε M μ

/-- The minimum number of bits for the parameters. The default on impossible
inputs is immaterial since a nonnegative error allowance always suffices. -/
noncomputable def optimalBits (u n D : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ m, Feasible u n D ε m then Nat.find h else 0

open Filter Topology Real

/-- The last condition writes the large-universe assumption as a reciprocal. -/
structure Regime (l : Filter ι) (u n : ι → ℕ) (ε : ι → ℝ) : Prop where
  capacity : Tendsto n l atTop
  vanishes : Tendsto ε l (𝓝 0)
  positive : ∀ᶠ i in l, 0 < ε i
  inhabited : ∀ᶠ i in l, 0 < u i
  sparse : Tendsto (fun i => (n i : ℝ) / (ε i * u i)) l (𝓝 0)

variable {ι : Type*} {l : Filter ι} {n u D : ι → ℕ} {ε : ι → ℝ}

/-- Theorem 1 in base two, with tolerance `δ` in bits per key. -/
theorem main_theorem (H : Regime l u n ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l,
      let L := log (1 / ε i) / log 2
      let c := D i * L / n i
      let a := 1 / log 2
      let R := ((optimalBits (u i) (n i) (D i) (ε i) : ℝ) - n i * L) / n i
      a * (1 - (2 : ℝ) ^ (-c)) - δ ≤ R ∧ R ≤ min c a + δ := by
  sorry

/-- The threshold, the positive linear term and the limiting large-budget
coefficient in bits per key. -/
theorem main_cases (H : Regime l u n ε) :
    let L := fun i => log (1 / ε i) / log 2
    let c := fun i => D i * L i / n i
    let R := fun i => ((optimalBits (u i) (n i) (D i) (ε i) : ℝ) - n i * L i) / n i
    (Tendsto R l (𝓝 0) ↔ Tendsto c l (𝓝 0)) ∧
    (∀ a : ℝ, 0 < a → (∀ᶠ i in l, a ≤ c i) →
      ∃ A B : ℝ, 0 < A ∧ ∀ᶠ i in l, R i ∈ Set.Icc A B) ∧
    (Tendsto c l atTop → Tendsto R l (𝓝 (1 / log 2))) := by
  sorry

end AMQ
end
