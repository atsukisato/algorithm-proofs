module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Fixed-space approximate membership

For each choice of the read-only random tape the algorithm is a deterministic
finite-state machine. There are only finitely many such machines on a fixed
finite universe and state space, so we can index them by a finite type and
put arbitrary real probability weights on it. One tape is used throughout
the entire history. Queries leave the state unchanged.
-/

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

variable {u n D d m : ℕ} {w : List (Update u)} {S : Finset (Fin u)} {ε : ℝ}

theorem Legal.card_le (hw : Legal n D w S d) : S.card ≤ n := by
  induction hw with
  | empty => simp
  | ins _ hx hlt _ => rw [Finset.card_insert_of_notMem hx]; exact hlt
  | del _ _ _ ih => exact Finset.card_erase_le.trans ih

theorem Legal.budget_le (hw : Legal n D w S d) : d ≤ D := by
  induction hw with
  | empty => exact Nat.zero_le _
  | ins _ _ _ ih => exact ih
  | del _ _ hlt _ => exact hlt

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

/-- An arbitrary finite representation can be packed in the indicated number
of bits. Unreachable bit patterns may be decoded arbitrarily. -/
theorem Correct.pack [Fintype Tape] [Fintype State] [Nonempty State]
    {M : Machine u Tape State} {μ : Tape → ℝ} (h : Correct n D ε M μ)
    (hc : Fintype.card State ≤ 2 ^ m) : Feasible u n D ε m := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card State ≤ Fintype.card (Fin (2 ^ m)) by simpa using hc)
  let dec := Function.invFun e
  have he : ∀ s, dec (e s) = s := Function.leftInverse_invFun e.injective
  let M' : Machine u Tape (Fin (2 ^ m)) :=
    { init := fun r => e (M.init r)
      step := fun r s a => e (M.step r (dec s) a)
      query := fun r s x => M.query r (dec s) x }
  have run_eq (r : Tape) (l : List (Update u)) : M'.run r l = e (M.run r l) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [Machine.run, ih, M', he]
  have query_eq (r : Tape) (l : List (Update u)) (x : Fin u) :
      M'.query r (M'.run r l) x = M.query r (M.run r l) x := by
    rw [run_eq]
    exact congrArg (fun s => M.query r s x) (he _)
  refine ⟨Tape, inferInstance, μ, M', h.nonneg, h.total, ?_, ?_⟩
  · intro l s j hl x hx r
    rw [query_eq]
    exact h.accepts hl hx r
  · intro l s j hl x hx
    simp only [query_eq]
    exact h.error hl hx

/-- A universe-sized bitmap gives a feasible fallback for every budget. -/
theorem feasible_bitmap (u n D : ℕ) (hε : 0 ≤ ε) : Feasible u n D ε u := by
  let M : Machine u Unit (Finset (Fin u)) :=
    { init := fun _ => ∅
      step := fun _ s a => match a with
        | .ins x => insert x s
        | .del x => s.erase x
      query := fun _ s x => decide (x ∈ s) }
  have run_eq {l : List (Update u)} {s j} (hl : Legal n D l s j) (r : Unit) :
      M.run r l = s := by
    induction hl with
    | empty => rfl
    | ins _ _ _ ih => rw [Machine.run, ih]
    | del _ _ _ ih => rw [Machine.run, ih]
  have correct : Correct n D ε M (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, by simp, ?_, ?_⟩
    · intro l s j hl x hx r
      rw [run_eq hl]
      simp [M, hx]
    · intro l s j hl x hx
      simpa [run_eq hl, M, hx] using hε
  exact correct.pack (by simp)

/-- The minimum number of bits for the parameters. The default on impossible
inputs is immaterial since a nonnegative error allowance always suffices. -/
noncomputable def optimalBits (u n D : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ m, Feasible u n D ε m then Nat.find h else 0

theorem optimalBits_le (h : Feasible u n D ε m) : optimalBits u n D ε ≤ m := by
  classical
  have he : ∃ k, Feasible u n D ε k := ⟨m, h⟩
  rw [optimalBits, dite_eq_left he]
  exact Nat.find_min' he h

theorem optimalBits_feasible (u n D : ℕ) (hε : 0 ≤ ε) :
    Feasible u n D ε (optimalBits u n D ε) := by
  classical
  have he : ∃ k, Feasible u n D ε k := ⟨u, feasible_bitmap u n D hε⟩
  rw [optimalBits, dite_eq_left he]
  exact Nat.find_spec he

/-- It suffices for the decoder to cover all states reached by legal histories.
The semantic state space itself can be infinite. -/
theorem Correct.packVia {Code : Type} [Fintype Tape] [Fintype Code] [Nonempty Code]
    {M : Machine u Tape State} {μ : Tape → ℝ} (h : Correct n D ε M μ)
    (dec : Code → State)
    (hdec : ∀ ⦃w S d⦄, Legal n D w S d → ∀ r, ∃ c, dec c = M.run r w)
    (hc : Fintype.card Code ≤ 2 ^ m) : Feasible u n D ε m := by
  classical
  let enc := Function.invFun dec
  let M' : Machine u Tape Code :=
    { init := fun r => enc (M.init r)
      step := fun r s a => enc (M.step r (dec s) a)
      query := fun r s x => M.query r (dec s) x }
  have run_eq {l s j} (hl : Legal n D l s j) (r : Tape) :
      M'.run r l = enc (M.run r l) := by
    induction hl with
    | empty => rfl
    | ins hw _ _ ih =>
      rw [Machine.run, Machine.run, ih]
      exact congrArg (fun s => enc (M.step r s _)) (Function.invFun_eq (hdec hw r))
    | del hw _ _ ih =>
      rw [Machine.run, Machine.run, ih]
      exact congrArg (fun s => enc (M.step r s _)) (Function.invFun_eq (hdec hw r))
  have query_eq {l s j} (hl : Legal n D l s j) (r : Tape) (x : Fin u) :
      M'.query r (M'.run r l) x = M.query r (M.run r l) x := by
    rw [run_eq hl]
    exact congrArg (fun s => M.query r s x) (Function.invFun_eq (hdec hl r))
  refine Correct.pack (M := M') (μ := μ) ⟨h.nonneg, h.total, ?_, ?_⟩ hc
  · intro l s j hl x hx r
    rw [query_eq hl]
    exact h.accepts hl hx r
  · intro l s j hl x hx
    simp only [query_eq hl]
    exact h.error hl hx

end AMQ
