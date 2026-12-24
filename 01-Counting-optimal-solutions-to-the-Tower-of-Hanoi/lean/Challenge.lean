module

/-!
Standalone statements for comparison with Solution. Only the seven target
proofs are omitted. The asymptotic theorem is outside this comparison.
-/

@[expose] public section
namespace Hanoi

/-- Disk 0 is the smallest. A peg's stack order is forced by disk sizes. -/
abbrev State (n : Nat) := Fin n → Nat

/-- Move disk i to a different peg b. No smaller disk may obstruct either peg. -/
def legal {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Prop :=
  s i ≠ b.val ∧ ∀ j : Fin n, j < i → s j ≠ s i ∧ s j ≠ b.val

instance {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : Decidable (legal s i b) := by
  unfold legal
  infer_instance

def move {n p : Nat} (s : State n) (i : Fin n) (b : Fin p) : State n :=
  fun j => if j = i then b.val else s j

/-- Number of legal sequences of exactly k moves from s to the tower on peg 1.
Each valid pair (disk, destination) determines exactly one possible first move. -/
def ways (p : Nat) {n : Nat} : Nat → State n → Nat
  | 0, s => if ∀ i, s i = 1 then 1 else 0
  | k + 1, s =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then ways p k (move s i b) else 0).sum).sum

/-- Source peg 0 and target peg 1 are distinct in the intended range p ≥ 4. -/
def countAt (p n k : Nat) : Nat := ways p k (n := n) (fun _ => 0)

def shortest (p n k : Nat) : Prop :=
  0 < countAt p n k ∧ ∀ j, j < k → countAt p n j = 0

/-- Count at the least feasible length, or zero if no such length exists. -/
noncomputable def P (p n : Nat) : Nat := by
  classical
  exact if h : ∃ k, shortest p n k then countAt p n h.choose else 0

/-- Direct description of a step between boards. Exactly one disk changes peg,
the new peg is in range, and smaller disks avoid both pegs before the move. -/
def step (p : Nat) {n : Nat} (s t : State n) : Prop :=
  ∃ i, s i ≠ t i ∧ t i < p ∧ (∀ j, j ≠ i → s j = t j) ∧
    ∀ j, j < i → s j ≠ s i ∧ s j ≠ t i

/-- The list records consecutive boards *after* each move. The starting board
is supplied separately. The last board must be the tower on peg 1. -/
def finishes (p : Nat) {n : Nat} : State n → List (State n) → Prop
  | s, [] => ∀ i, s i = 1
  | s, t :: ts => step p s t ∧ finishes p t ts

/-- Number of legal move sequences of exactly k steps from s to a specified t.
This generalizes `ways`, whose destination is always the full tower on peg 1. -/
def segment (p : Nat) {n : Nat} : Nat → State n → State n → Nat
  | 0, s, t => if ∀ i, s i = t i then 1 else 0
  | k + 1, s, t =>
      (List.ofFn fun i : Fin n =>
        (List.ofFn fun b : Fin p =>
          if legal s i b then segment p k (move s i b) t else 0).sum).sum

/-- Number of sequences using one of the listed checkpoints at step k.
Repeated checkpoints introduce multiplicity, so the theorems assume Nodup. -/
def viaSum {n : Nat} (p k l : Nat) (s : State n) (us : List (State n)) : Nat :=
  (us.map fun u => segment p k s u * ways p l u).sum

/-- Numerator of the tail allowance at stage j, with denominator 2^j. -/
def stageTail (j : Nat) : Nat := 4 * (j^3 + 6*j^2 + 18*j + 26)

/-- The first disk count of stage j is the triangular number j(j+1)/2. -/
def triangle (j : Nat) : Nat := j * (j + 1) / 2

/-- The paper uses all j+2 offsets from zero through j+1, including both endpoints. -/
noncomputable def fourCount (j r : Nat) : Nat := P 4 (triangle j + r)

noncomputable def fourLeft (j : Nat) : Nat := fourCount j 0

/-- Maximum on the closed interval of offsets 0 through r. -/
def maxThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | r+1 => max (maxThrough f r) (f (r+1))

noncomputable def fourMax (j : Nat) : Nat := maxThrough (fourCount j) (j+1)

/-- Unproved input from the four-peg split and interleaving argument.
Each available predecessor contributes its square as a lower bound.
One predecessor suffices for the upper bound with interleaving overhead. -/
def FourStep (j : Nat) : Prop :=
  ∀ r, r ≤ j+2 →
    (∀ q, q ≤ j+1 → (r = q ∨ r = q+1) → fourCount j q ^ 2 ≤ fourCount (j+1) r) ∧
    (∃ q, q ≤ j+1 ∧ (r = q ∨ r = q+1) ∧
      fourCount (j+1) r ≤ 2^(4 * (j+1)^3) * fourCount j q ^ 2)

/-- The reported peak bit length is reached at offset 22, with an upper
bound on every offset. This does not require a unique maximizer. -/
def FourBits (dA dC : Nat) : Prop :=
  (2^(dA-1) ≤ fourCount 42 0 ∧ fourCount 42 0 < 2^dA) ∧
  2^(dC-1) ≤ fourCount 42 22 ∧ (∀ r, r ≤ 43 → fourCount 42 r < 2^dC)

/-- Exact integer form of lo/scale ≤ log₂(x)/2^k < hi/scale for a positive count and scale. -/
def StageEnclosure (scale lo hi k x : Nat) : Prop :=
  2^(lo * 2^k) ≤ x^scale ∧ x^scale < 2^(hi * 2^k)

theorem P_counts_all_optimal_paths (p n : Nat) (hp : 3 ≤ p) :
    ∃ L : List (List (State n)), L.Nodup ∧ L.length = P p n ∧
      ∀ xs, xs ∈ L ↔ finishes p (fun _ => 0) xs ∧
        ∀ ys : List (State n), finishes p (fun _ => 0) ys → xs.length ≤ ys.length := by
  sorry

theorem P_pos (p n : Nat) (hp : 3 ≤ p) : 0 < P p n := by
  sorry

theorem optimal_count_by_cut {p n k l : Nat} (hp : 3 ≤ p)
    (h : shortest p n (k + l)) (us : List (State n)) (hd : us.Nodup)
    (hall : ∀ t : State n, (∀ i, t i < p) → t ∈ us) :
    P p n = viaSum p k l (fun _ => 0) us := by
  sorry

theorem P_ge_three_segments {p n i j k : Nat} (h : shortest p n (i + j + k))
    (u v : State n) :
    segment p i (fun _ => 0) u * segment p j u v * ways p k v ≤ P p n := by
  sorry

theorem stage_bounds (f : Nat → Nat) (J d : Nat)
    (step : ∀ i, J ≤ i → f i ^ 2 ≤ f (i+1) ∧ f (i+1) ≤ 2^(4 * (i+1)^3) * f i ^ 2)
    (bits : 2^(d-1) ≤ f J ∧ f J < 2^d) (k : Nat) (hk : J ≤ k) :
    2^((d-1) * 2^(k-J)) ≤ f k ∧ f k < 2^((d + stageTail J) * 2^(k-J)) := by
  sorry

theorem four_stage_enclosures (step : ∀ j, 42 ≤ j → FourStep j)
    (bits : FourBits 4169821264014 10122118733640) (k : Nat) (hk : 42 ≤ k) :
    StageEnclosure (10^9) 948107586 948107665 k (fourLeft k) ∧
    StageEnclosure (10^9) 2301503339 2301503418 k (fourMax k) := by
  sorry

theorem four_interior_enclosure (step : ∀ m, 42 ≤ m → FourStep m)
    (bits : FourBits 4169821264014 10122118733640)
    {k r : Nat} (hl : 22 ≤ r) (hr : 21 ≤ k+1-r) :
    StageEnclosure (10^9) 2301503339 2301503418 k (fourCount k r) := by
  sorry

end Hanoi
end
