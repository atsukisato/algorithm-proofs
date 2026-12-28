module

public import HalfSelection.NetworkExtra
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

/-!
# From sparse compaction to exact half selection

The first pass leaves few ones on the left and equally few zeros on the
right. Apply the compactor and its dual in parallel. The two groups of
still undecided wires together form a smaller balanced instance.
-/

@[expose] public section
namespace HalfSelection

/-- A compactor fixes at least half of its outputs at zero on sparse inputs.
Charge the logarithmic term only for the outputs fixed in this step. -/
def Compacts (L : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k s : ℕ, k ≤ N ∧ N ≤ 2 * k ∧ s ≤ k * (Nat.log 2 N + 1) + N ∧
    ∃ f : (Fin N → Bool) → (Fin k ⊕ Fin (N - k)) → Bool,
      Net s f ∧ ∀ x, wt x ≤ N / L → ∀ i, f x (.inl i) = false

/-- The linear budget pays for the initial matchings and for both
compactors' overheads, since at least half the wires leave the recursion. -/
private theorem finish_cost {n k s : ℕ} (m : ℕ) (hk : k ≤ n) (hn : n ≤ 2 * k)
    (hs : s ≤ k * (Nat.log 2 n + 1) + n) :
    m * n + (s + s) + 2 * (n - k) * (Nat.log 2 (2 * (n - k)) + (m + 3)) ≤
      2 * n * (Nat.log 2 (2 * n) + (m + 3)) := by
  have ht : s ≤ k * (Nat.log 2 (2 * n) + 1) + 2 * k :=
    hs.trans (Nat.add_le_add (Nat.mul_le_mul_left k
      (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) hn)
  have hr : Nat.log 2 (2 * (n - k)) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
  refine le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left m hn) (Nat.add_le_add ht ht))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr _))) ?_
  calc
    _ = 2 * (n - k + k) * (Nat.log 2 (2 * n) + (m + 3)) := by ring
    _ ≤ _ := by rw [Nat.sub_add_cancel hk]

private abbrev Halves (n : ℕ) := Fin n ⊕ Fin n

/-- Expose the decided halves and the shorter recursion as separate bundles. -/
private theorem fix_halves {n k L s t : ℕ}
    {a : (Halves n → Bool) → Halves n → Bool}
    (ha : Net t a) (ha' : ∀ x, wt x = n → wt (a x ∘ Sum.inl) ≤ n / L)
    {b : (Fin n → Bool) → (Fin k ⊕ Fin (n - k)) → Bool}
    (hb : Net s b) (hb' : ∀ x, wt x ≤ n / L → ∀ i, b x (.inl i) = false) :
    ∃ g : (Halves n → Bool) → (Halves k ⊕ Halves (n - k)) → Bool,
      Net (t + (s + s)) g ∧ ∀ x, wt x = n → ∀ i,
        g x (.inl (.inl i)) = false ∧ g x (.inl (.inr i)) = true := by
  let e := Equiv.sumSumSumComm (Fin k) (Fin k) (Fin (n - k)) (Fin (n - k))
  refine ⟨_, (ha.seq (hb.par hb.dual)).seq (Net.relabel e), ?_⟩
  intro x hx i
  have hw := (ha.wt_eq x).trans hx
  rw [wt_sum] at hw
  have hneg := wt_not (a x ∘ Sum.inr)
  rw [Fintype.card_fin] at hneg
  have hl := ha' x hx
  have hr : wt (fun j => !(a x (.inr j))) ≤ n / L := by
    change wt (fun j => !((a x ∘ Sum.inr) j)) ≤ n / L
    omega
  refine ⟨hb' _ hl i, ?_⟩
  change (!b (fun j => !(a x (.inr j))) (.inl i)) = true
  rw [hb' _ hr i]
  rfl

private theorem balanced_remainder {n k : ℕ}
    (x : Halves k ⊕ Halves (n - k) → Bool) (hx : wt x = n)
    (h : ∀ i, x (.inl (.inl i)) = false ∧ x (.inl (.inr i)) = true) :
    wt (x ∘ Sum.inr) = n - k := by
  have hl : (x ∘ Sum.inl) ∘ Sum.inl = fun _ => false := funext fun i => (h i).1
  have hr : (x ∘ Sum.inl) ∘ Sum.inr = fun _ => true := funext fun i => (h i).2
  have hdec : wt (x ∘ Sum.inl) = k := by
    rw [wt_sum, hl, hr]
    simp [wt]
  rw [wt_sum, hdec] at hx
  omega

/-- Combine two already decided groups with the result of the recursion. -/
private theorem combine_halves {n k s t : ℕ} (hk : k ≤ n)
    {g : (Halves n → Bool) → (Halves k ⊕ Halves (n - k)) → Bool}
    (hg : Net s g) (hg' : ∀ x, wt x = n → ∀ i,
      g x (.inl (.inl i)) = false ∧ g x (.inl (.inr i)) = true)
    {f : (Halves (n - k) → Bool) → Halves (n - k) → Bool}
    (hf : Net t f) (hf' : ∀ x, wt x = n - k → ∀ i,
      f x (.inl i) = false ∧ f x (.inr i) = true) :
    ∃ w : (Halves n → Bool) → Halves n → Bool, Net (s + t) w ∧
      ∀ x, wt x = n → ∀ i, w x (.inl i) = false ∧ w x (.inr i) = true := by
  let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (Fintype.equivFinOfCardEq (by simp [Nat.add_sub_of_le hk])).symm
  let r := (e.sumCongr e).trans
    (Equiv.sumSumSumComm (Fin k) (Fin (n - k)) (Fin k) (Fin (n - k)))
  have hw := (hg.seq ((Net.id (Halves k)).par hf)).seq (Net.relabel r)
  refine ⟨_, hw.weaken (by simp), ?_⟩
  intro x hx i
  have hdec := hg' x hx
  have hrec := hf' _ (balanced_remainder (g x) ((hg.wt_eq x).trans hx) hdec)
  change Sum.elim (g x ∘ Sum.inl) (f (g x ∘ Sum.inr)) (r (.inl i)) = false ∧
    Sum.elim (g x ∘ Sum.inl) (f (g x ∘ Sum.inr)) (r (.inr i)) = true
  simp only [r, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  cases e i with
  | inl a => exact hdec a
  | inr a => exact hrec a

/-- A sparse compactor and a constant-size family of initial matchings give
the leading constant one in the comparator count for half selection. -/
theorem finish {L : ℕ} (_hL : 0 < L) (hc : Compacts L)
    (hm : ∃ m : ℕ, ∀ n : ℕ, ∃ σ : Fin m → Equiv.Perm (Fin n),
      ∀ A B : Finset (Fin n), n / L < A.card → n / L < B.card →
        ∃ j a, a ∈ A ∧ σ j a ∈ B) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ f : (Fin n ⊕ Fin n → Bool) → (Fin n ⊕ Fin n) → Bool,
      Net ((2 * n) * (Nat.log 2 (2 * n) + C)) f ∧
        ∀ x, wt x = n → ∀ i, f x (.inl i) = false ∧ f x (.inr i) = true := by
  obtain ⟨m, hm⟩ := hm
  refine ⟨m + 3, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨_, (Net.id (Halves 0)).weaken (Nat.zero_le _), fun _ _ i => Fin.elim0 i⟩
    obtain ⟨σ, hσ⟩ := hm n
    obtain ⟨a, ha, ha'⟩ := exists_reduce σ hσ
    rw [Fintype.card_fin] at ha ha'
    obtain ⟨k, s, hk, hn, hs, b, hb, hb'⟩ := hc n
    obtain ⟨g, hg, hg'⟩ := fix_halves ha ha' hb hb'
    obtain ⟨f, hf, hf'⟩ := ih (n - k) (by omega)
    obtain ⟨w, hw, hw'⟩ := combine_halves hk hg hg' hf hf'
    exact ⟨w, hw.weaken (finish_cost m hk hn hs), hw'⟩

end HalfSelection
