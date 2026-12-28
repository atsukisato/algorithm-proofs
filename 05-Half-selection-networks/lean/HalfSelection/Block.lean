module

public import HalfSelection.Network
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Truncated polar blocks

Group the low outputs of one matching into one subblock and the high outputs
into another. A certificate for a one on the low side needs both members of
each indicated pair. On the high side there is a choice of two. Limit the run
of high steps between low steps to keep the family of certificates small.
-/

@[expose] public section
namespace HalfSelection

open Finset

variable {α ι : Type}

/-- Each indicated AND expands into a pair of distinct inputs. -/
private theorem lift_and (e : α × Bool ≃ ι) (C : Finset (Finset α)) (k : ℕ)
    (h : ∀ s ∈ C, s.card = k) :
    ∃ D : Finset (Finset ι), D.card ≤ C.card ∧ (∀ t ∈ D, t.card = k * 2) ∧
      ∀ (x : ι → Bool) (s : Finset α), s ∈ C →
        (∀ a ∈ s, (x (e (a, false)) && x (e (a, true))) = true) →
        ∃ t ∈ D, ∀ i ∈ t, x i = true := by
  classical
  let lift := fun s : Finset α => (s ×ˢ (univ : Finset Bool)).map e.toEmbedding
  refine ⟨C.image lift, card_image_le, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    simp only [lift, card_map, card_product, card_univ, Fintype.card_bool, h s hs]
  · intro x s hs hx
    refine ⟨lift s, mem_image_of_mem _ hs, ?_⟩
    intro i hi
    obtain ⟨⟨a, b⟩, ha, rfl⟩ := mem_map.mp hi
    have hab := Bool.and_eq_true_iff.mp (hx a (mem_product.mp ha).1)
    cases b
    · exact hab.1
    · exact hab.2

/-- A choice of one member of each indicated pair lifts an OR certificate.
There are at most two choices per index, independently for the count. -/
private theorem lift_or (e : α × Bool ≃ ι) (C : Finset (Finset α)) (k : ℕ)
    (h : ∀ s ∈ C, s.card = k) :
    ∃ D : Finset (Finset ι), D.card ≤ C.card * 2 ^ k ∧ (∀ t ∈ D, t.card = k) ∧
      ∀ (x : ι → Bool) (s : Finset α), s ∈ C →
        (∀ a ∈ s, (x (e (a, false)) || x (e (a, true))) = true) →
        ∃ t ∈ D, ∀ i ∈ t, x i = true := by
  classical
  let emb := fun (s : Finset α) (q : ↥s → Bool) =>
    (⟨fun a => e (a.val, q a), fun _ _ he =>
      Subtype.ext (congrArg Prod.fst (e.injective he))⟩ : ↥s ↪ ι)
  let lift := fun (s : Finset α) (q : ↥s → Bool) => univ.map (emb s q)
  let choices := fun s : Finset α => univ.image (lift s)
  refine ⟨C.biUnion choices, ?_, ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _s ∈ C, 2 ^ k := by
        refine sum_le_sum fun s hs => card_image_le.trans ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h s hs]
      _ = C.card * 2 ^ k := by simp
  · intro t ht
    obtain ⟨s, hs, hq⟩ := mem_biUnion.mp ht
    obtain ⟨q, _, rfl⟩ := mem_image.mp hq
    simp only [lift, card_map, card_univ, Fintype.card_coe, h s hs]
  · intro x s hs hx
    let q := fun a : ↥s => x (e (a.val, true))
    refine ⟨lift s q, mem_biUnion.mpr ⟨s, hs, mem_image_of_mem _ (mem_univ q)⟩, ?_⟩
    intro i hi
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    change x (e (a.val, x (e (a.val, true)))) = true
    have ha := hx a.val a.property
    cases hb : x (e (a.val, true)) with
    | true => exact hb
    | false => simpa [hb] using ha

/-- Charge an AND branch to the next power of two in the threshold.
A run of high branches of length `v` incurs a cost of `2^v` in this bound. -/
private theorem bad_step (d j r v m n : ℕ)
    (hm : 2 ^ d * (m * 2 ^ r) ≤
      2 ^ j * 3 ^ d * 2 ^ r + 2 ^ d * 2 ^ d * (d + 2 ^ 0))
    (hn : 2 ^ d * (n * 2 ^ r) ≤
      2 ^ (j+1) * 3 ^ d * 2 ^ r + 2 ^ d * 2 ^ d * (d + 2 ^ (v+1))) :
    2 ^ (d+1) * ((m+n) * 2 ^ r) ≤
      2 ^ (j+1) * 3 ^ (d+1) * 2 ^ r + 2 ^ (d+1) * 2 ^ (d+1) * (d+1 + 2 ^ v) := by
  refine le_trans (le_of_eq ?_) ((Nat.mul_le_mul_left 2 (Nat.add_le_add hm hn)).trans ?_)
  · rw [pow_succ]
    ring
  · apply le_of_le_of_eq (Nat.le_add_right _ (2 * (2 ^ d * 2 ^ d)))
    simp only [pow_succ, pow_zero]
    ring

/-- Paying for the binary choices on the high branch uses up exactly one
unit of the remaining run budget `b+1`. -/
private theorem cert_step (d j r b m n : ℕ)
    (hm : m ≤ 2 ^ (d + (r+r) * 2 ^ j))
    (hn : n ≤ 2 ^ (d + (b+r) * 2 ^ (j+1))) :
    m + n * 2 ^ 2 ^ (j+1) ≤ 2 ^ (d+1 + (b+1+r) * 2 ^ (j+1)) := by
  let a := d + (b+1+r) * 2 ^ (j+1)
  have hm' : m ≤ 2 ^ a := by
    refine hm.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left ?_ _))
    calc
      _ = r * 2 ^ (j+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hn' : n * 2 ^ 2 ^ (j+1) ≤ 2 ^ a := by
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    rw [← pow_add]
    congr 1
    unfold a
    ring
  refine (Nat.add_le_add hm' hn').trans_eq ?_
  rw [← Nat.mul_two, ← pow_succ]
  congr 1
  unfold a
  omega

/-- Parameters are remaining depth, required low steps, run limit,
remaining high steps, and high steps already used in this run. -/
private def PolarBlock (d j r b v : ℕ) (ι : Type) [Fintype ι] : Prop :=
  ∃ (f : (ι → Bool) → ι → Bool) (bad : Finset ι) (cert : Finset (Finset ι)),
    Net (2 ^ d * j) f ∧
    2 ^ d * (bad.card * 2 ^ r) ≤
      2 ^ j * 3 ^ d * 2 ^ r + 2 ^ d * 2 ^ d * (d + 2 ^ v) ∧
    cert.card ≤ 2 ^ (d + (b + r) * 2 ^ j) ∧
    (∀ s ∈ cert, s.card = 2 ^ j) ∧
    ∀ (x : ι → Bool) (i : ι), i ∉ bad → f x i = true →
      ∃ s ∈ cert, ∀ a ∈ s, x a = true

private theorem discard (d j r b v : ℕ) (ι : Type) [Fintype ι]
    (h : Fintype.card ι = 2 ^ d) (hs : d = 0 ∨ v = r) : PolarBlock d j r b v ι := by
  refine ⟨_, univ, ∅, (Net.id ι).weaken (Nat.zero_le _), ?_, by simp, by simp, by simp⟩
  rw [card_univ, h]
  rcases hs with rfl | rfl
  · apply le_trans _ (Nat.le_add_right _ _)
    simp only [pow_zero, one_mul, mul_one]
    simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ r) (Nat.one_le_pow j 2 (by decide))
  · apply le_trans _ (Nat.le_add_left _ _)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private theorem reached (d r b v : ℕ) (ι : Type) [Fintype ι]
    (h : Fintype.card ι = 2 ^ d) : PolarBlock d 0 r b v ι := by
  classical
  let cert := univ.image (fun i : ι => ({i} : Finset ι))
  refine ⟨_, ∅, cert, (Net.id ι).weaken (Nat.zero_le _), by simp, ?_, ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, h]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    simp
  · intro x i _ hi
    exact ⟨{i}, mem_image_of_mem _ (mem_univ i), by simpa using hi⟩

/-- Place a full matching and send low and high outputs to separate bundles. -/
private theorem split_pairs [Fintype α] [Fintype ι] (e : α × Bool ≃ ι) :
    Net (Fintype.card α) (fun x : ι → Bool =>
      Sum.elim (fun a => x (e (a, false)) && x (e (a, true)))
        (fun a => x (e (a, false)) || x (e (a, true)))) := by
  let p := (Equiv.boolProdEquivSum α).symm.trans (Equiv.prodComm Bool α)
  have h := ((Net.relabel e).seq (Net.cmp.copies α)).seq (Net.relabel p)
  simp only [Nat.mul_one, Nat.zero_add, Nat.add_zero] at h
  convert h using 1
  funext x i
  cases i <;> rfl

private theorem polar_step (d j r b v : ℕ) (ι : Type) [Fintype ι]
    (h : Fintype.card ι = 2 ^ (d+1))
    (low : PolarBlock d j r r 0 (Fin (2 ^ d)))
    (high : PolarBlock d (j+1) r b (v+1) (Fin (2 ^ d))) :
    PolarBlock (d+1) (j+1) r (b+1) v ι := by
  classical
  let A := Fin (2 ^ d)
  let e : A × Bool ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_bool, h, pow_succ, Fintype.card_fin])
  let p : A ⊕ A ≃ ι := ((Equiv.boolProdEquivSum A).symm.trans
    (Equiv.prodComm Bool A)).trans e
  obtain ⟨f, S, C, hf, hS, hC, hsC, hwC⟩ := low
  obtain ⟨g, T, D, hg, hT, hD, hsD, hwD⟩ := high
  obtain ⟨L, hL, hsL, hwL⟩ := lift_and e C _ hsC
  obtain ⟨H, hH, hsH, hwH⟩ := lift_or e D _ hsD
  have hnet := ((split_pairs e).seq (hf.par hg)).seq (Net.relabel p.symm)
  refine ⟨_, (S.disjSum T).map p.toEmbedding, L ∪ H, hnet.weaken ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin, pow_succ]
    exact le_of_eq (by ring)
  · rw [card_map, card_disjSum]
    exact bad_step d j r v _ _ hS hT
  · exact (card_union_le L H).trans
      ((Nat.add_le_add hL hH).trans (cert_step d j r b _ _ hC hD))
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · exact (hsL s hs).trans (pow_succ 2 j).symm
    · exact hsH s hs
  · intro x i hi hx
    have hmem : p.symm i ∉ S.disjSum T := by
      intro hsi
      apply hi
      exact mem_map.mpr ⟨_, hsi, p.apply_symm_apply i⟩
    let xl := fun a => x (e (a, false)) && x (e (a, true))
    let xh := fun a => x (e (a, false)) || x (e (a, true))
    change Sum.elim (f xl) (g xh) (p.symm i) = true at hx
    cases he : p.symm i with
    | inl a =>
      rw [he] at hmem hx
      obtain ⟨s, hs, hw⟩ := hwC xl a (mt inl_mem_disjSum.mpr hmem) hx
      obtain ⟨t, ht, hw'⟩ := hwL x s hs hw
      exact ⟨t, mem_union_left H ht, hw'⟩
    | inr a =>
      rw [he] at hmem hx
      obtain ⟨s, hs, hw⟩ := hwD xh a (mt inr_mem_disjSum.mpr hmem) hx
      obtain ⟨t, ht, hw'⟩ := hwH x s hs hw
      exact ⟨t, mem_union_right L ht, hw'⟩

private theorem exists_polar (d j r b v : ℕ) (ι : Type) [Fintype ι]
    (h : Fintype.card ι = 2 ^ d) (hb : b + v = r) : PolarBlock d j r b v ι := by
  induction d generalizing j b v ι with
  | zero => exact discard _ _ _ _ _ _ h (.inl rfl)
  | succ d ih =>
    cases j with
    | zero => exact reached _ _ _ _ _ h
    | succ j =>
      cases b with
      | zero => exact discard _ _ _ _ _ _ h (.inr (by omega))
      | succ b =>
        exact polar_step d j r b v ι h
          (ih j r 0 _ (Fintype.card_fin _) rfl)
          (ih (j+1) b (v+1) _ (Fintype.card_fin _) (by omega))

/-- A block of size `16^j` using at most `j` comparisons per wire on average.
Every retained one has a certificate of `2^j` distinct input ones. The same
family of certificates and the same discarded positions work for all inputs. -/
theorem exists_block (j r : ℕ) (ι : Type) [Fintype ι]
    (h : Fintype.card ι = 2 ^ (4*j)) :
    ∃ (f : (ι → Bool) → ι → Bool) (bad : Finset ι) (cert : Finset (Finset ι)),
      Net (2 ^ (4*j) * j) f ∧
      bad.card * 2 ^ r ≤ 11 ^ j * 2 ^ r + 2 ^ (4*j) * (4*j + 1) ∧
      cert.card ≤ 2 ^ (4*j + 2*r * 2 ^ j) ∧
      (∀ s ∈ cert, s.card = 2 ^ j) ∧
      ∀ (x : ι → Bool) (i : ι), i ∉ bad → f x i = true →
        ∃ s ∈ cert, ∀ a ∈ s, x a = true := by
  obtain ⟨f, bad, cert, hf, hb, hc, hs, hw⟩ := exists_polar (4*j) j r r 0 ι h rfl
  refine ⟨f, bad, cert, hf, ?_, by rw [two_mul]; exact hc, hs, hw⟩
  have htail : 2 ^ j * 3 ^ (4*j) ≤ 2 ^ (4*j) * 11 ^ j := by
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (4*j))
  refine hb.trans ?_
  rw [Nat.mul_add (2 ^ (4*j)) (11 ^ j * 2 ^ r), pow_zero, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ htail) _

end HalfSelection
