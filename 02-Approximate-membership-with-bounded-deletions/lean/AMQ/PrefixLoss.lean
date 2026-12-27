module

public import AMQ.BlockLoss
public import AMQ.Reveal

@[expose] public section

/-!
# Loss at a fixed exposed prefix

Shuffle the old keys outside the deletion block. Draw two independent
posterior samples conditional on the same context and the same ordered
prefix. The first sample supplies the update, the second the new old set.
No exposed label can be discarded.
-/

namespace AMQ.Law

noncomputable section
open scoped Classical
open Finset Real

variable {Ω α A : Type} [Fintype Ω] (p : Law Ω) {M d : ℕ}
    {Y : Ω → Finset α} (hY : ∀ x, (Y x).card = M) (C : Ω → A)

abbrev PrefixPair (j : ℕ) := Pair (prefixData hY C j)

def prefixPair (j : ℕ) : Law (PrefixPair hY C j) :=
  (p.shuffle M).pair (prefixData hY C j)

variable [DecidableEq α] (W : Ω → Fin d → α) (S : Ω → Finset α)
    (safe : A → (Fin d → α) → Finset α)

/-- The conditional population still containing the reserved block. -/
def prefixR (j : ℕ) (z : Shuffled Ω M) :=
  S z.1 \ ((order hY z).take j).toFinset

/-- Number of rejected labels from the complete redrawn set, in expectation. -/
def prefixLoss (j : ℕ) : ℝ :=
  (p.prefixPair hY C j).avg (fun v =>
    ((S v.right.1 \ safe (C v.left.1) (W v.left.1)).card : ℝ))

omit [Fintype Ω] in
theorem prefix_subset (j : ℕ) (z : Shuffled Ω M) :
    ((order hY z).take j).toFinset ⊆ Y z.1 := by
  intro a ha
  exact (mem_order hY).mp (List.mem_of_mem_take (List.mem_toFinset.mp ha))

omit [Fintype Ω] in
theorem prefixR_card (hS : ∀ i, (S i).card = M+d) (hy : ∀ i, Y i = S i \ univ.image (W i))
    (j : ℕ) (hj : j ≤ M) (z : Shuffled Ω M) : (prefixR hY S j z).card = M-j+d := by
  have hs : ((order hY z).take j).toFinset ⊆ S z.1 :=
    (prefix_subset hY j z).trans (by rw [hy]; exact sdiff_subset)
  rw [prefixR, card_sdiff_of_subset hs, hS, List.toFinset_card_of_nodup
    (order_nodup hY z).take, List.length_take, order_length, min_eq_left hj]
  omega

omit [Fintype Ω] in
theorem prefixR_block (hy : ∀ i, Y i = S i \ univ.image (W i))
    (hw : ∀ i a, W i a ∈ S i) (j : ℕ) (z : Shuffled Ω M) (a : Fin d) :
    W z.1 a ∈ prefixR hY S j z := by
  refine mem_sdiff.mpr ⟨hw _ _, fun h => ?_⟩
  have hm := prefix_subset hY j z h
  rw [hy] at hm
  exact (mem_sdiff.mp hm).2 (mem_image_of_mem _ (mem_univ a))

omit [Fintype Ω] in
theorem prefixR_tail (hy : ∀ i, Y i = S i \ univ.image (W i))
    (j : ℕ) (z : Shuffled Ω M) :
    Y z.1 \ ((order hY z).take j).toFinset =
      prefixR hY S j z \ univ.image (W z.1) := by
  rw [hy, prefixR]
  ext a
  simp only [mem_sdiff]
  tauto

omit [Fintype Ω] in
theorem prefix_kept (hsafe : ∀ i, Y i ⊆ safe (C i) (W i))
    (j : ℕ) (v : PrefixPair hY C j) :
    ((order hY v.right).take j).toFinset ⊆ safe (C v.left.1) (W v.left.1) := by
  have he := (Prod.mk.inj v.same).2
  rw [← he]
  exact (prefix_subset hY j v.left).trans (hsafe _)

theorem prefixLoss_eq (hsafe : ∀ i, Y i ⊆ safe (C i) (W i)) (j : ℕ) :
    p.prefixLoss hY C W S safe j =
      (p.shuffle M).blockLoss (prefixData hY C j) (fun z => W z.1)
        (prefixR hY S j) (fun c => safe c.1) := by
  unfold prefixLoss prefixPair blockLoss
  apply avg_congr
  intro v
  have h := prefix_kept hY C W safe hsafe j v
  dsimp only [prefixR,prefixData]
  congr 2
  ext a
  simp only [mem_sdiff]
  exact ⟨fun ha => ⟨⟨ha.1, fun hb => ha.2 (h hb)⟩,ha.2⟩,
    fun ha => ⟨ha.1.1,ha.2⟩⟩

/-- The next label is uniform on the remaining tail, even with the
ordered prefix and the reserved block known. -/
theorem prefix_uniform (j : ℕ) (hj : j < M) :
    (p.shuffle M).TailUniform (prefixData hY C j) (fun z => W z.1)
      (fun z => Y z.1 \ ((order hY z).take j).toFinset)
      (entry hY ⟨j,hj⟩) (M-j) := by
  intro f
  exact p.avg_entry hY ⟨j,hj⟩
    (fun i L a => f (C i,L) (W i) (Y i \ L.toFinset) a)

/-- Knowing the original population and the exposed prefix is equivalent
to knowing the remaining population and the same prefix. -/
theorem H_prefixR (hy : ∀ i, Y i = S i \ univ.image (W i)) (j : ℕ) :
    (p.shuffle M).H (fun z => W z.1) (fun z => (prefixData hY C j z,S z.1)) =
    (p.shuffle M).H (fun z => W z.1) (fun z => (prefixData hY C j z,prefixR hY S j z)) := by
  have restore (z : Shuffled Ω M) :
      prefixR hY S j z ∪ ((order hY z).take j).toFinset = S z.1 :=
    sdiff_union_of_subset ((prefix_subset hY j z).trans (by rw [hy]; exact sdiff_subset))
  refine (p.shuffle M).H_congr ?_ (fun _ _ _ => Iff.rfl)
  intro x y
  simp only [Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have h' := (Prod.mk.inj h).2
  constructor
  · intro he
    rw [prefixR, prefixR, he, h']
  · intro he
    rw [← restore x, ← restore y, he, h']

omit [DecidableEq α] in
theorem H_prefix_succ (j : ℕ) (hj : j < M) :
    (p.shuffle M).H (fun z => W z.1)
      (fun z => (prefixData hY C j z, entry hY ⟨j,hj⟩ z)) =
    (p.shuffle M).H (fun z => W z.1) (prefixData hY C (j+1)) := by
  refine (p.shuffle M).H_congr ?_ (fun _ _ _ => Iff.rfl)
  intro x y
  simp only [prefixData, order_succ hY _ j hj, List.append_singleton_inj,
    Prod.mk.injEq, and_assoc]

/-- Fixed-prefix removal inequality for the complete old set. The
logarithmic term charges the uncertainty in the reserved block after
observing both the old set and the prefix. -/
theorem prefix_loss (hS : ∀ i, (S i).card = M+d) (hy : ∀ i, Y i = S i \ univ.image (W i))
    (hw : ∀ i a, W i a ∈ S i) (hsafe : ∀ i, Y i ⊆ safe (C i) (W i))
    (j : ℕ) (hj : j < M) :
    p.prefixLoss hY C W S safe j ≤
      ((M : ℝ) - j) * ((p.shuffle M).H (fun z => W z.1) (prefixData hY C j) -
        (p.shuffle M).H (fun z => W z.1) (prefixData hY C (j+1))) +
      (d * log ((M : ℝ) + d - j) -
        (p.shuffle M).H (fun z => W z.1) (fun z => (prefixData hY C j z,S z.1))) +
      d * (exp 1 - 1) / ((M : ℝ) + d - j) * p.prefixLoss hY C W S safe j := by
  have h := (p.shuffle M).pair_block_loss (prefixData hY C j) (fun z => W z.1)
    (prefixR hY S j) (fun c => safe c.1)
    (fun z => Y z.1 \ ((order hY z).take j).toFinset) (entry hY ⟨j,hj⟩)
    (Nat.sub_pos_of_lt hj) (prefixR_card hY W S hS hy j hj.le)
    (prefixR_block hY W S hy hw j) (prefixR_tail hY W S hy j)
    (entry_remaining hY ⟨j,hj⟩) (fun z => sdiff_subset.trans (hsafe z.1))
    (p.prefix_uniform hY C W j hj)
  rw [← p.prefixLoss_eq hY C W S safe hsafe j, p.H_prefix_succ hY C W j hj,
    ← p.H_prefixR hY C W S hy j, Nat.cast_sub hj.le,
    show (M : ℝ) - j + d = M + (d : ℝ) - j by ring] at h
  exact h

end
end AMQ.Law
