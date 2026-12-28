module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting sites near the endpoint of a stationary band

The inputs to the counting lemmas are local transition bounds on probe sets,
a unique cut for each crossing pair, and finite estimates on the two pieces
of a growing interval. No independence between the chosen intervals and the
values at their sites is required.
-/

@[expose] public section

namespace PopStack

open Finset

section Crossing

variable {α β : Type*}

/-- Possible final sites of a trace which used probe y and some witness z
in the pool. The cut of the crossing belongs to the last K+1 positions. -/
def crossingSites (pool : Finset β) (cut : α → β → ℤ) (K : ℕ) (y : α) : Finset ℤ :=
  pool.biUnion fun z => (range (K+1)).image fun d : ℕ => cut y z + d

theorem crossingSites_card (pool : Finset β) (cut : α → β → ℤ) (K : ℕ) (y : α) :
    (crossingSites pool cut K y).card ≤ pool.card * (K+1) := by
  apply card_biUnion_le_card_mul
  intro z _
  exact card_image_le.trans (card_range _).le

/-- A path read forward. Its state is the set of probes on the left.
The initial reversal can bring in at most K probes. An ordinary step brings in
at most five new probes. A vertical two-row step brings in probes only by
using a crossing from the pool. The natural number counts ordinary steps. -/
inductive ProbeTrace (pool : Finset β) (cut : α → β → ℤ) (K : ℕ) (i : ℤ) :
    Finset α → ℕ → Prop where
  | initial {s : Finset α} (size : s.card ≤ K) : ProbeTrace pool cut K i s 0
  | ordinary {s t : Finset α} {h : ℕ} (previous : ProbeTrace pool cut K i s h)
      (few : ∃ e : Finset α, e.card ≤ 5 ∧ ∀ y ∈ t, y ∉ s → y ∈ e) :
      ProbeTrace pool cut K i t (h+1)
  | vertical {s t : Finset α} {h : ℕ} (previous : ProbeTrace pool cut K i s h)
      (pivot : ∀ y ∈ t, y ∉ s → ∃ z ∈ pool, cut y z ≤ i ∧ i ≤ cut y z + K) :
      ProbeTrace pool cut K i t h

/-- Retain only probes which cannot have a crossing in the required window.
Their number is bounded independently of the number of vertical steps. -/
theorem ProbeTrace.exceptions {pool : Finset β} {cut : α → β → ℤ} {K h : ℕ}
    {i : ℤ} {s : Finset α} (path : ProbeTrace pool cut K i s h) :
    (s.filter (fun y => i ∉ crossingSites pool cut K y)).card ≤ K + 5*h := by
  classical
  induction path with
  | initial size => exact (card_filter_le ..).trans (by omega)
  | @ordinary u v h _ few ih =>
    obtain ⟨e, he, hinclude⟩ := few
    let bad := fun y => i ∉ crossingSites pool cut K y
    have hsub : v.filter bad ⊆ u.filter bad ∪ e := by
      intro y hy
      obtain ⟨hv, hb⟩ := mem_filter.mp hy
      by_cases hu : y ∈ u
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, hb⟩)
      · exact mem_union_right _ (hinclude y hv hu)
    refine (card_le_card hsub).trans ((card_union_le ..).trans ?_)
    change (u.filter bad).card ≤ K + 5*h at ih
    omega
  | @vertical u v h _ pivot ih =>
    refine le_trans (card_le_card ?_) ih
    intro y hy
    obtain ⟨hv, hb⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_, hb⟩
    by_contra hu
    obtain ⟨z, hz, hl, hr⟩ := pivot y hv hu
    apply hb
    refine mem_biUnion.mpr ⟨z, hz, mem_image.mpr ⟨(i - cut y z).toNat, ?_, ?_⟩⟩
    · exact mem_range.mpr (by omega)
    · omega

/-- Each successful (site, probe) incidence uses a (probe, witness, offset)
triple. A single crossing cut per ordered pair suffices. No thinning to a
separated subset of sites is needed. -/
theorem crossing_count (far : Finset ℤ) (probes : Finset α) (pool : Finset β)
    (cut : α → β → ℤ) (K : ℕ)
    (paths : ∀ i ∈ far, ∃ h ≤ K, ProbeTrace pool cut K i probes h) :
    far.card * (probes.card - 6*K) ≤ probes.card * (pool.card * (K+1)) := by
  let hit := fun i y => i ∈ crossingSites pool cut K y
  calc
    _ = ∑ _i ∈ far, (probes.card - 6*K) := by simp
    _ ≤ ∑ i ∈ far, ∑ y ∈ probes, if hit i y then 1 else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h, hh, hp⟩ := paths i hi
      have hb : (probes.filter (fun y => ¬hit i y)).card ≤ K + 5*h := hp.exceptions
      have ht := card_filter_add_card_filter_not (s := probes) (hit i)
      rw [sum_boole, Nat.cast_id]
      change probes.card - 6*K ≤ (probes.filter (hit i)).card
      omega
    _ = ∑ y ∈ probes, ∑ i ∈ far, if hit i y then 1 else 0 := sum_comm
    _ ≤ ∑ _y ∈ probes, pool.card * (K+1) := by
      refine sum_le_sum fun y _ => ?_
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card fun _ h => (mem_filter.mp h).2).trans
        (crossingSites_card pool cut K y)
    _ = _ := by simp

/-- With at least twice the maximum exceptional count of probes, the far
sites are controlled by the witness pool up to a factor 2(K+1). -/
theorem far_sites_le (far : Finset ℤ) (probes : Finset α) (pool : Finset β)
    (cut : α → β → ℤ) (K : ℕ)
    (paths : ∀ i ∈ far, ∃ h ≤ K, ProbeTrace pool cut K i probes h)
    (many : 12*K < probes.card) :
    far.card ≤ 2 * (pool.card * (K+1)) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < probes.card by omega)
  calc
    _ ≤ 2 * (probes.card - 6*K) * far.card := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (far.card * (probes.card - 6*K)) := by ring
    _ ≤ 2 * (probes.card * (pool.card * (K+1))) :=
      Nat.mul_le_mul_left 2 (crossing_count far probes pool cut K paths)
    _ = _ := by ring

end Crossing

/-- Label identities can be indexed by their integer origins. The distant
sites are covered by traces. The other sites and the candidate witnesses
have separate upper bounds. This allows using an enlarged interval when
the original interval was short. -/
def ProbeData (K : ℕ) (sites : Finset ℤ) (budget : ℝ) : Prop :=
  ∃ (far probes pool : Finset ℤ) (cut : ℤ → ℤ → ℤ),
    ((sites \ far).card : ℝ) ≤ budget ∧
    (pool.card : ℝ) ≤ budget ∧
    12*K < probes.card ∧
    ∀ i ∈ far, ∃ h ≤ K, ProbeTrace pool cut K i probes h

theorem ProbeData.bound {K : ℕ} {sites : Finset ℤ} {budget : ℝ}
    (data : ProbeData K sites budget) :
    (sites.card : ℝ) ≤ (2*K + 3) * budget := by
  obtain ⟨far, probes, pool, cut, hn, hz, hp, paths⟩ := data
  have ht := (card_le_card_sdiff_add_card (s := sites) (t := far)).trans
    (add_le_add_right (far_sites_le far probes pool cut K paths hp) _)
  calc
    _ ≤ ((sites \ far).card : ℝ) + 2 * (pool.card * ((K:ℝ) + 1)) := by exact_mod_cast ht
    _ ≤ budget + 2 * (budget * ((K:ℝ) + 1)) :=
      add_le_add hn (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hz (by positivity)) (by positivity))
    _ = _ := by ring

/-- Counts for a slice at two thresholds and two times. The shortfall
difference at each threshold equals the initial count minus the final
count. Each of the four endpoint shortfalls is bounded in absolute
value by 2K. -/
def EndpointMass (K m : ℕ) (budget : ℝ) : Prop :=
  ∃ (a b a' b' : ℕ) (dl dr el er : ℤ),
    (b : ℝ) - a ≤ budget ∧ m + a' ≤ b' ∧
    dr - dl = (a : ℤ) - a' ∧ er - el = (b : ℤ) - b' ∧
    -2 * (K : ℤ) ≤ dl ∧ dl ≤ 2 * (K : ℤ) ∧
    -2 * (K : ℤ) ≤ dr ∧ dr ≤ 2 * (K : ℤ) ∧
    -2 * (K : ℤ) ≤ el ∧ el ≤ 2 * (K : ℤ) ∧
    -2 * (K : ℤ) ≤ er ∧ er ≤ 2 * (K : ℤ)

theorem EndpointMass.bound {K m : ℕ} {budget : ℝ} (flow : EndpointMass K m budget) :
    (m : ℝ) ≤ budget + 8*K := by
  obtain ⟨a, b, a', b', dl, dr, el, er, h, hf, ha, hb, hdl, hdu, hrl, hru,
    hel, heu, herl, heru⟩ := flow
  have hm : m + a ≤ b + 8*K := by omega
  have hm' : (m : ℝ) + a ≤ b + 8*(K : ℝ) := by exact_mod_cast hm
  linarith only [hm', h]

/-- Sites with label in one of the first j slices, indexed from zero. -/
def prefixSites (S : ℕ → Finset ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | j+1 => prefixSites S j ∪ S j

/-- The smallest integer interval containing a finite set of positions. -/
def siteHull (A : Finset ℤ) : Finset ℤ :=
  if h : A.Nonempty then Icc (A.min' h) (A.max' h) else ∅

theorem subset_siteHull (A : Finset ℤ) : A ⊆ siteHull A := by
  intro x hx
  have ha : A.Nonempty := ⟨x, hx⟩
  rw [siteHull, dite_eq_left ha]
  exact mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩

theorem siteHull_minimal {A : Finset ℤ} {l r : ℤ}
    (h : A ⊆ Icc l r) : siteHull A ⊆ Icc l r := by
  unfold siteHull
  split
  · rename_i hA
    intro x hx
    obtain ⟨hl, hr⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨((mem_Icc.mp (h (min'_mem A hA))).1).trans hl,
      hr.trans (mem_Icc.mp (h (max'_mem A hA))).2⟩
  · exact empty_subset _

private theorem hull_interval (A : Finset ℤ) : ∃ l r, siteHull A = Icc l r := by
  unfold siteHull
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨1, 0, (Icc_eq_empty_of_lt (by decide)).symm⟩

theorem siteHull_mono {A B : Finset ℤ} (h : A ⊆ B) : siteHull A ⊆ siteHull B := by
  obtain ⟨l, r, eq⟩ := hull_interval B
  have h' : A ⊆ siteHull B := h.trans (subset_siteHull B)
  rw [eq] at h' ⊢
  exact siteHull_minimal h'

/-- The difference of two nested hulls consists of at most two intervals. -/
private theorem hull_parts {A B : Finset ℤ} (h : A ⊆ B) :
    ∃ l r u v : ℤ, siteHull B \ siteHull A = Icc l r ∪ Icc u v ∧
      Disjoint (Icc l r) (Icc u v) := by
  obtain ⟨l, r, hB⟩ := hull_interval B
  by_cases ha : A.Nonempty
  · let a := A.min' ha
    let b := A.max' ha
    have heq : siteHull A = Icc a b := dite_eq_left ha
    have hab : a ≤ b := min'_le_max' A ha
    have hl : l ≤ a := (mem_Icc.mp (hB ▸ subset_siteHull B (h (min'_mem A ha)) :
      a ∈ Icc l r)).1
    have hr : b ≤ r := (mem_Icc.mp (hB ▸ subset_siteHull B (h (max'_mem A ha)) :
      b ∈ Icc l r)).2
    refine ⟨l, a-1, b+1, r, ?_, ?_⟩
    · rw [heq, hB]
      ext x
      simp only [mem_sdiff, mem_Icc, mem_union]
      omega
    · rw [disjoint_left]
      intro x hx hy
      simp only [mem_Icc] at hx hy
      omega
  · have heq : siteHull A = ∅ := dite_eq_right ha
    refine ⟨l, r, 1, 0, ?_, ?_⟩
    · simp [heq, hB]
    · rw [disjoint_left]
      intro x _ hx
      rw [mem_Icc] at hx
      omega

/-- Local inputs for the slicing argument. They quantify over intervals
before the hulls are chosen. The mass budget includes only the uniform
initial fluctuation E, not the endpoint loss. -/
structure SliceData (S : ℕ → Finset ℤ) (W : Finset ℤ) (k K : ℕ) (γ C E : ℝ) : Prop where
  interval : ∃ l r, W = Icc l r
  nonneg : 0 ≤ γ ∧ 0 ≤ C ∧ 0 ≤ E
  contained : ∀ j < k, S j ⊆ W
  fresh : ∀ j < k, Disjoint (S j) (prefixSites S j)
  mass : ∀ j < k, ∀ l ∈ prefixSites S j, ∀ r ∈ prefixSites S j, l ≤ r →
    EndpointMass K (S j ∩ Ioc l r).card (γ * (Ioc l r).card + E)
  probes : ∀ j < k, ∀ l r, l ≤ r → Icc l r ⊆ W →
    ProbeData K (S j ∩ Icc l r) (C * (γ * (Icc l r).card + K))

namespace SliceData

variable {S : ℕ → Finset ℤ} {W : Finset ℤ} {k K : ℕ} {γ C E : ℝ}
  (data : SliceData S W k K γ C E)

include data

theorem hull_subset {j : ℕ} (hj : j ≤ k) : siteHull (prefixSites S j) ⊆ W := by
  have hp : prefixSites S j ⊆ W := by
    induction j with
    | zero => exact empty_subset _
    | succ n ih =>
      rw [prefixSites]
      exact union_subset (ih (by omega)) (data.contained n hj)
  obtain ⟨l, r, hw⟩ := data.interval
  rw [hw] at hp ⊢
  exact siteHull_minimal hp

/-- A slice contributes at most its ordinary density plus the error
inside the previous hull, since both endpoints belong to earlier slices. -/
theorem interior {j : ℕ} (hj : j < k) :
    ((S j ∩ siteHull (prefixSites S j)).card : ℝ) ≤ γ * W.card + E + 8*K := by
  obtain ⟨hg, _, he⟩ := data.nonneg
  let A := prefixSites S j
  by_cases ha : A.Nonempty
  · let l := A.min' ha
    let r := A.max' ha
    have hh : siteHull (prefixSites S j) = Icc l r := dite_eq_left ha
    have hleft : l ∈ prefixSites S j := min'_mem A ha
    have hright : r ∈ prefixSites S j := max'_mem A ha
    have hmiss : l ∉ S j := fun h => disjoint_left.mp (data.fresh j hj) h hleft
    have hsub : Ioc l r ⊆ W := by
      apply Subset.trans _ (data.hull_subset hj.le)
      rw [hh]
      intro x hx
      exact mem_Icc.mpr ⟨(mem_Ioc.mp hx).1.le, (mem_Ioc.mp hx).2⟩
    have eq : S j ∩ siteHull (prefixSites S j) = S j ∩ Ioc l r := by
      rw [hh]
      ext x
      simp only [mem_inter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨hx, hx1, hx2⟩
        have hne : x ≠ l := by rintro rfl; exact hmiss hx
        exact ⟨hx, by omega, hx2⟩
      · rintro ⟨hx, hx1, hx2⟩
        exact ⟨hx, hx1.le, hx2⟩
    rw [eq]
    have hmass := data.mass j hj l hleft r hright (min'_le_max' A ha)
    have hsize : ((Ioc l r).card : ℝ) ≤ W.card := by exact_mod_cast card_le_card hsub
    exact hmass.bound.trans (add_le_add_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hsize hg) _) _)
  · have hh : siteHull (prefixSites S j) = ∅ := dite_eq_right ha
    rw [hh, inter_empty, card_empty, Nat.cast_zero]
    positivity

private theorem part {j : ℕ} (hj : j < k) (l r : ℤ) (hw : Icc l r ⊆ W) :
    ((S j ∩ Icc l r).card : ℝ) ≤ (2*K+3)*C*(γ * (Icc l r).card + K) := by
  by_cases hlr : l ≤ r
  · rw [mul_assoc (2*K+3 : ℝ)]
    exact (data.probes j hj l r hlr hw).bound
  · obtain ⟨hg, hc, _⟩ := data.nonneg
    rw [Icc_eq_empty hlr, inter_empty, card_empty, Nat.cast_zero]
    positivity

/-- The coarse factor is paid only on the added positions. The constant
part of the budget is paid at most twice, once on each side. -/
theorem exterior {j : ℕ} (hj : j < k) :
    ((S j \ siteHull (prefixSites S j)).card : ℝ) ≤
      (2*K+3)*C*(γ * (siteHull (prefixSites S (j+1)) \ siteHull (prefixSites S j)).card +
        2*K) := by
  let A := prefixSites S j
  let B := prefixSites S (j+1)
  have hAB : A ⊆ B := subset_union_left
  have hSB : S j ⊆ siteHull B := subset_union_right.trans (subset_siteHull B)
  obtain ⟨l, r, u, v, heq, hd⟩ := hull_parts hAB
  have hunion : Icc l r ∪ Icc u v ⊆ W := by
    rw [← heq]
    exact sdiff_subset.trans (data.hull_subset hj)
  have hsub : S j \ siteHull A ⊆ (S j ∩ Icc l r) ∪ (S j ∩ Icc u v) := by
    intro x hx
    obtain ⟨hs, hA⟩ := mem_sdiff.mp hx
    have hm : x ∈ siteHull B \ siteHull A := mem_sdiff.mpr ⟨hSB hs, hA⟩
    rw [heq] at hm
    rcases mem_union.mp hm with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hs, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hs, h⟩)
  have hu : ((S j \ siteHull A).card : ℝ) ≤
      (S j ∩ Icc l r).card + ((S j ∩ Icc u v).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
  change ((S j \ siteHull A).card : ℝ) ≤
    (2*K+3)*C*(γ * (siteHull B \ siteHull A).card + 2*K)
  rw [heq, card_union_of_disjoint hd, Nat.cast_add]
  refine hu.trans ((add_le_add (data.part hj l r (subset_union_left.trans hunion))
    (data.part hj u v (subset_union_right.trans hunion))).trans ?_)
  exact le_of_eq (by ring)

end SliceData

/-- Summing the coarse estimate over the full window for each slice would
lose a factor k. The intermediate bound charges the hull length only
once. The proof uses no probabilistic or asymptotic assumptions. -/
theorem slicing_bound {S : ℕ → Finset ℤ} {W : Finset ℤ} {k K : ℕ} {γ C E : ℝ}
    (data : SliceData S W k K γ C E) :
    ((prefixSites S k).card : ℝ) ≤
      k*(γ*W.card + E + 8*K) + (2*K+3)*C*(γ*W.card + 2*k*K) := by
  have prefixBound (j : ℕ) (hj : j ≤ k) :
      ((prefixSites S j).card : ℝ) ≤ j*(γ*W.card + E + 8*K) +
        (2*K+3)*C*(γ*(siteHull (prefixSites S j)).card + 2*j*K) := by
    induction j with
    | zero => simp [prefixSites, siteHull]
    | succ j ih =>
      let A := prefixSites S j
      let B := prefixSites S (j+1)
      have hAB : A ⊆ B := subset_union_left
      have hcard : (B.card : ℝ) ≤ (A.card : ℝ) +
          (((S j ∩ siteHull A).card : ℝ) + ((S j \ siteHull A).card : ℝ)) := by
        have hu : B.card ≤ A.card + (S j).card := card_union_le A (S j)
        conv_rhs at hu => rw [← card_inter_add_card_sdiff (S j) (siteHull A)]
        exact_mod_cast hu
      have hdiff : ((siteHull B \ siteHull A).card : ℝ) + (siteHull A).card =
          (siteHull B).card := by
        exact_mod_cast card_sdiff_add_card_eq_card (siteHull_mono hAB)
      have hi := data.interior (j := j) hj
      have he := data.exterior (j := j) hj
      refine hcard.trans ((add_le_add (ih (by omega)) (add_le_add hi he)).trans ?_)
      rw [Nat.cast_add, Nat.cast_one]
      have hh := congrArg (fun x : ℝ => (2*(K:ℝ)+3)*C*γ*x) hdiff
      dsimp only [A, B] at hh
      linarith only [hh]
  obtain ⟨hg, hc, _⟩ := data.nonneg
  have hw : ((siteHull (prefixSites S k)).card : ℝ) ≤ W.card := by
    exact_mod_cast card_le_card (data.hull_subset le_rfl)
  exact (prefixBound k le_rfl).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hw hg) _) (by positivity)) _)

end PopStack
end
