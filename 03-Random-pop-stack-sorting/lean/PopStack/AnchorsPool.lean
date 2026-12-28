module

public import PopStack.AnchorsTracks
import Mathlib.Data.Set.Finite.Basic

/-!
# A finite witness pool from initial data

The pool includes labels from the enlarged interval and labels initially
farther left that will ever enter it. It can be constructed before
choosing any of the backward paths, with no bound on their starting times.
-/
@[expose] public section
namespace PopStack

open Finset

namespace Tracks

variable {x : ℕ → ℤ → ℝ} (p : Tracks x)

/-- A settled label stays at the site from some time onwards and is
larger than its left neighbor at arbitrarily late rows. -/
def Settled (i o : ℤ) : Prop :=
  (∃ t, ∀ s ≥ t, p.pos s o = i) ∧
  (∀ t, ∃ s ≥ t, x s (i-1) < x s i)

theorem settled_injective {S : Finset ℤ} {o : ℤ → ℤ}
    (h : ∀ i ∈ S, p.Settled i (o i)) : Set.InjOn o S := by
  intro i hi j hj heq
  obtain ⟨n,hn⟩ := (h i hi).1
  obtain ⟨m,hm⟩ := (h j hj).1
  have hh := hn (max n m) (le_max_left _ _)
  rw [heq, hm _ (le_max_right _ _)] at hh
  exact hh.symm

/-- Tracking does not depend on the threshold. -/
private theorem same_positions {y : ℕ → ℤ → ℝ} (h : y = x) :
    ∃ q : Tracks y, q.pos = p.pos := by
  subst y
  exact ⟨p,rfl⟩

theorem settled_stop {w : ThresholdLine} {i o : ℤ} (h : p.Settled i o)
    (hx : w.x = x) (hq : x 0 o ≤ w.q) (t : ℕ) :
    ∃ s ≥ t, p.pos s o = i ∧ w.stopped s i := by
  obtain ⟨n,hn⟩ := h.1
  obtain ⟨s,hs,ha⟩ := h.2 (max t n)
  have he := hn s (by omega)
  refine ⟨s, by omega, he, ?_⟩
  unfold ThresholdLine.stopped
  rw [hx]
  refine ⟨ha, ?_⟩
  rwa [← he, p.labels]

theorem settled_anchor {w : ThresholdLine} {i o : ℤ} {K : ℕ} (h : p.Settled i o)
    (hx : w.x = x) (hq : x 0 o ≤ w.q) (good : w.GoodCut K i) : w.Anchor K i := by
  refine ⟨good, fun t => ?_⟩
  obtain ⟨s,hs,_,hb⟩ := p.settled_stop h hx hq t
  exact ⟨s,hs,hb⟩

variable {w : ThresholdLine} (q : Tracks w.x)

/-- An eventually constant label is precisely a settled origin. The
extra left-ascent condition in Settled follows from temporal exclusion. -/
theorem settled_iff (i : ℤ) (y : ℝ) :
    (∃ n, ∀ t ≥ n, w.x t i = y) ↔ ∃ o, q.Settled i o ∧ w.x 0 o = y := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨o,ho⟩ := q.full n i
    have h0 : w.x 0 o = y := by rw [← q.labels n o, ho, hn n le_rfl]
    refine ⟨o, ⟨⟨n,?_⟩,?_⟩, h0⟩
    · intro t ht
      apply q.distinct t
      rw [q.labels,h0,hn t ht]
    · intro t
      by_cases h : w.down t (i-1)
      · exact ⟨t+1,by omega,by simpa using w.inactive h⟩
      · exact ⟨t,le_rfl,by simpa using w.up_of_not_down h⟩
  · rintro ⟨o,⟨⟨n,hn⟩,_⟩,ho⟩
    exact ⟨n,fun t ht => by rw [← hn t ht,q.labels,ho]⟩

/-- Position c is the cut preceding the enlarged interval and r its
right endpoint. The lower limit a includes the probe band. -/
theorem finite_pool {K : ℕ} {c r : ℤ} (left : w.GoodCut K (c-1))
    (here : w.GoodCut K c) (a : ℝ)
    (first : ∀ z ≤ c, q.pos 1 z ≤ c+K) :
    ∃ Z : Finset ℤ,
      Z.card ≤ ((Ioc c r).filter fun z => a < w.x 0 z ∧ w.x 0 z ≤ w.q).card + (3*K+4) ∧
      (∀ z, z ≤ r → a < w.x 0 z → w.x 0 z ≤ w.q → (∃ t, c < q.pos t z) → z ∈ Z) := by
  let U : Set ℤ := {z | z ≤ r ∧ a < w.x 0 z ∧ w.x 0 z ≤ w.q ∧ ∃ t, c < q.pos t z}
  let B := ((Ioc c r).filter fun z => a < w.x 0 z ∧ w.x 0 z ≤ w.q).card + (3*K+4)
  have hb (Z : Finset ℤ) (hh : (Z : Set ℤ) ⊆ U) : Z.card ≤ B :=
    q.pool_size left here a Z (fun _ hz => hh hz) (fun z _ => first z)
  have hfin : U.Finite := by
    by_contra hi
    obtain ⟨Z,hz,he⟩ := Set.Infinite.exists_subset_card_eq hi (B+1)
    have := hb Z hz
    omega
  obtain ⟨Z,hZ⟩ := hfin.exists_finset
  refine ⟨Z,hb Z (fun z hz => (hZ z).mp hz),?_⟩
  exact fun z hr ha hq he => (hZ z).mpr ⟨hr,ha,hq,he⟩

/-- The local initial estimates on a possibly enlarged window. In
particular, the number of potential witnesses is estimated at time zero.
The threshold-specific hypotheses concern only the initial heights. -/
def Favorable (K : ℕ) (sites : Finset ℤ) (o : ℤ → ℤ) (budget : ℝ) : Prop :=
  ∃ (c r : ℤ) (a b : ℝ) (Y : Finset ℤ),
    w.GoodCut K (c-1) ∧ w.GoodCut K c ∧
    (∀ z ≤ c, q.pos 1 z ≤ c + K) ∧
    (∀ y ∈ Y, y ≤ q.pos 1 y + K) ∧ 12*K < Y.card ∧
    (∀ y ∈ Y, y ≤ r ∧ a < w.x 0 y ∧ w.x 0 y ≤ b) ∧
    ((((Ioc c r).filter fun z => a < w.x 0 z ∧ w.x 0 z ≤ w.q).card + (3*K+4) : ℕ) : ℝ)
        ≤ budget ∧
    (∀ i ∈ sites, c < i-K ∧ (∀ y ∈ Y, i < y) ∧
      b < w.x 0 (o i) ∧ w.x 0 (o i) ≤ w.q ∧
      ∃ v : ThresholdLine, v.x = w.x ∧ v.q = w.x 0 (o i) ∧ v.GoodCut K i)

/-- The actual trajectories, initial count bounds, and permanence imply
the trace certificate. The classification into near and distant origins
uses no conditioning or independence assumption. -/
theorem probe_data {K : ℕ} {S : Finset ℤ} {o : ℤ → ℤ} {B : ℝ}
    (fixed : ∀ i ∈ S, q.Settled i (o i)) (h : q.Favorable K S o B) :
    ProbeData K S B := by
  obtain ⟨c,r,a,b,Y,hl,hc,hd,hfirst,hmany,hY,hbudget,hsite⟩ := h
  obtain ⟨Z,hZ,hcover⟩ := q.finite_pool (r := r) hl hc a hd
  have hzb : (Z.card : ℝ) ≤ B := (Nat.cast_le.mpr hZ).trans hbudget
  let far := S.filter fun i => r < o i
  have hnear : ((S \ far).card : ℝ) ≤ B := by
    apply le_trans _ hzb
    apply Nat.cast_le.mpr
    have hinj := (q.settled_injective fixed).mono
      (show ((S \ far : Finset ℤ) : Set ℤ) ⊆ S from fun _ h => (mem_sdiff.mp h).1)
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hg,_,hb,hq,_⟩ := hsite i hs
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < Y.card)
    obtain ⟨t,ht⟩ := (fixed i hs).1
    exact hcover _ (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hs,h⟩))
      ((hY y hy).2.1.trans_le (hY y hy).2.2 |>.trans hb) hq
      ⟨t, by rw [ht t le_rfl]; omega⟩
  refine q.data_of_stops hnear hzb hmany hY hcover hfirst ?_
  intro i hi
  obtain ⟨hs,hr⟩ := mem_filter.mp hi
  obtain ⟨hg,hy,hb,hq,v,hx,he,hgood⟩ := hsite i hs
  obtain ⟨p,hp⟩ := q.same_positions hx
  obtain ⟨t,_,ht,hstop⟩ := q.settled_stop (fixed i hs) hx he.ge 0
  exact ⟨hg,hy,v,p,t,o i,hx,hp,hr,by rwa [hp],by rw [he,hx],
    by rwa [he],by rwa [he],hgood,hstop⟩

theorem coarse_bound {K : ℕ} {S : Finset ℤ} {o : ℤ → ℤ} {B : ℝ}
    (fixed : ∀ i ∈ S, q.Settled i (o i)) (h : q.Favorable K S o B) :
    (S.card : ℝ) ≤ (2*K+3)*B :=
  (q.probe_data fixed h).bound

private theorem stabilized {S : Finset ℤ} {o : ℤ → ℤ}
    (h : ∀ i ∈ S, p.Settled i (o i)) :
    ∃ n : ℕ, ∀ i ∈ S, p.pos (2*n) (o i) = i := by
  classical
  have hu (i : ℤ) : ∃ n, i ∈ S → ∀ t ≥ n, p.pos t (o i) = i := by
    by_cases hi : i ∈ S
    · obtain ⟨n,hn⟩ := (h i hi).1
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0,fun hh => (hi hh).elim⟩
  let f := fun i => (hu i).choose
  refine ⟨S.sum f,fun i hi => (hu i).choose_spec hi _ ?_⟩
  have hs : (hu i).choose ≤ S.sum f := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
  omega

/-- A late row contains every settled point of the slice in the band.
Other sites need not have stabilized. -/
private theorem late_count {S : Finset ℤ} {o : ℤ → ℤ} {u v : ThresholdLine}
    (hu : u.x = x) (hv : v.x = x) (hle : u.q ≤ v.q)
    (fixed : ∀ i ∈ S, p.Settled i (o i) ∧ u.q < x 0 (o i) ∧ x 0 (o i) ≤ v.q)
    (l r : ℤ) : ∃ n : ℕ, (S ∩ Ioc l r).card + u.lowCount (2*n) l r ≤
      v.lowCount (2*n) l r := by
  obtain ⟨n,hn⟩ := p.stabilized (S := S) (o := o) (fun i hi => (fixed i hi).1)
  have hband {i : ℤ} (hi : i ∈ S) :
      u.q < x (2*n) i ∧ x (2*n) i ≤ v.q := by
    have hh := (fixed i hi).2
    rw [← p.labels (2*n) (o i),hn i hi] at hh
    exact hh
  refine ⟨n,?_⟩
  unfold ThresholdLine.lowCount
  rw [hu,hv]
  have hd : Disjoint (S ∩ Ioc l r) ((Ioc l r).filter fun i => x (2*n) i ≤ u.q) := by
    rw [disjoint_left]
    intro i hi hj
    exact not_lt_of_ge (mem_filter.mp hj).2 (hband (mem_inter.mp hi).1).1
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun i hi => ?_
  rcases mem_union.mp hi with hs | hm
  · exact mem_filter.mpr ⟨(mem_inter.mp hs).2,(hband (mem_inter.mp hs).1).2⟩
  · exact mem_filter.mpr ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.trans hle⟩

private theorem earlier {S : ℕ → Finset ℤ} {j : ℕ} {i : ℤ} (hi : i ∈ prefixSites S j) :
    ∃ a < j, i ∈ S a := by
  induction j with
  | zero => simp [prefixSites] at hi
  | succ j ih =>
    rw [prefixSites] at hi
    rcases mem_union.mp hi with ha | ha
    · obtain ⟨a,hm,hb⟩ := ih ha
      exact ⟨a,by omega,hb⟩
    · exact ⟨j,by omega,ha⟩

/-- A family of settled sites split into consecutive threshold intervals.
These are input-side bounds on counts and on the first reversal. There
are no assumptions on the cardinality of any collection of settled sites. -/
structure SliceSource (S : ℕ → Finset ℤ) (W : Finset ℤ) (k K : ℕ) (γ C E : ℝ)
    (v : ℕ → ThresholdLine) (o : ℤ → ℤ) : Prop where
  interval : ∃ l r, W = Icc l r
  nonneg : 0 ≤ γ ∧ 0 ≤ C ∧ 0 ≤ E
  positive : 1 ≤ K
  same : ∀ j ≤ k, (v j).x = x
  ordered : ∀ a j, a ≤ j → j ≤ k → (v a).q ≤ (v j).q
  good : ∀ j ≤ k, ∀ i ∈ W, (v j).GoodCut K i
  contained : ∀ j < k, S j ⊆ W
  labels : ∀ j < k, ∀ i ∈ S j, p.Settled i (o i) ∧
    (v j).q < x 0 (o i) ∧ x 0 (o i) ≤ (v (j+1)).q
  initial : ∀ j < k, ∀ l ∈ W, ∀ r ∈ W, l ≤ r →
    ((v (j+1)).lowCount 0 l r : ℝ) - (v j).lowCount 0 l r ≤ γ * (Ioc l r).card + E
  windows : ∀ j < k, ∀ l r, l ≤ r → Icc l r ⊆ W →
    ∃ (u : ThresholdLine) (q : Tracks u.x), u.x = x ∧ q.pos = p.pos ∧
      q.Favorable K (S j ∩ Icc l r) o (C * (γ * (Icc l r).card + K))

/-- Construct the hypotheses of the hull argument from the initial
counts and true trajectories. In particular, mass inequalities are
needed only for endpoints hit by earlier slices. -/
theorem slice_data {S : ℕ → Finset ℤ} {W : Finset ℤ} {k K : ℕ} {γ C E : ℝ}
    {v : ℕ → ThresholdLine} {o : ℤ → ℤ}
    (h : p.SliceSource S W k K γ C E v o) : SliceData S W k K γ C E := by
  have old (j : ℕ) (hj : j < k) (i : ℤ) (hi : i ∈ prefixSites S j) :
      i ∈ W ∧ p.Settled i (o i) ∧ x 0 (o i) ≤ (v j).q := by
    obtain ⟨a,ha,hm⟩ := earlier hi
    have hak := ha.trans hj
    obtain ⟨hf,_,hq⟩ := h.labels a hak i hm
    exact ⟨h.contained a hak hm, hf, hq.trans (h.ordered (a+1) j ha hj.le)⟩
  refine ⟨h.interval, h.nonneg, h.contained, ?_, ?_, ?_⟩
  · intro j hj
    rw [disjoint_left]
    intro i hi hp
    exact not_lt_of_ge (old j hj i hp).2.2 (h.labels j hj i hi).2.1
  · intro j hj l hl r hr hlr
    obtain ⟨hwl,hfl,hql⟩ := old j hj l hl
    obtain ⟨hwr,hfr,hqr⟩ := old j hj r hr
    have hu := h.same j hj.le
    have hv := h.same (j+1) hj
    have hle := h.ordered j (j+1) (by omega) hj
    obtain ⟨n,hn⟩ := p.late_count hu hv hle (h.labels j hj) l r
    exact (v j).endpoint_mass (v (j+1)) h.positive hlr
      (p.settled_anchor hfl hu hql (h.good j hj.le l hwl))
      (p.settled_anchor hfr hu hqr (h.good j hj.le r hwr))
      (p.settled_anchor hfl hv (hql.trans hle) (h.good (j+1) hj l hwl))
      (p.settled_anchor hfr hv (hqr.trans hle) (h.good (j+1) hj r hwr))
      (h.initial j hj l hwl r hwr hlr) hn
  · intro j hj l r hlr hw
    obtain ⟨u,qu,hx,hp,hfav⟩ := h.windows j hj l r hlr hw
    apply qu.probe_data _ hfav
    intro i hi
    have hs := (h.labels j hj i (mem_inter.mp hi).1).1
    unfold Settled
    rw [hp,hx]
    exact hs

/-- End-to-end estimate for the deterministic counting part of the
stationary-label argument. -/
theorem settled_count {S : ℕ → Finset ℤ} {W : Finset ℤ} {k K : ℕ} {γ C E : ℝ}
    {v : ℕ → ThresholdLine} {o : ℤ → ℤ}
    (h : p.SliceSource S W k K γ C E v o) :
    ((prefixSites S k).card : ℝ) ≤
      k*(γ*W.card + E + 8*K) + (2*K+3)*C*(γ*W.card + 2*k*K) :=
  slicing_bound (p.slice_data h)

end Tracks
end PopStack
end
