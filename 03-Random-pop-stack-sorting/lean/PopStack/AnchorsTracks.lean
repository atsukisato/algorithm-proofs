module

public import PopStack.Anchors
public import PopStack.AnchorsPaths

/-!
# From actual backward paths to the counting witnesses

Index labels by their origins. Distinct labels and a bijective position
map on each row let us follow them through the run reversals. The crossing
cut below is a function of the ordered pair alone, even when the paths for
different sites are built using different thresholds.
-/
@[expose] public section

namespace PopStack

open Finset

/-- The positions of initial labels in each row, starting at the identity. -/
structure Tracks (x : ℕ → ℤ → ℝ) where
  pos : ℕ → ℤ → ℤ
  start : ∀ y, pos 0 y = y
  labels : ∀ t y, x t (pos t y) = x 0 y
  distinct : ∀ t, Function.Injective (x t)
  full : ∀ t i, ∃ y, pos t y = i

namespace Tracks

variable {x : ℕ → ℤ → ℝ} (p : Tracks x)

/-- A smaller probe y crosses the larger witness z at cut c. -/
def meets (y z : ℤ) (t : ℕ) (c : ℤ) : Prop :=
  p.pos t y = c+1 ∧ p.pos t z = c ∧ x 0 y < x 0 z

noncomputable def crossingCut (y z : ℤ) : ℤ := by
  classical
  exact if h : ∃ c, ∃ t, p.meets y z t c then h.choose else 0

variable {w : ThresholdLine} (q : Tracks w.x)

theorem position_injective (t : ℕ) : Function.Injective (q.pos t) := by
  intro i j h
  apply q.distinct 0
  rw [← q.labels t i, ← q.labels t j, h]

theorem moves {t : ℕ} {l r y : ℤ} (h : LineRun (w.x t) l r)
    (hl : l ≤ q.pos t y) (hr : q.pos t y ≤ r) :
    q.pos (t+1) y = l+r-q.pos t y := by
  apply q.distinct (t+1)
  rw [w.flip t l r (l+r-q.pos t y) h (by omega) (by omega),
    show l+r-(l+r-q.pos t y) = q.pos t y by omega, q.labels, q.labels]

theorem stays_right {t : ℕ} {y c : ℤ} (ha : w.x t c < w.x t (c+1)) (hp : c < q.pos t y) :
    c < q.pos (t+1) y := by
  obtain ⟨l,r,h,hl,hr⟩ := w.cover t (q.pos t y)
  have hcl : c < l := by
    by_contra hn
    exact not_lt_of_ge ha.le (h.dec _ (by omega) (by omega))
  rw [q.moves h hl hr]
  omega

theorem ordered {s t : ℕ} {y z : ℤ} (h : s ≤ t) (hy : w.x 0 y < w.x 0 z)
    (hp : q.pos s y < q.pos s z) : q.pos t y < q.pos t z := by
  induction t, h using Nat.le_induction with
  | base => exact hp
  | succ t _ ih =>
    obtain ⟨l,r,hr,hl,hi⟩ := w.cover t (q.pos t y)
    have hz : r < q.pos t z := by
      by_contra hn
      have he := w.run_antitone hr hl ih.le (by omega)
      rw [q.labels, q.labels] at he
      exact not_lt_of_ge he hy
    have hnext := q.stays_right hr.right hz
    rw [q.moves hr hl hi]
    omega

theorem after_meeting {y z c : ℤ} {t : ℕ} (h : q.meets y z t c) :
    q.pos (t+1) y < q.pos (t+1) z := by
  obtain ⟨hy, hz, hlt⟩ := h
  obtain ⟨l,r,hr,hl,hi⟩ := w.cover t c
  have hcr : c < r := by
    by_contra hn
    have he : r = c := by omega
    subst r
    rw [← q.labels t y, ← q.labels t z, hy, hz] at hlt
    exact not_lt_of_ge hr.right.le hlt
  rw [q.moves (y := y) hr (by omega) (by omega),
    q.moves (y := z) hr (by omega) (by omega)]
  omega

/-- A given ordered pair can exchange positions at only one cut. -/
theorem meeting_cut {y z c : ℤ} {t : ℕ} (h : q.meets y z t c) :
    q.crossingCut y z = c := by
  have hx : ∃ d, ∃ s, q.meets y z s d := ⟨c, t, h⟩
  unfold crossingCut
  rw [dite_eq_left hx]
  obtain ⟨s, hs⟩ := hx.choose_spec
  rcases lt_trichotomy t s with hlt | he | hgt
  · have hn := q.ordered (s := t+1) (t := s) hlt h.2.2 (q.after_meeting h)
    rw [hs.1, hs.2.1] at hn
    omega
  · subst s
    exact hs.2.1.symm.trans h.2.1
  · have hn := q.ordered (s := s+1) (t := t) hgt h.2.2 (q.after_meeting hs)
    rw [h.1, h.2.1] at hn
    omega

def probesLeft (Y : Finset ℤ) (t : ℕ) (i : ℤ) : Finset ℤ :=
  Y.filter fun y => p.pos t y ≤ i

private theorem first_card {K s : ℕ} {i j : ℤ} {Y : Finset ℤ}
    (hs : s ≤ 1) (hj : j ≤ i)
    (starts : ∀ y ∈ Y, i < y)
    (first : ∀ y ∈ Y, y ≤ q.pos 1 y + K) :
    (q.probesLeft Y s j).card ≤ K := by
  have hsub : q.probesLeft Y s j ⊆ Ioc i (i+K) := by
    intro y hy
    obtain ⟨hm, hp⟩ := mem_filter.mp hy
    have hh := starts y hm
    have hf := first y hm
    refine mem_Ioc.mpr ⟨hh, ?_⟩
    rcases show s = 0 ∨ s = 1 by omega with h | h
    · rw [h, q.start] at hp
      omega
    · rw [h] at hp
      omega
  refine (card_le_card hsub).trans ?_
  rw [Int.card_Ioc]
  omega

private theorem ordinary_few {Y : Finset ℤ} {s : ℕ} {a b : ℤ} (speed : b ≤ a+3) :
    ∃ e : Finset ℤ, e.card ≤ 5 ∧ ∀ y ∈ q.probesLeft Y (s+2) b,
      y ∉ q.probesLeft Y (s+1) a → y ∈ e := by
  let e := Y.filter fun y => a < q.pos (s+1) y ∧ q.pos (s+1) y ≤ a+5
  refine ⟨e, ?_, ?_⟩
  · have hsub : e.image (q.pos (s+1)) ⊆ Ioc a (a+5) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_Ioc.mpr (mem_filter.mp hy).2
    rw [← card_image_of_injective e (q.position_injective (s+1))]
    refine (card_le_card hsub).trans ?_
    rw [Int.card_Ioc]
    omega
  intro y hy hn
  obtain ⟨hm,hp⟩ := mem_filter.mp hy
  have ha : a < q.pos (s+1) y := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  obtain ⟨l,r,hr,hl,hi⟩ := w.cover (s+1) (q.pos (s+1) y)
  have hs := w.short (by omega) hr
  have hmove := q.moves hr hl hi
  rw [show s+1+1 = s+2 by omega] at hmove
  exact mem_filter.mpr ⟨hm, ha, by omega⟩

/-- The pool only needs to cover smaller-origin witnesses that can reach
the left edge of the trace window. This allows distant immigrants to be
counted by the rightward crossing estimate. -/
def PoolCovers (K : ℕ) (i : ℤ) (Y Z : Finset ℤ) : Prop :=
  ∀ t y z, y ∈ Y → z < y → w.x 0 y < w.x 0 z → w.x 0 z ≤ w.q →
    i - K ≤ q.pos t z → z ∈ Z

private theorem vertical_hit {Y Z : Finset ℤ} {K s : ℕ} {a i : ℤ}
    (cov : q.PoolCovers K i Y Z) (hlo : i-K ≤ a) (hhi : a ≤ i)
    (hp : w.pivot s a) (y : ℤ) (hy : y ∈ q.probesLeft Y (s+2) a)
    (hn : y ∉ q.probesLeft Y s a) :
    ∃ z ∈ Z, q.crossingCut y z ≤ i ∧ i ≤ q.crossingCut y z + K := by
  obtain ⟨hm,hle⟩ := mem_filter.mp hy
  obtain ⟨_, hh, hr, _, hzq⟩ := hp
  have hy0 : a < q.pos s y := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have hy1 := q.stays_right (w.up_of_not_down hh) hy0
  have hy2 : q.pos (s+1) y = a+1 := by
    by_contra h
    have hx := q.stays_right hr.right (show a+1 < q.pos (s+1) y by omega)
    rw [show s+1+1 = s+2 by omega] at hx
    omega
  obtain ⟨z,hz⟩ := q.full (s+1) a
  have hlt : w.x 0 y < w.x 0 z := by
    rw [← q.labels (s+1) y, ← q.labels (s+1) z, hy2, hz]
    exact hr.dec a (by omega) (by omega)
  have hz0 : z < y := by
    by_contra h
    have hne : z ≠ y := fun e => (lt_irrefl _) (e ▸ hlt)
    have hold := q.ordered (s := 0) (t := s+1) (by omega) hlt (by
      rw [q.start, q.start]; omega)
    omega
  have hq : w.x 0 z ≤ w.q := by rwa [← q.labels (s+1) z, hz]
  have hc := cov (s+1) y z hm hz0 hlt hq (by omega)
  have he := q.meeting_cut (t := s+1) (y := y) (z := z) (c := a) ⟨hy2, hz, hlt⟩
  exact ⟨z, hc, by omega, by omega⟩

private theorem trace_prefix {Y Z : Finset ℤ} {K t : ℕ} {i j b : ℤ}
    (cov : q.PoolCovers K i Y Z) (starts : ∀ y ∈ Y, i < y)
    (first : ∀ y ∈ Y, y ≤ q.pos 1 y + K)
    (path : w.Path j t b) (hl : i-K ≤ j) (hr : b ≤ i) :
    j ≤ b ∧ ∃ h : ℕ, (h:ℤ) ≤ b-j ∧
      ProbeTrace Z q.crossingCut K i (q.probesLeft Y t b) h := by
  induction path with
  | initial early _ =>
    exact ⟨le_rfl, 0, by omega, .initial (q.first_card early hr starts first)⟩
  | ordinary _ move speed _ _ ih =>
    obtain ⟨ha,h,hh,ht⟩ := ih (by omega)
    exact ⟨by omega, h+1, by omega, .ordinary ht (q.ordinary_few speed)⟩
  | vertical _ hp _ _ ih =>
    obtain ⟨ha,h,hh,ht⟩ := ih hr
    exact ⟨ha, h, hh, .vertical ht (q.vertical_hit cov (by omega) hr hp)⟩

/-- The dynamical hypotheses of the double count follow from a stopped
site and bounds on initial data, the probe locations and the witness pool. -/
theorem probe_trace {Y Z : Finset ℤ} {K t : ℕ} {i : ℤ}
    (good : w.GoodCut K i) (stop : w.stopped t i)
    (cov : q.PoolCovers K i Y Z) (starts : ∀ y ∈ Y, i < y)
    (first : ∀ y ∈ Y, y ≤ q.pos 1 y + K)
    (finish : ∀ y ∈ Y, q.pos t y ≤ i) :
    ∃ h ≤ K, ProbeTrace Z q.crossingCut K i Y h := by
  obtain ⟨j, path⟩ := w.trace t i stop
  have hw := (w.trace_window good path).2.1
  obtain ⟨_,h,hh,ht⟩ := q.trace_prefix cov starts first path (by omega) le_rfl
  have he : q.probesLeft Y t i = Y := filter_true_of_mem finish
  rw [he] at ht
  exact ⟨h, by omega, ht⟩

private theorem first_departure {z c : ℤ}
    (h : q.pos 1 z ≤ c) (event : ∃ n, c < q.pos n z) (hz : z ≤ c) :
    ∃ s, 1 ≤ s ∧ q.pos s z ≤ c ∧ c < q.pos (s+1) z := by
  obtain ⟨n, hn⟩ := event
  induction n with
  | zero => rw [q.start] at hn; omega
  | succ n ih =>
    by_cases he : c < q.pos n z
    · exact ih he
    have hne : n ≠ 0 := by
      rintro rfl
      rw [zero_add] at hn
      omega
    exact ⟨n, by omega, by omega, hn⟩

private theorem exit_run {t : ℕ} {z c : ℤ} (ht : 1 ≤ t)
    (hl : q.pos t z ≤ c) (hr : c < q.pos (t+1) z) :
    ∃ r, LineRun (w.x t) (q.pos t z) r ∧ c < r := by
  obtain ⟨l,r,h,h1,h2⟩ := w.cover t (q.pos t z)
  have hs := w.short ht h
  rw [q.moves h h1 h2] at hr
  refine ⟨r, ?_, by omega⟩
  rwa [show q.pos t z = l by omega]

/-- A specified finite set of distinct low labels that ever reach the
right side of a cut is small. The first reversal can contribute K labels,
and after that a given step has at most one right-moving label at a cut. -/
theorem immigrants {K : ℕ} {c : ℤ} (left : w.GoodCut K (c-1))
    (here : w.GoodCut K c) (S : Finset ℤ)
    (entry : ∀ z ∈ S, z ≤ c ∧ w.x 0 z ≤ w.q ∧ (∃ n, c < q.pos n z))
    (first : ∀ z ∈ S, q.pos 1 z ≤ c + K) :
    S.card ≤ 3*K+4 := by
  classical
  let A := S.filter fun z => c < q.pos 1 z
  let B := S \ A
  have hA : A.card ≤ K := by
    have hsub : A.image (q.pos 1) ⊆ Ioc c (c+K) := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      obtain ⟨hm,hp⟩ := mem_filter.mp hz
      exact mem_Ioc.mpr ⟨hp, first z hm⟩
    rw [← card_image_of_injective A (q.position_injective 1)]
    refine (card_le_card hsub).trans ?_
    rw [Int.card_Ioc]
    omega
  have he (z : ℤ) : ∃ s, z ∈ B → 1 ≤ s ∧ q.pos s z ≤ c ∧ c < q.pos (s+1) z := by
    by_cases hz : z ∈ B
    · obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
      obtain ⟨h1,_,h3⟩ := entry z hm
      have h2 := le_of_not_gt (show ¬ c < q.pos 1 z from
        fun hc => hn (mem_filter.mpr ⟨hm,hc⟩))
      obtain ⟨s,hs⟩ := q.first_departure h2 h3 h1
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  let when_ := fun z => (he z).choose
  have hw (z : ℤ) (hz : z ∈ B) :
      1 ≤ when_ z ∧ q.pos (when_ z) z ≤ c ∧ c < q.pos (when_ z + 1) z :=
    (he z).choose_spec hz
  have hinj : Set.InjOn when_ B := by
    intro y hy z hz heq
    have h1 := hw y hy
    rw [heq] at h1
    have h2 := hw z hz
    obtain ⟨r,hr,hrc⟩ := q.exit_run h1.1 h1.2.1 h1.2.2
    obtain ⟨s,hs,hsc⟩ := q.exit_run h2.1 h2.2.1 h2.2.2
    apply q.position_injective (when_ z)
    rcases lt_trichotomy (q.pos (when_ z) y) (q.pos (when_ z) z) with h | h | h
    · have hd := hr.dec (q.pos (when_ z) z - 1) (by omega) (by omega)
      rw [sub_add_cancel] at hd
      exact (not_lt_of_ge hs.left.le hd).elim
    · exact h
    · have hd := hs.dec (q.pos (when_ z) y - 1) (by omega) (by omega)
      rw [sub_add_cancel] at hd
      exact (not_lt_of_ge hr.left.le hd).elim
  have hx : B.card ≤ 2*K+4 := by
    rw [← card_image_of_injOn hinj]
    apply w.right_crossing_bound left here
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨h1,h2,h3⟩ := hw z hz
    obtain ⟨r,hr,hrc⟩ := q.exit_run h1 h2 h3
    refine ⟨h1, q.pos (when_ z) z, r, hr, h2, hrc, ?_⟩
    rw [q.labels]
    exact (entry z (mem_sdiff.mp hz).1).2.1
  have hsum : B.card + A.card = S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

/-- Any finite pool of usable witnesses is bounded by the initial
extended interval count and the number of immigrants. -/
theorem pool_size {K : ℕ} {c r : ℤ} (left : w.GoodCut K (c-1))
    (here : w.GoodCut K c) (b : ℝ) (pool : Finset ℤ)
    (usable : ∀ z ∈ pool, z ≤ r ∧ b < w.x 0 z ∧ w.x 0 z ≤ w.q ∧ (∃ t, c < q.pos t z))
    (first : ∀ z ∈ pool, z ≤ c → q.pos 1 z ≤ c+K) :
    pool.card ≤ ((Ioc c r).filter fun z => b < w.x 0 z ∧ w.x 0 z ≤ w.q).card +
      (3*K+4) := by
  let A := pool.filter fun z => z ≤ c
  have ha : A.card ≤ 3*K+4 := by
    refine q.immigrants left here A ?_ ?_
    · intro z hz
      obtain ⟨hm, hle⟩ := mem_filter.mp hz
      exact ⟨hle, (usable z hm).2.2⟩
    · intro z hz
      obtain ⟨hm, hle⟩ := mem_filter.mp hz
      exact first z hm hle
  apply (card_le_card_sdiff_add_card (s := pool) (t := A)).trans
  refine add_le_add (card_le_card ?_) ha
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  obtain ⟨hr,hb,hq,_⟩ := usable z hm
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge fun he =>
    hn (mem_filter.mpr ⟨hm,he⟩), hr⟩, hb, hq⟩

private theorem same_cut {x' : ℕ → ℤ → ℝ} (p' : Tracks x')
    (hx : x' = x) (hp : p'.pos = p.pos) : p'.crossingCut = p.crossingCut := by
  subst x'
  cases p
  cases p'
  simp only at hp
  subst_vars
  rfl

/-- An operational input for the double count. The threshold at each
distant site is its own late label. The underlying trajectories and
positions must agree, although the height functions may differ. -/
theorem data_of_stops {K : ℕ} {c r : ℤ} {a b d budget : ℝ}
    {sites far Y Z : Finset ℤ}
    (near : ((sites \ far).card : ℝ) ≤ budget)
    (pool : (Z.card : ℝ) ≤ budget)
    (many : 12*K < Y.card)
    (probes : ∀ y ∈ Y, y ≤ r ∧ a < x 0 y ∧ x 0 y ≤ b)
    (covers : ∀ z, z ≤ r → a < x 0 z → x 0 z ≤ d → (∃ t, c < p.pos t z) → z ∈ Z)
    (first : ∀ y ∈ Y, y ≤ p.pos 1 y + K)
    (stops : ∀ i ∈ far, c < i-K ∧ (∀ y ∈ Y, i < y) ∧
      ∃ (w : ThresholdLine) (q : Tracks w.x) (t : ℕ) (o : ℤ),
        w.x = x ∧ q.pos = p.pos ∧ r < o ∧ q.pos t o = i ∧ w.q = w.x 0 o ∧
        b < w.q ∧ w.q ≤ d ∧ w.GoodCut K i ∧ w.stopped t i) :
    ProbeData K sites budget := by
  refine ⟨far, Y, Z, p.crossingCut, near, pool, many, ?_⟩
  intro i hi
  obtain ⟨hc,hs,w,q,t,o,hx,hp,ho,hpos,hq,hb,hd,hg,ht⟩ := stops i hi
  rw [← p.same_cut q hx hp]
  refine q.probe_trace hg ht ?_ hs ?_ ?_
  · intro s y z hy hz hyz hzu hzl
    obtain ⟨h1,h2,_⟩ := probes y hy
    rw [hx] at hyz hzu
    rw [hp] at hzl
    exact covers z (by omega) (h2.trans hyz) (hzu.trans hd) ⟨s, by omega⟩
  · rw [hp]
    exact first
  · intro y hy
    obtain ⟨h1,_,h2⟩ := probes y hy
    have he : w.x 0 y < w.x 0 o := by
      rw [← hq, hx]
      exact h2.trans_lt hb
    have hf := q.ordered (s := 0) (t := t) (by omega) he (by rw [q.start, q.start]; omega)
    omega

end Tracks

namespace ThresholdLine

variable (w : ThresholdLine)

/-- Population of low labels in the finite interval (l,r]. -/
noncomputable def lowCount (t : ℕ) (l r : ℤ) :=
  ((Ioc l r).filter fun y => w.x t y ≤ w.q).card

theorem height_count (t : ℕ) {l r : ℤ} (hlr : l ≤ r) :
    w.H t r - w.H t l = (w.lowCount t l r : ℤ) := by
  suffices aux : ∀ (n : ℕ) (b : ℤ), l ≤ b → b ≤ l+n →
      w.H t b - w.H t l = (w.lowCount t l b : ℤ) from
    aux (r-l).toNat r hlr (by omega)
  intro n
  induction n with
  | zero =>
    intro b hl hb
    rw [show b = l by omega]
    simp [lowCount]
  | succ n ih =>
    intro b hl hb
    by_cases he : b = l
    · rw [he]
      simp [lowCount]
    have hh := ih (b-1) (by omega) (by omega)
    have hi : Ioc l b = insert b (Ioc l (b-1)) := by
      ext x
      simp only [mem_Ioc, mem_insert]
      omega
    have hnot : b ∉ ((Ioc l (b-1)).filter fun y => w.x t y ≤ w.q) := by
      intro hm
      have hle := (mem_Ioc.mp (mem_filter.mp hm).1).2
      omega
    unfold lowCount at hh ⊢
    rw [w.diff t b, hi, filter_insert]
    by_cases hq : w.x t b ≤ w.q
    · rw [ite_eq_left hq, ite_eq_left hq, card_insert_of_notMem hnot]
      omega
    · rw [ite_eq_right hq, ite_eq_right hq]
      omega

/-- At an even row the shortfall itself is an integer. -/
def evenShortfall (s : ℕ) (i : ℤ) : ℤ := (s : ℤ) - (w.H (2*s) i - w.H 0 i)

theorem cut_balance (s : ℕ) {l r : ℤ} (hlr : l ≤ r) :
    w.evenShortfall s r - w.evenShortfall s l =
      (w.lowCount 0 l r : ℤ) - w.lowCount (2*s) l r := by
  unfold evenShortfall
  have hi := w.height_count 0 hlr
  have hf := w.height_count (2*s) hlr
  omega

def Anchor (K : ℕ) (i : ℤ) : Prop :=
  w.GoodCut K i ∧ ∀ t, ∃ s ≥ t, w.stopped s i

theorem shortfall_bound {K : ℕ} {i : ℤ} (hk : 1 ≤ K) (ha : w.Anchor K i) (s : ℕ) :
    -2 * (K:ℤ) ≤ w.evenShortfall s i ∧ w.evenShortfall s i ≤ 2 * (K:ℤ) := by
  have hb := w.recurrent ha.1 ha.2 (2*s)
  unfold deficit at hb
  unfold evenShortfall
  omega

/-- Local input to the interior step of slicing, obtained from two
thresholds with recurrent stops at both endpoints. -/
theorem endpoint_mass (v : ThresholdLine) {K m s : ℕ} {l r : ℤ} {B : ℝ}
    (hk : 1 ≤ K) (hlr : l ≤ r) (wl : w.Anchor K l) (wr : w.Anchor K r)
    (vl : v.Anchor K l) (vr : v.Anchor K r)
    (initial : (v.lowCount 0 l r : ℝ) - w.lowCount 0 l r ≤ B)
    (final : m + w.lowCount (2*s) l r ≤ v.lowCount (2*s) l r) :
    EndpointMass K m B := by
  obtain ⟨a,b⟩ := w.shortfall_bound hk wl s
  obtain ⟨c,d⟩ := w.shortfall_bound hk wr s
  obtain ⟨e,f⟩ := v.shortfall_bound hk vl s
  obtain ⟨g,h⟩ := v.shortfall_bound hk vr s
  exact ⟨_,_,_,_,_,_,_,_, initial, final, w.cut_balance s hlr, v.cut_balance s hlr,
    a,b,c,d,e,f,g,h⟩

end ThresholdLine
end PopStack
end

@[expose] public section
namespace PopStack.ThresholdLine

variable (w : ThresholdLine)

theorem overlap {x : ℤ → ℝ} {l r a b i : ℤ} (u : LineRun x l r)
    (v : LineRun x a b) (h1 : l ≤ i) (h2 : i ≤ r) (h3 : a ≤ i) (h4 : i ≤ b) :
    l = a ∧ r = b := by
  constructor
  · rcases lt_trichotomy l a with h | h | h
    · have hh := u.dec (a-1) (by omega) (by omega)
      rw [sub_add_cancel] at hh
      exact (not_lt_of_ge v.left.le hh).elim
    · exact h
    · have hh := v.dec (l-1) (by omega) (by omega)
      rw [sub_add_cancel] at hh
      exact (not_lt_of_ge u.left.le hh).elim
  · rcases lt_trichotomy r b with h | h | h
    · exact (not_lt_of_ge u.right.le (v.dec _ (by omega) h)).elim
    · exact h
    · exact (not_lt_of_ge v.right.le (u.dec _ (by omega) h)).elim

theorem row_distinct (hd : Function.Injective (w.x 0)) (t : ℕ) :
    Function.Injective (w.x t) := by
  induction t with
  | zero => exact hd
  | succ t ih =>
    intro i j he
    obtain ⟨l,r,u,hl,hr⟩ := w.cover t i
    obtain ⟨a,b,v,ha,hb⟩ := w.cover t j
    rw [w.flip _ _ _ _ u hl hr, w.flip _ _ _ _ v ha hb] at he
    have h := ih he
    obtain ⟨h1,h2⟩ := overlap (i := l+r-i) u v (by omega) (by omega) (by omega) (by omega)
    omega

theorem reaches (t : ℕ) (y : ℤ) : ∃ i, w.x t i = w.x 0 y := by
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨l,r,u,hl,hr⟩ := w.cover t i
    refine ⟨l+r-i, ?_⟩
    rw [w.flip _ _ _ _ u (by omega) (by omega), show l+r-(l+r-i)=i by omega, hi]

theorem origin (t : ℕ) (i : ℤ) : ∃ y, w.x t i = w.x 0 y := by
  induction t generalizing i with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨l,r,u,hl,hr⟩ := w.cover t i
    rw [w.flip _ _ _ _ u hl hr]
    exact ih _

/-- Tracking is available for every trajectory with distinct initial
values, without any eventual stabilization assumption. -/
noncomputable def tracking (hd : Function.Injective (w.x 0)) : Tracks w.x where
  pos := fun t y => (w.reaches t y).choose
  start := fun y => hd (w.reaches 0 y).choose_spec
  labels := fun t y => (w.reaches t y).choose_spec
  distinct := w.row_distinct hd
  full := by
    intro t i
    obtain ⟨y,hy⟩ := w.origin t i
    exact ⟨y, w.row_distinct hd t ((w.reaches t y).choose_spec.trans hy.symm)⟩

end PopStack.ThresholdLine
end
