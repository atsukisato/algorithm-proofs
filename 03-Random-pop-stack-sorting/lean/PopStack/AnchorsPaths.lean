module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# A fixed threshold on the integer line

On the two-sided line the height of a cut is specified by signed differences,
without ever summing a divergent infinite prefix. All results here are
deterministic. The only input from initial concentration is the explicit
one-sided gap in GoodCut and the bound on the first gain.
-/
@[expose] public section
namespace PopStack

/-- A maximal decreasing run occupies [l,r], including both endpoints. -/
structure LineRun (x : ℤ → ℝ) (l r : ℤ) : Prop where
  left : x (l-1) < x l
  right : x r < x (r+1)
  dec : ∀ i, l ≤ i → i < r → x (i+1) < x i

/-- A trajectory of maximal-run reversals, with a consistent cut height
at a single threshold. The two height laws are the spatial difference
and invariance at cuts separating two runs. -/
structure ThresholdLine where
  x : ℕ → ℤ → ℝ
  q : ℝ
  H : ℕ → ℤ → ℤ
  cover : ∀ t i, ∃ l r, LineRun (x t) l r ∧ l ≤ i ∧ i ≤ r
  flip : ∀ t l r i, LineRun (x t) l r → l ≤ i → i ≤ r →
    x (t+1) i = x t (l+r-i)
  diff : ∀ t i, H t i = H t (i-1) + if x t i ≤ q then 1 else 0
  stable : ∀ t i, x t i < x t (i+1) → H (t+1) i = H t i

namespace ThresholdLine

variable (w : ThresholdLine)

def down (t : ℕ) (i : ℤ) : Prop := w.x t (i+1) < w.x t i
def stopped (t : ℕ) (i : ℤ) : Prop := w.x t (i-1) < w.x t i ∧ w.x t i ≤ w.q
def gain (t : ℕ) (i : ℤ) : ℤ := w.H (t+1) i - w.H t i
/-- Twice the shortfall, to keep all arithmetic integral. -/
def deficit (t : ℕ) (i : ℤ) : ℤ := (t : ℤ) - 2*(w.H t i - w.H 0 i)

theorem up_of_not_down {t : ℕ} {i : ℤ} (h : ¬ w.down t i) :
    w.x t i < w.x t (i+1) := by
  obtain ⟨l, r, hr, hl, hi⟩ := w.cover t i
  rcases hi.eq_or_lt with h' | h'
  · subst r; exact hr.right
  · exact (h (hr.dec i hl h')).elim

theorem inactive {t : ℕ} {i : ℤ} (h : w.down t i) :
    w.x (t+1) i < w.x (t+1) (i+1) := by
  obtain ⟨l, r, hr, hl, hi⟩ := w.cover t i
  have hit : i < r := by
    rcases hi.eq_or_lt with h' | h'
    · subst r; exact (not_lt_of_ge hr.right.le h).elim
    · exact h'
  rw [w.flip t l r i hr hl hi, w.flip t l r (i+1) hr (by omega) (by omega)]
  have hd := hr.dec (l+r-(i+1)) (by omega) (by omega)
  rwa [show l+r-(i+1)+1 = l+r-i by omega] at hd

theorem singleton {t : ℕ} {i : ℤ} (hl : ¬ w.down t (i-1)) (hr : ¬ w.down t i) :
    w.x (t+1) i = w.x t i := by
  obtain ⟨l, r, h, hi, hj⟩ := w.cover t i
  have he : l = i := by
    by_contra hne
    exact hl (h.dec (i-1) (by omega) (by omega))
  have hf : r = i := by
    by_contra hne
    exact hr (h.dec i hi (by omega))
  rw [w.flip t l r i h hi hj, show l+r-i = i by omega]

theorem parent {t : ℕ} {i : ℤ} (h : w.down (t+1) i) :
    w.down t (i-1) ∨ w.down t (i+1) := by
  have hi : ¬w.down t i := fun hi => not_lt_of_ge (w.inactive hi).le h
  by_cases hl : w.down t (i-1)
  · exact Or.inl hl
  by_cases hr : w.down t (i+1)
  · exact Or.inr hr
  have hy := w.singleton (i := i+1) (by simpa using hi) hr
  unfold down at h
  rw [hy, w.singleton hl hi] at h
  exact (hi h).elim

theorem short {t : ℕ} {l r : ℤ} (ht : 1 ≤ t) (h : LineRun (w.x t) l r) :
    r ≤ l+2 := by
  cases t with
  | zero => omega
  | succ t =>
    by_contra hn
    have h1 : w.down (t+1) (l+1) := h.dec _ (by omega) (by omega)
    rcases w.parent h1 with a | b
    · exact not_lt_of_ge (w.inactive a).le (h.dec _ (by omega) (by omega))
    · exact not_lt_of_ge (w.inactive b).le (h.dec _ (by omega) (by omega))

theorem run_antitone {t : ℕ} {a b l r : ℤ} (h : LineRun (w.x t) a b)
    (hal : a ≤ l) (hl : l ≤ r) (hrb : r ≤ b) : w.x t r ≤ w.x t l := by
  have aux (n : ℕ) (i : ℤ) (hi : l ≤ i) (hn : i ≤ l+n) (hr : i ≤ r) :
      w.x t i ≤ w.x t l := by
    induction n generalizing i with
    | zero => rw [show i = l by omega]
    | succ n ih =>
      rcases hi.eq_or_lt with hh | hh
      · exact hh ▸ le_rfl
      have hs := h.dec (i-1) (by omega) (by omega)
      rw [sub_add_cancel] at hs
      exact hs.le.trans (ih (i-1) (by omega) (by omega) (by omega))
  exact aux (r-l).toNat r hl (by omega) le_rfl

private theorem left_stable {t : ℕ} {l r : ℤ} (h : LineRun (w.x t) l r) :
    w.H (t+1) (l-1) = w.H t (l-1) :=
  w.stable _ _ (by simpa using h.left)

theorem gain_of_run {t : ℕ} {l r i : ℤ} (ht : 1 ≤ t) (h : LineRun (w.x t) l r)
    (hl : l ≤ i) (hr : i < r) :
    w.gain t i = (if w.x t r ≤ w.q then 1 else 0) - (if w.x t l ≤ w.q then 1 else 0) := by
  unfold gain
  have hs := w.short ht h
  by_cases he : i = l
  · subst i
    rw [w.diff (t+1) l, w.diff t l, w.left_stable h,
      w.flip t l r l h le_rfl (by omega), show l+r-l = r by omega]
    omega
  · have hd := w.diff (t+1) r
    rw [w.stable t r h.right, w.flip t l r r h (by omega) le_rfl,
      add_sub_cancel_right, show r-1 = i by omega] at hd
    have he' := w.diff t r
    rw [show r-1 = i by omega] at he'
    omega

theorem gain_bounds {t : ℕ} (ht : 1 ≤ t) (i : ℤ) : 0 ≤ w.gain t i ∧ w.gain t i ≤ 1 := by
  obtain ⟨l, r, hr, h1, h2⟩ := w.cover t i
  rcases h2.eq_or_lt with h | h
  · subst r
    simp [gain, w.stable _ _ hr.right]
  rw [w.gain_of_run ht hr h1 h]
  have hx := w.run_antitone hr le_rfl (h1.trans h.le) le_rfl
  split <;> split <;> try omega
  rename_i h1 h2
  exact (h1 (hx.trans h2)).elim

private theorem span_aux (t : ℕ) (l : ℤ) (n : ℕ) (r : ℤ) (hn : r ≤ l+n) (hl : l ≤ r) :
    w.H t l ≤ w.H t r ∧ w.H t r ≤ w.H t l + (r-l) ∧
    ((∀ i, l < i → i ≤ r → w.x t i ≤ w.q) → w.H t r = w.H t l + (r-l)) ∧
    ((∀ i, l < i → i ≤ r → w.q < w.x t i) → w.H t r = w.H t l) := by
  induction n generalizing r with
  | zero => rw [show r = l by omega]; simp
  | succ n ih =>
    by_cases he : r = l
    · rw [he]; simp
    obtain ⟨r, rfl⟩ : ∃ s : ℤ, r = s+1 := ⟨r-1, by omega⟩
    obtain ⟨h1,h2,h3,h4⟩ := ih r (by omega) (by omega)
    have hd := w.diff t (r+1)
    rw [add_sub_cancel_right] at hd
    refine ⟨by split at hd <;> omega, by split at hd <;> omega, ?_, ?_⟩
    · intro h
      rw [ite_eq_left (h _ (by omega) le_rfl)] at hd
      have hh := h3 (fun i a b => h i a (by omega))
      omega
    · intro h
      rw [ite_eq_right (not_le.mpr (h _ (by omega) le_rfl))] at hd
      have hh := h4 (fun i a b => h i a (by omega))
      omega

theorem span (t : ℕ) (l r : ℤ) (hl : l ≤ r) :
    w.H t l ≤ w.H t r ∧ w.H t r ≤ w.H t l + (r-l) ∧
    ((∀ i, l < i → i ≤ r → w.x t i ≤ w.q) → w.H t r = w.H t l + (r-l)) ∧
    ((∀ i, l < i → i ≤ r → w.q < w.x t i) → w.H t r = w.H t l) :=
  w.span_aux t l (r-l).toNat r (by omega) hl

theorem gain_nonneg (t : ℕ) (i : ℤ) : 0 ≤ w.gain t i := by
  obtain ⟨l, r, h, h1, h2⟩ := w.cover t i
  unfold gain
  by_cases hs : w.x t i ≤ w.q
  · have old := (w.span t i r h2).2.2.1
      (fun j a b => (w.run_antitone h h1 a.le b).trans hs)
    have new := (w.span (t+1) i r h2).2.1
    rw [w.stable _ _ h.right] at new
    omega
  · have old := (w.span t (l-1) i (by omega)).2.2.2
      (fun j a b => (lt_of_not_ge hs).trans_le (w.run_antitone h (by omega) b h2))
    have new := (w.span (t+1) (l-1) i (by omega)).1
    rw [w.left_stable h] at new
    omega

/-- A vertical step is a singleton followed by a pivot which crosses the
threshold. Its definition gives the cut and the two smaller labels. -/
def pivot (t : ℕ) (i : ℤ) : Prop :=
  ¬ w.down t (i-1) ∧ ¬ w.down t i ∧
  LineRun (w.x (t+1)) (i-1) (i+1) ∧
  w.q < w.x (t+1) (i-1) ∧ w.x (t+1) i ≤ w.q

private theorem last_of_run (t : ℕ) (i : ℤ) (h : ¬ w.down (t+1) i)
    (hu : w.x (t+2) i ≤ w.q) :
    ∃ j, j ≤ i ∧ i ≤ j+2 ∧ w.stopped (t+1) j ∧
      w.H (t+2) i = w.H (t+1) j + (i-j) ∧
      (w.down (t+1) (i-1) → j < i) := by
  obtain ⟨l, r, hr, hl, hi⟩ := w.cover (t+1) i
  have he : i = r := by
    by_contra hn
    exact h (hr.dec i hl (by omega))
  subst r
  rw [w.flip (t+1) l i i hr hl le_rfl, add_sub_cancel_right] at hu
  refine ⟨l, hl, w.short (by omega) hr, ⟨hr.left, hu⟩, ?_, ?_⟩
  · rw [w.stable (t+1) i hr.right]
    exact (w.span (t+1) l i hl).2.2.1 (fun j a b =>
      (w.run_antitone hr le_rfl a.le b).trans hu)
  · intro hd
    by_contra hn
    have he : l = i := by omega
    subst l
    exact (not_lt_of_ge hr.left.le) (by simpa [down] using hd)

/-- Exhaustive predecessor rule for the backward path. -/
theorem backward_step (t : ℕ) (i : ℤ) (hb : w.stopped (t+2) i) :
    (∃ j, j < i ∧ i ≤ j+3 ∧ w.stopped (t+1) j ∧
      w.H (t+2) i = w.H (t+1) j + (i-j)) ∨
    (w.stopped t i ∧ w.pivot t i ∧ w.H (t+2) i = w.H t i + 1) := by
  obtain ⟨hleft, hq⟩ := hb
  by_cases hd : w.down (t+1) (i-1)
  · by_cases hd' : w.down (t+1) i
    · obtain ⟨l, r, hr, hl, hi⟩ := w.cover (t+1) i
      have hs := w.short (by omega) hr
      have hli : l ≠ i := by
        rintro rfl
        exact not_lt_of_ge hr.left.le (by simpa [down] using hd)
      have hri : i ≠ r := by
        rintro rfl
        exact not_lt_of_ge hr.right.le hd'
      have hc : LineRun (w.x (t+1)) (i-1) (i+1) := by
        rwa [show i-1 = l by omega, show i+1 = r by omega]
      have hcq := hq
      rw [w.flip (t+1) (i-1) (i+1) i hc (by omega) (by omega),
        show i-1+(i+1)-i = i by omega] at hcq
      have hy : w.x (t+1) (i+1) ≤ w.q := le_trans (le_of_lt hd') hcq
      have hg := w.gain_of_run (t := t+1) (i := i) (by omega) hc (by omega) (by omega)
      rw [ite_eq_left hy] at hg
      unfold gain at hg
      rw [show t+1+1 = t+2 by omega] at hg
      by_cases hw : w.x (t+1) (i-1) ≤ w.q
      · rw [ite_eq_left hw] at hg
        have hdiff := w.diff (t+1) i
        rw [ite_eq_left hcq] at hdiff
        exact Or.inl ⟨i-1, by omega, by omega, ⟨hc.left, hw⟩, by omega⟩
      · rw [ite_eq_right hw] at hg
        have hn : ¬w.down t (i-1) := fun h => not_lt_of_ge (w.inactive h).le hd
        have hn' : ¬w.down t i := fun h => not_lt_of_ge (w.inactive h).le hd'
        have hb : w.stopped t i := by
          refine ⟨by simpa using w.up_of_not_down hn, ?_⟩
          rwa [w.singleton hn hn'] at hcq
        rw [w.stable t i (w.up_of_not_down hn')] at hg
        exact Or.inr ⟨hb, ⟨hn, hn', hc, lt_of_not_ge hw, hcq⟩, by omega⟩
    · obtain ⟨j, _, h2, hj, he, h1⟩ := w.last_of_run t i hd' hq
      exact Or.inl ⟨j, h1 hd, by omega, hj, he⟩
  · obtain ⟨j, h1, h2, hj, he, _⟩ := w.last_of_run t (i-1) hd (hleft.le.trans hq)
    have hh := w.diff (t+2) i
    rw [ite_eq_left hq] at hh
    exact Or.inl ⟨j, by omega, by omega, hj, by omega⟩

/-- A path begins in row zero or one. Ordinary steps can move the cut
by one, two, or three sites. A pivot uses two rows at the same cut. -/
inductive Path (j : ℤ) : ℕ → ℤ → Prop where
  | initial {s : ℕ} (early : s ≤ 1) (start : w.stopped s j) : Path j s j
  | ordinary {s : ℕ} {a b : ℤ} (prev : Path j (s+1) a)
      (move : a < b) (speed : b ≤ a+3) (out : w.stopped (s+2) b)
      (drop : w.H (s+2) b = w.H (s+1) a + (b-a)) : Path j (s+2) b
  | vertical {s : ℕ} {a : ℤ} (prev : Path j s a)
      (flip : w.pivot s a) (out : w.stopped (s+2) a)
      (drop : w.H (s+2) a = w.H s a + 1) : Path j (s+2) a

theorem trace (t : ℕ) (i : ℤ) (hb : w.stopped t i) : ∃ j, w.Path j t i := by
  induction t using Nat.strong_induction_on generalizing i with
  | ind t ih =>
    match t with
    | 0 => exact ⟨i, .initial (by omega) hb⟩
    | 1 => exact ⟨i, .initial (by omega) hb⟩
    | s+2 =>
      rcases w.backward_step s i hb with ⟨a, ha, hs, hi, he⟩ | ⟨hi, hf, he⟩
      · obtain ⟨j, hp⟩ := ih (s+1) (by omega) a hi
        exact ⟨j, .ordinary hp ha hs hb he⟩
      · obtain ⟨j, hp⟩ := ih s (by omega) i hi
        exact ⟨j, .vertical hp hf hb he⟩

/-- Twice the path budget. The initial spatial height increment counts
low labels in the interval of length i−j immediately to the left. -/
theorem path_budget {t : ℕ} {i j : ℤ} (path : w.Path j t i) :
    j ≤ i ∧ w.deficit t i ≤ 1 + 2*(w.H 0 i - w.H 0 j) - (i-j) := by
  unfold deficit
  induction path with
  | @initial s early _ =>
    have hg := w.gain_nonneg 0 j
    unfold gain at hg
    rw [zero_add] at hg
    rcases show s = 0 ∨ s = 1 by omega with rfl | rfl <;> omega
  | ordinary _ _ _ _ _ _ => omega
  | vertical _ _ _ _ _ => omega

/-- Deterministic initial conditions at one cut. The second follows on
a downward-drift event by enlarging K beyond the first-gain allowance. -/
structure GoodCut (K : ℕ) (i : ℤ) : Prop where
  first : 2 * (w.H 1 i - w.H 0 i) ≤ (K : ℤ)
  drift : ∀ j : ℤ, (K : ℤ) < i - j →
    1 + 2 * (w.H 0 i - w.H 0 j) + 2 * (w.H 1 i - w.H 0 i) < i - j

theorem pair_gain {t : ℕ} (ht : 1 ≤ t) (i : ℤ) :
    w.gain t i + w.gain (t+1) i ≤ 1 := by
  by_cases hd : w.down t i
  · have h := (w.gain_bounds ht i).2
    have hzero : w.gain (t+1) i = 0 := by
      unfold gain
      rw [w.stable _ _ (w.inactive hd), sub_self]
    omega
  · have h := (w.gain_bounds (by omega : 1 ≤ t+1) i).2
    have hzero : w.gain t i = 0 := by
      unfold gain
      rw [w.stable _ _ (w.up_of_not_down hd), sub_self]
    omega

theorem mono_pair {t : ℕ} (ht : 1 ≤ t) (i : ℤ) :
    w.deficit t i ≤ w.deficit (t+2) i := by
  have h := w.pair_gain ht i
  unfold gain at h
  rw [show t+1+1 = t+2 by omega] at h
  unfold deficit
  omega

theorem mono_parity {t : ℕ} (ht : 1 ≤ t) (i : ℤ) (n : ℕ) :
    w.deficit t i ≤ w.deficit (t + 2*n) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + 2*(n+1) = t + 2*n + 2 by omega]
    exact ih.trans (w.mono_pair (by omega) i)

theorem lower (t : ℕ) (i : ℤ) :
    -2 * (w.H 1 i - w.H 0 i) ≤ w.deficit t i := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      have h := w.gain_nonneg 0 i
      unfold gain at h
      rw [zero_add] at h
      unfold deficit
      omega
    | 1 => unfold deficit; omega
    | 2 =>
      have h := (w.gain_bounds (show 1 ≤ 1 by decide) i).2
      unfold gain at h
      rw [show (1:ℕ)+1 = 2 by decide] at h
      unfold deficit
      omega
    | s+3 => exact (ih (s+1) (by omega)).trans (w.mono_pair (by omega) i)

/-- A path can never start more than K cuts to the left. This holds
simultaneously for all times under an initial-data hypothesis only. -/
theorem trace_window {K t : ℕ} {i j : ℤ} (good : w.GoodCut K i)
    (path : w.Path j t i) :
    j ≤ i ∧ i-j ≤ K ∧ -(K:ℤ) ≤ w.deficit t i ∧ w.deficit t i ≤ (K:ℤ)+1 := by
  obtain ⟨h, hb⟩ := w.path_budget path
  have hl := w.lower t i
  have hs := good.first
  have hh : i-j ≤ K := by
    by_contra hn
    have hd := good.drift j (by omega)
    omega
  have hx := (w.span 0 j i h).2.1
  omega

theorem recurrent {K : ℕ} {i : ℤ} (good : w.GoodCut K i)
    (often : ∀ t, ∃ s ≥ t, w.stopped s i) (t : ℕ) :
    -(K:ℤ) ≤ w.deficit t i ∧ w.deficit t i ≤ (K:ℤ)+2 := by
  have hl := w.lower t i
  have hf := good.first
  by_cases ht : 1 ≤ t
  · obtain ⟨s, hs, hb⟩ := often t
    obtain ⟨j, hp⟩ := w.trace s i hb
    obtain ⟨_, _, _, hx⟩ := w.trace_window good hp
    have hnext : w.deficit (s+1) i ≤ (K:ℤ)+2 := by
      have hg := w.gain_nonneg s i
      unfold gain at hg
      unfold deficit at hx ⊢
      omega
    have hm := w.mono_parity ht i ((s+1-t)/2)
    rcases show t + 2*((s+1-t)/2) = s ∨ t + 2*((s+1-t)/2) = s+1 by omega with h | h
    · rw [h] at hm; omega
    · rw [h] at hm; omega
  · rw [show t = 0 by omega]
    unfold deficit
    omega

/-- After the first row a run has length at most three. Its leftmost
entry is the only one that travels right. -/
def rightCross (t : ℕ) (i : ℤ) : Prop :=
  ∃ l r, LineRun (w.x t) l r ∧ l ≤ i ∧ i < r ∧ w.x t l ≤ w.q

theorem right_cost {K t : ℕ} {i : ℤ} (left : w.GoodCut K (i-1))
    (here : w.GoodCut K i) (ht : 1 ≤ t) (hr : w.rightCross t i) :
    w.deficit t i ≤ (K:ℤ)+3 ∧ w.deficit (t+2) i = w.deficit t i + 2 := by
  obtain ⟨l,r,h,hl,hi,hq⟩ := hr
  have hs := w.short ht h
  have good : w.GoodCut K l := by
    rcases show l = i-1 ∨ l = i by omega with ha | ha
    · rwa [ha]
    · rwa [ha]
  obtain ⟨j,hp⟩ := w.trace t l ⟨h.left, hq⟩
  obtain ⟨_,_,_,hb⟩ := w.trace_window good hp
  have h1 := (w.span 0 l i hl).2.1
  have h2 := (w.span t l i hl).1
  have hg := w.gain_of_run ht h hl hi
  have hy := (w.run_antitone h le_rfl (hl.trans hi.le) le_rfl).trans hq
  rw [ite_eq_left hy, ite_eq_left hq] at hg
  unfold gain at hg
  have hnext := w.stable _ _ (w.inactive (show w.down t i from h.dec i hl hi))
  rw [show t+1+1 = t+2 by omega] at hnext
  unfold deficit at hb ⊢
  omega

/-- An arbitrary finite set of rightward crossings has uniformly bounded
cardinality, with no dependence on its time horizon. Equal deficits force
equal time parity. The earlier event would then have spent two units. -/
theorem right_crossing_bound {K : ℕ} {i : ℤ} (left : w.GoodCut K (i-1))
    (here : w.GoodCut K i) (times : Finset ℕ)
    (occurs : ∀ t ∈ times, 1 ≤ t ∧ w.rightCross t i) :
    times.card ≤ 2*K + 4 := by
  let d := fun t => w.deficit t i
  have unique (s t : ℕ) (hs : s ∈ times) (hlt : s < t) (he : d s = d t) : False := by
    obtain ⟨hs1, hsc⟩ := occurs s hs
    have hp : s+2 + 2*((t-s-2)/2) = t := by
      unfold d deficit at he
      omega
    have hinc := (w.right_cost left here hs1 hsc).2
    have hm := w.mono_parity (show 1 ≤ s+2 by omega) i ((t-s-2)/2)
    rw [hp] at hm
    unfold d at he
    omega
  have hinj : Set.InjOn d times := by
    intro s hs t ht he
    rcases lt_trichotomy s t with h | h | h
    · exact (unique s t hs h he).elim
    · exact h
    · exact (unique t s ht h he.symm).elim
  have sub : times.image d ⊆ Finset.Icc (-(K:ℤ)) ((K:ℤ)+3) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h1,hc⟩ := occurs t ht
    have hl := w.lower t i
    have hf := here.first
    exact Finset.mem_Icc.mpr ⟨by unfold d; omega, (w.right_cost left here h1 hc).1⟩
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card sub).trans ?_
  rw [Int.card_Icc]
  omega

end ThresholdLine
end PopStack
end
