module

public import Mathlib.Data.Finset.Card

/-!
# Displacement from one row's descent pattern

Row zero here means the chosen reference row after at least one pass. We work
with integer positions, extending the descent predicate by false off a finite
input. The same statements allow a bi-infinite row and a finite window.

An induction on time replaces the running records in the paper. At any
descent cut, cap the entry's position by that cut. The excess of this capped
position over unit speed is bounded by the number of parity changes to the
left of the cut's ancestor. Only a jump by two needs a new parity change.
-/

@[expose] public section
namespace PopStack

open Finset
open scoped Classical

/-- Local hypotheses on the descent bits and one distinguished entry. -/
structure DescentTrace (D : ℕ → ℤ → Prop) (P : ℕ → ℤ) (t : ℕ) : Prop where
  inactive : ∀ s < t, ∀ i, D (s + 1) i → ¬D s i
  neighbor : ∀ s < t, ∀ i, D (s + 1) i → D s (i - 1) ∨ D s (i + 1)
  speed : ∀ s < t, P s - 2 ≤ P (s + 1) ∧ P (s + 1) ≤ P s + 2
  right : ∀ s < t, P (s + 1) = P s + 2 → D s (P s) ∧ D s (P s + 1)
  left : ∀ s < t, P (s + 1) = P s - 2 → D s (P s - 1) ∧ D s (P s - 2)

/-- No cut between two members of the window is missing. -/
def CutInterval (J : Finset ℤ) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ i : ℤ, a ≤ i → i ≤ b → i ∈ J

/-- A sufficient window for every ancestor used by a jump. For finite
inputs one can just take all the cuts of the input. -/
def CoversTrace (D : ℕ → ℤ → Prop) (P : ℕ → ℤ) (t : ℕ) (J : Finset ℤ) : Prop :=
  ∀ s < t, ∀ i : ℤ, D 0 i → P s - (t : ℤ) - 1 ≤ i → i ≤ P s + (t : ℤ) → i ∈ J

/-- Consecutive descents of opposite parity. -/
def OddGap (d : ℤ → Prop) (a b : ℤ) : Prop :=
  d a ∧ d b ∧ a < b ∧ a % 2 ≠ b % 2 ∧ ∀ i, a < i → i < b → ¬d i

/-- Each odd gap is counted at its right endpoint. -/
noncomputable def oddGaps (d : ℤ → Prop) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun b => ∃ a ∈ J, OddGap d a b

/-- Cuts with a pivot at the site immediately to their left. -/
noncomputable def pivotCuts (d : ℤ → Prop) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun b => d (b - 1) ∧ d b

/-- Cuts missing a descent in two consecutive rows. -/
noncomputable def holeCuts (d e : ℤ → Prop) (J : Finset ℤ) : Finset ℤ :=
  J.filter fun b => ¬d b ∧ ¬e b

private theorem parity_change {d : ℤ → Prop} {J : Finset ℤ} (hJ : CutInterval J)
    {a b : ℤ} (ha : a ∈ J) (hb : b ∈ J) (da : d a) (db : d b)
    (hab : a < b) (hpar : a % 2 ≠ b % 2) :
    ∃ i ∈ oddGaps d J, a < i ∧ i ≤ b := by
  by_cases mid : ∃ i, a < i ∧ i < b ∧ d i
  · obtain ⟨i, hai, hib, di⟩ := mid
    have hi := hJ a ha b hb i (by omega) (by omega)
    by_cases par : a % 2 = i % 2
    · obtain ⟨j, hj, hij, hjb⟩ :=
        parity_change hJ hi hb di db hib (by omega)
      exact ⟨j, hj, by omega, hjb⟩
    · obtain ⟨j, hj, haj, hji⟩ := parity_change hJ ha hi da di hai par
      exact ⟨j, hj, haj, by omega⟩
  · refine ⟨b, mem_filter.mpr ⟨hb, a, ha, da, db, hab, hpar, ?_⟩, hab, le_rfl⟩
    exact fun i h₁ h₂ hi => mid ⟨i, h₁, h₂, hi⟩
termination_by (b - a).toNat
decreasing_by all_goals omega

private noncomputable def weight (d : ℤ → Prop) (J : Finset ℤ) (i : ℤ) : ℤ :=
  ((oddGaps d J).filter (· ≤ i)).card

private theorem weight_bounds (d : ℤ → Prop) (J : Finset ℤ) (i : ℤ) :
    0 ≤ weight d J i ∧ weight d J i ≤ ((oddGaps d J).card : ℤ) := by
  unfold weight
  have h := card_filter_le (oddGaps d J) (· ≤ i)
  omega

private theorem weight_mono (d : ℤ → Prop) (J : Finset ℤ) {a b : ℤ} (hab : a ≤ b) :
    weight d J a ≤ weight d J b := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hd, h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hd, le_trans h hab⟩

private theorem weight_lt {d : ℤ → Prop} {J : Finset ℤ} (hJ : CutInterval J)
    {a b : ℤ} (ha : a ∈ J) (hb : b ∈ J) (da : d a) (db : d b)
    (hab : a < b) (hpar : a % 2 ≠ b % 2) : weight d J a < weight d J b := by
  apply Int.ofNat_lt.mpr
  apply card_lt_card
  constructor
  · intro i hi
    obtain ⟨hd, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hd, le_trans h hab.le⟩
  · obtain ⟨i, hi, hai, hib⟩ := parity_change hJ ha hb da db hab hpar
    intro sub
    exact (not_le.mpr hai) (mem_filter.mp (sub (mem_filter.mpr ⟨hi, hib⟩))).2

private noncomputable def parent (D : ℕ → ℤ → Prop) (s : ℕ) (i : ℤ) : ℤ :=
  if D s (i - 1) then i - 1 else i + 1

private noncomputable def ancestor (D : ℕ → ℤ → Prop) : ℕ → ℤ → ℤ
  | 0, i => i
  | s + 1, i => ancestor D s (parent D s i)

variable {D : ℕ → ℤ → Prop} {P : ℕ → ℤ} {t : ℕ}

private theorem parent_spec (H : DescentTrace D P t)
    {s : ℕ} (hs : s < t) {i : ℤ} (di : D (s + 1) i) :
    D s (parent D s i) ∧ (parent D s i = i - 1 ∨ parent D s i = i + 1) := by
  have hn := H.neighbor s hs i di
  unfold parent
  split
  · exact ⟨by assumption, Or.inl rfl⟩
  · exact ⟨hn.resolve_left (by assumption), Or.inr rfl⟩

private theorem parent_mono (H : DescentTrace D P t)
    {s : ℕ} (hs : s < t) {i j : ℤ} (di : D (s + 1) i) (dj : D (s + 1) j)
    (hij : i ≤ j) : parent D s i ≤ parent D s j := by
  obtain ⟨dpi, hi⟩ := parent_spec H hs di
  have hj := (parent_spec H hs dj).2
  have ne : parent D s i ≠ j := fun e => H.inactive s hs j dj (e ▸ dpi)
  by_cases eq : i = j
  · rw [eq]
  · omega

private theorem ancestor_spec (H : DescentTrace D P t)
    {s : ℕ} (hs : s ≤ t) {i : ℤ} (di : D s i) :
    D 0 (ancestor D s i) ∧ i - s ≤ ancestor D s i ∧ ancestor D s i ≤ i + s ∧
      ancestor D s i % 2 = (i + s) % 2 := by
  induction s generalizing i with
  | zero => simp [ancestor, di]
  | succ s ih =>
    obtain ⟨dp, hp⟩ := parent_spec H hs di
    obtain ⟨da, hlo, hhi, hpar⟩ := ih (by omega) dp
    rw [ancestor]
    exact ⟨da, by omega, by omega, by omega⟩

private theorem ancestor_mono (H : DescentTrace D P t)
    {s : ℕ} (hs : s ≤ t) {i j : ℤ} (di : D s i) (dj : D s j)
    (hij : i ≤ j) : ancestor D s i ≤ ancestor D s j := by
  induction s generalizing i j with
  | zero => exact hij
  | succ s ih =>
    rw [ancestor, ancestor]
    exact ih (by omega) (parent_spec H hs di).1 (parent_spec H hs dj).1
      (parent_mono H hs di dj hij)

/-- Inductive form of the record argument, with a flexible monotone weight
so that both directions use the same proof. -/
private theorem cap_bound (H : DescentTrace D P t)
    {W : ℤ → ℤ} {K : ℤ} (bounds : ∀ i, 0 ≤ W i ∧ W i ≤ K)
    (mono : ∀ {i j}, i ≤ j → W i ≤ W j)
    (pay : ∀ s < t, P (s + 1) = P s + 2 →
      W (ancestor D s (P s)) < W (ancestor D s (P s + 1)))
    {s : ℕ} (hs : s ≤ t) :
    P s ≤ P 0 + s + K ∧
    ∀ i, D s i → min (P s) i ≤ P 0 + s + W (ancestor D s i) := by
  induction s with
  | zero =>
    have h := bounds 0
    refine ⟨by omega, ?_⟩
    intro i _
    have hi := bounds (ancestor D 0 i)
    omega
  | succ s ih =>
    obtain ⟨full, cap⟩ := ih (by omega)
    have speed := (H.speed s hs).2
    have jump : P (s + 1) = P s + 2 →
        P (s + 1) ≤ P 0 + ↑(s + 1 : ℕ) + W (ancestor D s (P s + 1)) := by
      intro eq
      have h₁ := cap (P s) (H.right s hs eq).1
      have h₂ := pay s hs eq
      omega
    constructor
    · have ub := (bounds (ancestor D s (P s + 1))).2
      by_cases eq : P (s + 1) = P s + 2
      · have h := jump eq
        omega
      · omega
    · intro i di
      obtain ⟨dp, hp⟩ := parent_spec H hs di
      have h := cap _ dp
      rw [ancestor]
      by_cases eq : P (s + 1) = P s + 2 ∧ P s + 2 ≤ i
      · have h₁ := jump eq.1
        have h₂ := mono (ancestor_mono H (Nat.le_of_lt hs)
          (H.right s hs eq.1).2 dp (by omega))
        omega
      · omega

private theorem right_bound (H : DescentTrace D P t) {J : Finset ℤ}
    (cover : CoversTrace D P t J) {W : ℤ → ℤ} {K : ℤ}
    (bounds : ∀ i, 0 ≤ W i ∧ W i ≤ K)
    (mono : ∀ {i j}, i ≤ j → W i ≤ W j)
    (strict : ∀ a ∈ J, ∀ b ∈ J, D 0 a → D 0 b → a < b → a % 2 ≠ b % 2 → W a < W b) :
    P t ≤ P 0 + t + K := by
  refine (cap_bound H bounds mono ?_ le_rfl).1
  intro s hs eq
  obtain ⟨da, db⟩ := H.right s hs eq
  obtain ⟨da₀, la, ua, pa⟩ := ancestor_spec H (Nat.le_of_lt hs) da
  obtain ⟨db₀, lb, ub, pb⟩ := ancestor_spec H (Nat.le_of_lt hs) db
  have hle := ancestor_mono H (Nat.le_of_lt hs) da db (by omega)
  have odd : ancestor D s (P s) % 2 ≠ ancestor D s (P s + 1) % 2 := by omega
  exact strict _ (cover s hs _ da₀ (by omega) (by omega))
    _ (cover s hs _ db₀ (by omega) (by omega)) da₀ db₀ (by omega) odd

private theorem mirror_trace (H : DescentTrace D P t) :
    DescentTrace (fun s i => D s (-i - 1)) (fun s => -P s) t where
  inactive s hs i := H.inactive s hs (-i - 1)
  neighbor s hs i di := by
    rw [show -(i - 1) - 1 = -i - 1 + 1 by omega, show -(i + 1) - 1 = -i - 1 - 1 by omega]
    exact (H.neighbor s hs (-i - 1) di).symm
  speed s hs := by
    have h := H.speed s hs
    omega
  right s hs eq := by
    rw [show - -P s = P s by omega, show -(-P s + 1) - 1 = P s - 2 by omega]
    exact H.left s hs (by omega)
  left s hs eq := by
    rw [show -(-P s - 1) - 1 = P s by omega, show -(-P s - 2) - 1 = P s + 1 by omega]
    exact H.right s hs (by omega)

/-- Odd-gap displacement bound with the reference row reindexed to zero. -/
theorem displacement_le_oddGaps (H : DescentTrace D P t) {J : Finset ℤ}
    (hJ : CutInterval J) (cover : CoversTrace D P t J) :
    (P t - P 0).natAbs ≤ t + (oddGaps (D 0) J).card := by
  have h₁ := right_bound H cover (weight_bounds (D 0) J) (weight_mono (D 0) J)
    (fun _ ha _ hb da db hab hp => weight_lt hJ ha hb da db hab hp)
  let K := ((oddGaps (D 0) J).card : ℤ)
  let U := fun i => K - weight (D 0) J (-i - 1)
  let J' := J.image fun i => -i - 1
  have hmem (i : ℤ) : i ∈ J' ↔ -i - 1 ∈ J := by
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rwa [show -(-j - 1) - 1 = j by omega]
    · exact fun h => mem_image.mpr ⟨-i - 1, h, by omega⟩
  have cov : CoversTrace (fun s i => D s (-i - 1)) (fun s => -P s) t J' := by
    intro s hs i di hl hu
    dsimp only at hl hu
    exact (hmem i).mpr (cover s hs _ di (by omega) (by omega))
  have ub (i : ℤ) : 0 ≤ U i ∧ U i ≤ K := by
    have h := weight_bounds (D 0) J (-i - 1)
    unfold U K
    omega
  have um {i j : ℤ} (hij : i ≤ j) : U i ≤ U j := by
    have h := weight_mono (D 0) J (show -j - 1 ≤ -i - 1 by omega)
    unfold U
    omega
  have h₂ := right_bound (mirror_trace H) cov ub um (by
    intro a ha b hb da db h hp
    have e := weight_lt (d := D 0) hJ ((hmem b).mp hb) ((hmem a).mp ha)
      db da (by omega) (by omega)
    unfold U
    omega)
  unfold K at h₂
  omega

private theorem charge_exists {d e : ℤ → Prop} {J : Finset ℤ} (hJ : CutInterval J)
    {a b : ℤ} (ha : a ∈ J) (hb : b ∈ J) (g : OddGap d a b) :
    ∃ i ∈ pivotCuts d J ∪ pivotCuts e J ∪ holeCuts d e J, a < i ∧ i ≤ b := by
  obtain ⟨da, db, hab, hp, mid⟩ := g
  by_cases h : b = a + 1
  · exact ⟨b, mem_union_left _ (mem_union_left _
      (mem_filter.mpr ⟨hb, by rw [show b - 1 = a by omega]; exact da, db⟩)), hab, le_rfl⟩
  have h₁ := hJ _ ha _ hb (a + 1) (by omega) (by omega)
  have h₂ := hJ _ ha _ hb (a + 2) (by omega) (by omega)
  by_cases e₁ : e (a + 1)
  · by_cases e₂ : e (a + 2)
    · exact ⟨a + 2, mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨h₂, by rwa [show a + 2 - 1 = a + 1 by omega], e₂⟩)), by omega, by omega⟩
    · exact ⟨a + 2, mem_union_right _
        (mem_filter.mpr ⟨h₂, mid _ (by omega) (by omega), e₂⟩), by omega, by omega⟩
  · exact ⟨a + 1, mem_union_right _
      (mem_filter.mpr ⟨h₁, mid _ (by omega) (by omega), e₁⟩), by omega, by omega⟩

/-- Distinct consecutive gaps have disjoint half-open charging intervals. -/
private theorem charge_unique {d : ℤ → Prop} {a b c f i : ℤ}
    (h : OddGap d a b) (k : OddGap d c f) (hai : a < i) (hib : i ≤ b)
    (hci : c < i) (hif : i ≤ f) : b = f := by
  obtain ⟨_, db, _, _, mid₁⟩ := h
  obtain ⟨_, df, _, _, mid₂⟩ := k
  rcases lt_trichotomy b f with h' | h' | h'
  · exact (mid₂ b (by omega) h' db).elim
  · exact h'
  · exact (mid₁ f (by omega) h' df).elim

/-- A local upper bound on the number of odd gaps, with the current
and next row given by predicates d and e. -/
theorem oddGaps_le_local (d e : ℤ → Prop) {J : Finset ℤ} (hJ : CutInterval J) :
    (oddGaps d J).card ≤ (pivotCuts d J).card + (pivotCuts e J).card +
      (holeCuts d e J).card := by
  let B := pivotCuts d J ∪ pivotCuts e J ∪ holeCuts d e J
  have key : ∀ b : ↥(oddGaps d J), ∃ i : ↥B, ∃ a, OddGap d a b ∧ a < i.val ∧ i.val ≤ b := by
    intro b
    obtain ⟨hb, a, ha, g⟩ := mem_filter.mp b.property
    obtain ⟨i, hi, hai, hib⟩ := charge_exists (e := e) hJ ha hb g
    exact ⟨⟨i, hi⟩, a, g, hai, hib⟩
  let f := fun b => Classical.choose (key b)
  have inj : Function.Injective f := by
    intro b c eq
    obtain ⟨u, gu, hl, hu⟩ := Classical.choose_spec (key b)
    obtain ⟨v, gv, hl', hu'⟩ := Classical.choose_spec (key c)
    change f b = f c at eq
    change u < (f b).val at hl
    change (f b).val ≤ b.val at hu
    rw [eq] at hl hu
    exact Subtype.ext (charge_unique gu gv hl hu hl' hu')
  have hb : (oddGaps d J).card ≤ B.card := card_le_card_of_injective inj
  exact hb.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

theorem displacement_le_local (H : DescentTrace D P t) {J : Finset ℤ}
    (hJ : CutInterval J) (cover : CoversTrace D P t J) :
    (P t - P 0).natAbs ≤ t + ((pivotCuts (D 0) J).card + (pivotCuts (D 1) J).card +
      (holeCuts (D 0) (D 1) J).card) :=
  (displacement_le_oddGaps H hJ cover).trans (Nat.add_le_add_left (oddGaps_le_local _ _ hJ) _)

end PopStack
end
