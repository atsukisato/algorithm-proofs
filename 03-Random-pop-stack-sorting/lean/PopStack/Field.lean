module

public import PopStack.Endpoint
public import PopStack.WindowLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Four signed cuts of a random line

Each cut is viewed from the origin in a translated or reflected copy
of the sample. The common exceptional event is left as a parameter.
-/

@[expose] public section
noncomputable section
namespace PopStack
open Filter MeasureTheory
open scoped Classical

namespace ThresholdLine

/-- A translation preserves the entire shortfall, including the first
gain. The right edge of the run gives a common reference height. -/
theorem shortfall_translate (v w : ThresholdLine) (a : ℤ)
    (hx : ∀ t i, v.x t i = w.x t (i+a)) (hq : v.q = w.q) (s : ℕ) (i : ℤ) :
    v.evenShortfall s i = w.evenShortfall s (i+a) := by
  have span (t : ℕ) (r : ℤ) (hi : i ≤ r) :
      v.H t r - v.H t i = w.H t (r+a) - w.H t (i+a) := by
    suffices ∀ n : ℕ, i+n = r → v.H t r - v.H t i = w.H t (r+a) - w.H t (i+a)
      from this (r-i).toNat (by omega)
    clear hi
    intro n
    induction n generalizing r with
    | zero => intro h; simp at h; subst r; simp
    | succ n ih =>
      intro h
      have he := ih (r-1) (by omega)
      rw [v.diff t r, hx, hq, w.diff t (r+a), show r+a-1 = r-1+a by omega]
      omega
  have eq (t : ℕ) : v.H t i - v.H 0 i = w.H t (i+a) - w.H 0 (i+a) := by
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨l,r,h,_,hi⟩ := v.cover t i
      have hw : w.x t (r+a) < w.x t (r+a+1) := by
        simpa only [hx, show r+1+a = r+a+1 by omega] using h.right
      have u := v.stable t r h.right
      have z := w.stable t (r+a) hw
      have u' := span t r hi
      have z' := span (t+1) r hi
      omega
  simp only [evenShortfall, eq]

def lateShortfall (w : ThresholdLine) : ℤ :=
  if h : ∃ z : ℤ, ∀ᶠ s : ℕ in atTop, w.evenShortfall s 0 = z then h.choose else 0

theorem late_shortfall (w : ThresholdLine) (hw : w.Bounded 0) :
    ∀ᶠ s : ℕ in atTop, w.evenShortfall s 0 = w.lateShortfall := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (w.saturated hw)
  have h : ∃ z : ℤ, ∀ᶠ s : ℕ in atTop, w.evenShortfall s 0 = z := by
    refine ⟨w.evenShortfall t 0, eventually_atTop.mpr ⟨t, ?_⟩⟩
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      have hg := ht (2*s) (by omega)
      unfold gain at hg
      unfold evenShortfall at ih ⊢
      rw [show 2*(s+1) = 2*s+1+1 by omega]
      omega
  rw [lateShortfall, dite_eq_left h]
  exact h.choose_spec

end ThresholdLine

namespace IID

def transform (m : ℕ) (i : Fin 4) : Ω → Ω :=
  if i = 0 then shift ((m:ℤ)^160)
  else if i = 1 then id
  else if i = 2 then shift (-((m:ℤ)^160)-1) ∘ mirror
  else shift (-1) ∘ mirror

theorem transform_preserving (m : ℕ) (i : Fin 4) : MeasurePreserving (transform m i) μ μ := by
  unfold transform
  split
  · exact shift_preserving _
  split
  · exact MeasurePreserving.id _
  split <;> exact (shift_preserving _).comp mirror_preserving

def fineQ (a : ℝ) (m : ℕ) := a + ((m:ℝ)^96)⁻¹
def wideQ (a : ℝ) (m : ℕ) := a + ((m:ℝ)^64)⁻¹

def orientation (i : Fin 4) : ℝ := if i = 0 ∨ i = 2 then 1 else -1

def sampleCut (L : LineLaw μ) (a : ℝ) (m : ℕ) (i : Fin 4) (z : Ω) : Cut where
  fine := orientation i * ((L.line (fineQ a m) z).lateShortfall : ℝ) / (m:ℝ)^80
  wide := orientation i * ((L.line (wideQ a m) z).lateShortfall : ℝ) / (m:ℝ)^80
  nearCount := L.settledCount (Finset.Ioc 0 ((m:ℤ)^72)) (Set.Ioc a (wideQ a m)) z / (m:ℝ)^8
  farCount := L.settledCount (Finset.Ioc 0 ((m:ℤ)^112)) (Set.Ioc a (fineQ a m)) z / (m:ℝ)^16
  distance := (m:ℝ)^72 / (m:ℝ)^80
  strip := L.strip (Finset.Ioc 0 ((m:ℤ)^112)) (fineQ a m) (wideQ a m) z / (m:ℝ)^80
  slack := (m:ℝ) / (m:ℝ)^80

def field (L : LineLaw μ) (a : ℝ) (m : ℕ) (bad : Ω → ℝ) (ω : Ω) : Window where
  initial := (((L.line (fineQ a m) ω).lowCount 0 0 ((m:ℤ)^160) : ℝ) +
    (L.line (1-fineQ a m) ω).lowCount 0 0 ((m:ℤ)^160) - (m:ℝ)^160) / (m:ℝ)^80
  finalImbalance := L.finalImbalance 0 ((m:ℤ)^160) (fineQ a m) (1-fineQ a m) ω / (m:ℝ)^80
  cuts i := sampleCut L a m i (transform m i ω)
  exceptional := bad ω

def totalBad (m : ℕ) (f : Ω → ℝ) (ω : Ω) : ℝ := ∑ i, f (transform m i ω)

variable {L : LineLaw μ} {a : ℝ} {m : ℕ} {bad : Ω → ℝ}

theorem scales (a : ℝ) (hm : 1 ≤ m) :
    a < fineQ a m ∧ fineQ a m ≤ wideQ a m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold fineQ wideQ
  refine ⟨lt_add_of_pos_right _ (by positivity),add_le_add le_rfl ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hm' (show 64 ≤ 96 by decide))

private theorem ae_transforms {P : Ω → Prop} (m : ℕ) (h : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂μ, ∀ i : Fin 4, P (transform m i ω) :=
  ae_all_iff.mpr fun i => (transform_preserving m i).quasiMeasurePreserving.ae h

private theorem ae_move (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω) (q : ℝ) (k : ℤ) :
    ∀ᵐ ω ∂μ, ∀ s,
      (L.line q (shift k ω)).evenShortfall s 0 = (L.line q ω).evenShortfall s k := by
  filter_upwards [ae_shift hx k] with ω h
  intro s
  simpa only [zero_add] using
    (L.line q (shift k ω)).shortfall_translate (L.line q ω) k
      (by simpa only [L.same] using h) (by rw [L.threshold, L.threshold]) s 0

private theorem ae_flip (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω) (q : ℝ) (k : ℤ) :
    ∀ᵐ ω ∂μ, ∀ s,
      (L.line q (shift (-k-1) (mirror ω))).evenShortfall s 0 =
        (L.line (1-q) ω).evenShortfall s k := by
  filter_upwards [ae_mirror hx,ae_avoid (1-q), hx,
    mirror_preserving.quasiMeasurePreserving.ae (ae_move hx q (-k-1))] with ω h ha hu hm
  let w := L.line (1-q) ω
  have hv : ∀ j, w.x 0 j ≠ w.q := by
    unfold w
    rwa [L.same, hu, L.threshold]
  have he : ∀ t i, (L.line q (mirror ω)).x t i = (w.reflect hv).x t (i+0) := by
    intro t i
    rw [L.same, h, add_zero]
    change 1 - _ = 1 - (L.line (1-q) ω).x t (-i)
    rw [L.same (1-q)]
  intro s
  rw [hm s, (L.line q (mirror ω)).shortfall_translate (w.reflect hv) 0 he
    (by simp [w, ThresholdLine.reflect, L.threshold]), add_zero]
  simp only [w, ThresholdLine.evenShortfall, ThresholdLine.reflect, show -(-k-1)-1 = k by omega]
  omega

private theorem ae_balance (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2)
    (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω) (bad : Ω → ℝ) :
    ∀ᵐ ω ∂μ, (field L a m bad ω).initial - (field L a m bad ω).finalImbalance =
      ∑ i, ((field L a m bad ω).cuts i).fine := by
  let b := fineQ a m
  let n := (m:ℤ)^160
  obtain ⟨hb,hbc⟩ := scales a hm
  have hn : (0:ℤ) ≤ n := by unfold n; positivity
  filter_upwards [L.initial_agrees h 0 n hn hb (show b ≤ 1-b by unfold b; linarith)
    (by unfold b; linarith), ae_move hx b n, ae_flip hx b n, ae_flip hx b 0,
    ae_transforms m (h.inside b hb (by unfold b; linarith [h.small]))] with ω he hs hf hg ht
  have late : ∀ᶠ s : ℕ in atTop, ∀ i, (L.line b (transform m i ω)).evenShortfall s 0 =
      (L.line b (transform m i ω)).lateShortfall :=
    eventually_all.mpr fun i => (L.line b _).late_shortfall (ht i)
  obtain ⟨s,eq,hl⟩ := (he.and late).exists
  unfold b at hl
  rw [Fin.sum_univ_four]
  simp only [field, sampleCut, ← hl]
  norm_num [transform,orientation]
  simp only [n, b, Int.cast_pow, Int.cast_natCast, Int.cast_zero, sub_zero] at eq
  simp only [n, b, neg_zero, zero_sub] at hs hf hg
  rw [hs s, hf s, hg s, eq]
  ring

def GoodIndices (L : LineLaw μ) (a : ℝ) (m : ℕ) (ω : Ω) : Prop :=
  ∀ j ∈ Finset.Ioc 0 ((m:ℤ)^112),
    (L.line (fineQ a m) ω).GoodCut m j ∧ (L.line (wideQ a m) ω).GoodCut m j

private theorem anchor_site {b : ℝ} {d : ℕ} {ω : Ω} {J : ℤ}
    (hp : 0 < L.settledCount (Finset.Ioc 0 J) (Set.Ioc a b) ω / (m:ℝ)^d) :
    ∃ j ∈ Finset.Ioc 0 J, ω ∈ L.settledIn j (Set.Ioc a b) := by
  have he : 0 < L.settledCount (Finset.Ioc 0 J) (Set.Ioc a b) ω :=
    Classical.byContradiction fun hn => hp.not_ge (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (by positivity))
  rw [LineLaw.settledCount,LineLaw.tally_card,Nat.cast_pos] at he
  obtain ⟨j,hj⟩ := Finset.card_pos.mp he
  exact ⟨j,Finset.mem_filter.mp hj⟩

private theorem ae_strips {b c : ℝ} {ω : Ω} (J : ℤ)
    (hb : (L.line b ω).Bounded 0) (hc : (L.line c ω).Bounded 0) :
    ∀ᶠ s : ℕ in atTop, L.strip (Finset.Ioc 0 J) b c ω =
      ((L.line b ω).stripCount (L.line c ω) 0 J : ℝ) +
      (L.line b ω).stripCount (L.line c ω) (2*s) J := by
  have he : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Finset.Ioc 0 J,
      (b < (L.line 0 ω).x t j ∧ (L.line 0 ω).x t j ≤ c) ↔ ω ∈ L.settledIn j (Set.Ioc b c) := by
    apply (eventually_all_finset _).mpr
    intro j _
    simpa only [LineLaw.settledIn, Set.mem_ofPred_eq, Set.mem_Ioc, ThresholdLine.Settles,
      L.same, L.threshold] using (L.line b ω).band_site (L.line c ω)
        ((L.same c ω).trans (L.same b ω).symm) hb hc j
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop n] with s hs
  simp only [LineLaw.strip,LineLaw.initialCount,LineLaw.settledCount,LineLaw.tally_card,
    ThresholdLine.stripCount, L.threshold,L.same,LineLaw.rowIn, Set.mem_ofPred_eq, Set.mem_Ioc]
  congr 3
  exact Finset.filter_congr (fun j hj => (hn (2*s) (by omega) j hj).symm)

private theorem cut_from_lines (hm : 1 ≤ m) (i : Fin 4) (ω : Ω)
    (hb : (L.line (fineQ a m) ω).Bounded 0) (hc : (L.line (wideQ a m) ω).Bounded 0)
    (hg : GoodIndices L a m ω) : (sampleCut L a m i ω).FromLines m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ)^80 := by positivity
  have hbc := (scales a hm).2
  have eu := (L.line _ ω).late_shortfall hb
  have ev := (L.line _ ω).late_shortfall hc
  obtain ⟨s,es,hu,hv⟩ := ((ae_strips ((m:ℤ)^112) hb hc).and (eu.and ev)).exists
  have eo : |orientation i| = 1 := by unfold orientation; split <;> norm_num
  refine ⟨L.line (fineQ a m) ω,L.line (wideQ a m) ω,s,
    (L.same _ ω).trans (L.same _ ω).symm, by rwa [L.threshold,L.threshold],?_,?_,?_,?_,?_⟩
  · simp only [sampleCut,abs_div,abs_mul,eo,one_mul,abs_of_pos hp,hv,Int.cast_abs]
    exact mul_div_cancel₀ _ hp.ne'
  · simp only [sampleCut,← sub_div,← mul_sub,abs_div,abs_mul,eo,one_mul,abs_of_pos hp,
      hu,hv,Int.cast_abs,Int.cast_sub]
    exact mul_div_cancel₀ _ hp.ne'
  · simp only [sampleCut,mul_div_cancel₀ _ hp.ne']
    exact es
  · intro hn
    obtain ⟨j,hj,h⟩ := anchor_site (L := L) (a := a) (b := wideQ a m)
      (d := 8) (m := m) (J := (m:ℤ)^72) (ω := ω) hn
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hj
    have hh := pow_le_pow_right₀ (show (1:ℤ) ≤ m by exact_mod_cast hm) (show 72 ≤ 112 by decide)
    exact ⟨j,hl.le,hr,L.anchor h le_rfl (hg j (Finset.mem_Ioc.mpr ⟨hl,hr.trans hh⟩)).2⟩
  · intro hf
    obtain ⟨j,hj,h⟩ := anchor_site (L := L) (a := a) (b := fineQ a m)
      (d := 16) (m := m) (J := (m:ℤ)^112) (ω := ω) hf
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hj
    exact ⟨j,hl.le,hr,L.anchor h le_rfl (hg j hj).1,L.anchor h hbc (hg j hj).2⟩

def LocalProfiles (L : LineLaw μ) (a : ℝ) (m : ℕ) (f : Ω → ℝ) (ω : Ω) : Prop :=
  AnchorProfile m 5 64 (f ω)
    (L.settledCount (Finset.Ioc 0 ((m:ℤ)^72)) (Set.Ioc a (wideQ a m)) ω / (m:ℝ)^8) ∧
  AnchorProfile m 13 96 (f ω)
    (L.settledCount (Finset.Ioc 0 ((m:ℤ)^112)) (Set.Ioc a (fineQ a m)) ω / (m:ℝ)^16)

private theorem large_profile {A b c : ℝ} {u v : ℕ} (hp : AnchorProfile m u v b A)
    (h : b ≤ c) : AnchorProfile m u v c A := by
  obtain ⟨S,W,γ,C,E,hw,hs,hg,ha,he⟩ := hp
  exact ⟨S,W,γ,C,E,hw,hs,hg,ha,fun hc => he (h.trans_lt hc)⟩

private theorem le_totalBad {ω : Ω} (h : ∀ i, 0 ≤ bad (transform m i ω)) (i : Fin 4) :
    bad (transform m i ω) ≤ totalBad m bad ω :=
  Finset.single_le_sum (f := fun j => bad (transform m j ω))
    (fun j _ => h j) (Finset.mem_univ i)

theorem field_profiles (hn : ∀ᵐ ω ∂μ, 0 ≤ bad ω)
    (hp : ∀ᵐ ω ∂μ, LocalProfiles L a m bad ω) :
    ∀ᵐ ω ∂μ, (field L a m (totalBad m bad) ω).Profiles m := by
  filter_upwards [ae_transforms m hn,ae_transforms m hp] with ω hz hp'
  intro i
  exact ⟨large_profile (hp' i).1 (le_totalBad hz i),large_profile (hp' i).2 (le_totalBad hz i)⟩

theorem field_fromLines (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2)
    (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ bad ω)
    (hg : ∀ᵐ ω ∂μ, bad ω < 1 → GoodIndices L a m ω)
    (hp : ∀ᵐ ω ∂μ, LocalProfiles L a m bad ω) :
    ∀ᵐ ω ∂μ, (field L a m (totalBad m bad) ω).FromLines m := by
  obtain ⟨hb,hbc⟩ := scales a hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpow : (m:ℝ)^80 ≠ 0 := by positivity
  filter_upwards [ae_balance h hm hw hx (totalBad m bad),ae_transforms m hn,
    ae_transforms m hg, field_profiles hn hp,
    ae_transforms m (h.inside _ hb (by linarith [h.small])),
    ae_transforms m (h.inside _ (hb.trans_le hbc) (by linarith [h.small]))]
    with ω he hz hg' hp' hu hv
  refine ⟨(hz 0).trans (le_totalBad hz 0),he,fun i => ?_,fun i => ?_,fun i => ?_,?_,hp'⟩
  · exact mul_div_cancel₀ _ hpow
  · exact mul_div_cancel₀ _ hpow
  · simp only [field,sampleCut,LineLaw.strip,LineLaw.initialCount,LineLaw.settledCount,
      LineLaw.tally_card]
    positivity
  · intro he i
    exact cut_from_lines hm i _ (hu i) (hv i) (hg' i ((le_totalBad hz i).trans_lt he))

theorem field_valid (h : L.Plateau a) (hm : 1 ≤ m) (hw : wideQ a m < 1/2)
    (hx : ∀ᵐ ω ∂μ, (L.line 0 ω).x 0 = x ω)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ bad ω)
    (hg : ∀ᵐ ω ∂μ, bad ω < 1 → GoodIndices L a m ω)
    (hp : ∀ᵐ ω ∂μ, LocalProfiles L a m bad ω) :
    ∀ᵐ ω ∂μ, (field L a m (totalBad m bad) ω).Valid := by
  filter_upwards [field_fromLines h hm hw hx hn hg hp] with ω hg'
  exact hg'.valid hm

end IID
end PopStack
end
end
