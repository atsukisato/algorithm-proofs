module

public import PopStack.Mesh
public import PopStack.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Realizing each profile from a sample of the infinite line -/
@[expose] public section
noncomputable section
namespace PopStack.Mesh
open Finset Filter MeasureTheory IID Deviation
open scoped Classical

def chosen (ω : Ω) (W : Finset ℤ) (b c : ℝ) :=
  W.filter fun i => ω ∈ law.settledIn i (Set.Ioc b c)

def pieces (ω : Ω) (W : Finset ℤ) (a γ : ℝ) (j : ℕ) :=
  chosen ω W (a+j*γ) (a+(j+1:ℕ)*γ)

theorem pieces_eq (ω : Ω) (W : Finset ℤ) (a γ : ℝ) (hg : 0 ≤ γ) (j : ℕ) :
    prefixSites (pieces ω W a γ) j = chosen ω W a (a+j*γ) := by
  induction j with
  | zero => simp [prefixSites,chosen,LineLaw.settledIn]
  | succ j ih =>
    rw [prefixSites,ih,pieces]
    have h0 : a ≤ a + (j:ℝ)*γ := le_add_of_nonneg_right (by positivity)
    have h1 : a + (j:ℝ)*γ ≤ a + (↑(j+1:ℕ):ℝ)*γ := by
      push_cast
      linarith
    ext i
    simp only [chosen,mem_union,mem_filter,LineLaw.settledIn,Set.mem_ofPred_eq,Set.mem_Ioc]
    constructor
    · rintro (⟨h,y,hy,hb,hc⟩|⟨h,y,hy,hb,hc⟩)
      · exact ⟨h,y,hy,hb,hc.trans h1⟩
      · exact ⟨h,y,hy,h0.trans_lt hb,hc⟩
    · rintro ⟨h,y,hy,hb,hc⟩
      rcases le_or_gt y (a+j*γ) with he|he
      · exact Or.inl ⟨h,y,hy,hb,he⟩
      · exact Or.inr ⟨h,y,hy,he,hc⟩


theorem origins (ω : Ω) (p : Tracks (sample 0 ω).x) :
    ∃ o : ℤ → ℤ, ∀ i y, (sample 0 ω).Settles i y →
      p.Settled i (o i) ∧ (sample 0 ω).x 0 (o i) = y := by
  have h (i : ℤ) : ∃ z, ∀ y, (sample 0 ω).Settles i y →
      p.Settled i z ∧ (sample 0 ω).x 0 z = y := by
    by_cases hi : (sample 0 ω).Stationary i
    · obtain ⟨y,hy⟩ := hi
      obtain ⟨z,hz,he⟩ := (p.settled_iff (w := sample 0 ω) i y).mp (eventually_atTop.mp hy)
      exact ⟨z,fun _ hu => ⟨hz,he.trans ((sample 0 ω).settles_unique hy hu)⟩⟩
    · exact ⟨0,fun y hy => (hi ⟨y,hy⟩).elim⟩
  exact Classical.axiomOfChoice h


theorem profile {m u v : ℕ} {ω : Ω} {q ρ a bad : ℝ}
    (init : (sample 0 ω).x 0 = x ω) (hd : Function.Injective (x ω))
    (hm : 144 ≤ m) (hu : 5 ≤ u) (ha : 1/4 ≤ a)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hq : q+2*ρ ≤ 1/2)
    (hm' : 8 ≤ ρ*m) (hb : a+((m:ℝ)^v)⁻¹ ≤ q)
    (ok : bad < 1 → ω ∉ failure a q ρ m u v) :
    AnchorProfile m u v bad (law.settledCount (Ioc 0 ((m:ℤ)^(3+u+v)))
      (Set.Ioc a (a+((m:ℝ)^v)⁻¹)) ω / (m:ℝ)^(3+u)) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : 144 ≤ (m:ℝ) := by exact_mod_cast hm
  have hγ : 0 < width m v := by unfold width; positivity
  have ha' : 0 ≤ a-width m v := by
    have h : 4 ≤ (m:ℝ)^3 * (m:ℝ)^v := by
      have z := pow_le_pow_right₀ hm1 (show 1 ≤ 3 by decide)
      rw [pow_one] at z
      exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm1))
    have hh : width m v ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    linarith
  let W := sites m u v
  let S := pieces ω W a (width m v)
  have e : prefixSites S (m^3) = chosen ω W a (a+((m:ℝ)^v)⁻¹) := by
    rw [pieces_eq ω W a _ hγ.le,Nat.cast_pow,width_mul hm0]
  have hs : prefixSites S (m^3) ⊆ W := e ▸ filter_subset _ _
  have hW : W = Ioc (0:ℤ) ((m:ℤ)^(3+u+v)) := by simp [W,sites,length]
  have sc := scale hm0 u v
  refine AnchorProfile.of_source (C := 144) (E := width m v * W.card/m)
    (card_sites m u v) hs sc ?_ ?_
  · rw [div_mul_cancel₀ _ (by positivity),e,← hW,LineLaw.settledCount,LineLaw.tally_card]
    rfl
  intro hbad
  let p := (sample 0 ω).tracking (init.symm ▸ hd)
  obtain ⟨o,ho⟩ := origins ω p
  let lines (j : ℕ) := sample (a+j*width m v) ω
  refine ⟨_,p,lines,o,?_,hm2,?_⟩
  · refine grid_source (a := a) p init (fun b => ⟨sample b ω,rfl,rfl⟩)
      (fun _ _ => rfl) (fun _ _ => rfl) hp hp' hq hm1 hm' hγ ha' ?_ ?_ ?_
      (cover u v m hu hm) (ok hbad) (marks_mem a m v)
      (fun _ _ => filter_subset _ _) ?_
    · rwa [Nat.cast_pow,width_mul hm0]
    · exact (pow_le_pow_right₀ hm1 (show 3 ≤ u by omega)).trans_eq sc.symm
    · refine ⟨1, (length m u v:ℤ),?_⟩
      ext i
      simp only [sites,mem_Ioc,mem_Icc]
      omega
    · intro j _ i hi
      obtain ⟨y,hy,hb',hc⟩ := (mem_filter.mp hi).2
      have ht := ho i y hy
      refine ⟨ht.1,?_⟩
      rw [ht.2]
      exact ⟨hb',hc⟩
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact sc.le


theorem local_estimates {a q ρ : ℝ} {m : ℕ} {bad : Ω → ℝ} (ha : 1/4 ≤ a)
    (hm : 3072 < m) (hw : wideQ a m ≤ q) (hq : q+2*ρ ≤ 1/2)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hm' : 8 ≤ ρ*m)
    (ok : ∀ ω, bad ω < 1 → ω ∉ failure a q ρ m 5 64 ∧ ω ∉ failure a q ρ m 13 96) :
    (∀ᵐ ω ∂μ, bad ω < 1 → GoodIndices law a m ω) ∧
      ∀ᵐ ω ∂μ, LocalProfiles law a m bad ω := by
  have hf := (scales a (by omega : 1 ≤ m)).2.trans hw
  have hm1 : 144 ≤ m := by omega
  constructor
  · filter_upwards [sample_start 0] with ω hω
    intro hh i hi
    have hmem : i ∈ sites m 13 96 := by
      simpa only [sites,length,Nat.cast_pow] using hi
    have hv := grid_local (show ω ∉ gridFailure _ _ _ _ _ _ from (ok ω hh).2)
      ((cover 13 96 m (by decide) hm1).subset hmem)
    exact ⟨(good_cut hp hp' hq hm' hv (sample (fineQ a m) ω) hω hf).1,
      (good_cut hp hp' hq hm' hv (sample (wideQ a m) ω) hω hw).1⟩
  · filter_upwards [sample_start 0,ae_distinct] with ω hω hd
    exact ⟨profile (u := 5) (v := 64) hω hd hm1 (by decide) ha hp hp' hq hm' hw
      (fun h => (ok ω h).1),profile (u := 13) (v := 96) hω hd hm1 (by decide) ha hp hp' hq hm'
      hf (fun h => (ok ω h).2)⟩

end PopStack.Mesh
end
end
