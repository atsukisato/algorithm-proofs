module

public import PopStack.UniformCut
public import PopStack.SparseTail
public import PopStack.GapBridge

/-!
# Almost sure scarcity of odd gaps in linear windows

Use finite uniform permutations obtained by ranking deterministic
restrictions of the input line. Exponential concentration and
Borel–Cantelli allow a reference time from a fixed finite set.
The sublinear initial runs guarantee agreement on the entire interior
window, even when that reference time varies with the window size.
-/

@[expose] public section
noncomputable section
namespace PopStack.IID
open MeasureTheory Filter Finset Topology
open scoped Classical

private def restricted (n : ℕ) (o : ℤ) (ω : Ω) : Perms n :=
  tupleRank (segment n o (x ω))

private theorem restricted_mass (n : ℕ) (o : ℤ) (π : Perms n) :
    μ.real {ω | restricted n o ω = π} = 1 / (Fintype.card (Perms n):ℝ) := by
  have e : {ω | restricted n o ω = π} =
      Set.univ ×ˢ {u | tupleRank (segment n o u) = π} := by
    ext ω
    exact ⟨fun h => ⟨Set.mem_univ _,h⟩, fun h => h.2⟩
  rw [e,μ,measureReal_prod_prod,probReal_univ,one_mul,segment_mass]

private theorem count_failure (n : ℕ) (o : ℤ) (r : ℕ) (η : ℝ) :
    μ.real {ω | η*n < localCount (restricted n o ω) r} ≤ localFraction n r η := by
  let A := univ.filter fun π : Perms n => η*n < localCount π r
  let E := fun π => {ω | restricted n o ω = π}
  have hs : {ω | η*n < localCount (restricted n o ω) r} ⊆ ⋃ π ∈ A, E π :=
    fun ω h => Set.mem_iUnion₂.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le A E).trans ?_)
  have he (π : Perms n) : μ.real (E π) = 1 / (Fintype.card (Perms n):ℝ) :=
    restricted_mass _ _ _
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact le_rfl

private theorem ae_small_count (h : law.NoPlateau) (η : ℝ) (hη : 0 < η)
    (B : ℕ) (hB : 1 ≤ B) (o : ℕ → ℤ) :
    ∃ R : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop,
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧ (localCount (restricted (B*t) (o t) ω) r : ℝ) ≤ η * (B*t:ℕ) := by
  have hs := sparse_of_pivots (sparse law (sample_start 0) h)
  obtain ⟨R,c,hc,ht⟩ := local_tail_uniform hs η hη
  let E := fun t : ℕ => {ω | ¬ ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
    (localCount (restricted (B*t) (o t) ω) r : ℝ) ≤ η * (B*t:ℕ)}
  have large (t : ℕ) : t ≤ B*t := by simpa using Nat.mul_le_mul_right t hB
  have tend : Tendsto (fun t : ℕ => B*t) atTop atTop :=
    tendsto_atTop_mono large tendsto_id
  have bound : ∀ᶠ t : ℕ in atTop, μ.real (E t) ≤ (t:ℝ)^0 * (1 * Real.exp (-c*t)) := by
    filter_upwards [tend.eventually ht] with t h₁
    obtain ⟨r,hr,hr',hb⟩ := h₁
    have sub : E t ⊆ {ω | η*(B*t:ℕ) < localCount (restricted (B*t) (o t) ω) r} :=
      fun _ he => lt_of_not_ge fun le => he ⟨r,hr,hr',le⟩
    rw [pow_zero,one_mul,one_mul]
    refine (measureReal_mono sub).trans ((count_failure _ _ _ _).trans (hb.trans ?_))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by exact_mod_cast large t)
      (by linarith : -c ≤ 0))
  have hv := ae_avoid_eventually (E := E)
    (Deviation.polynomial_tail 0 2 1 c hc (fun _ => measureReal_nonneg) bound)
  refine ⟨R, ?_⟩
  filter_upwards [hv] with ω hω
  exact hω.mono fun _ hn => of_not_not hn

/-- Inverting the rank map recovers the real labels on the entire window. -/
private theorem restricted_labels (n : ℕ) (o : ℤ) {ω : Ω}
    (hd : Function.Injective (x ω)) (hb : ∀ i, x ω i ∈ Set.Ioo (0:ℝ) 1) :
    ∃ d : ℕ → ℝ, StrictMono d ∧ ∀ j : ℤ, 0 ≤ o+j → o+j < n →
      AtLabel (input (restricted n o ω)) d (o+j) (x ω j) := by
  let v := segment n o (x ω)
  refine ⟨expand v, expand_strict ?_ (fun i => (hb _).2), ?_⟩
  · intro i j he
    have eq : (i.val:ℤ)-o = j.val-o := hd he
    exact Fin.ext (by omega)
  · intro j hl hr
    let i : Fin n := ⟨(o+j).toNat,by omega⟩
    refine ⟨hl,(tupleRank v i).val,?_,?_⟩
    · rw [input,List.getElem?_ofFn,dite_eq_left (by omega)]
      rfl
    · rw [expand_rank]
      dsimp only [v,segment,i]
      rw [show ((o+j).toNat:ℤ)-o = j by omega]

private theorem local_labels (w : ThresholdLine) {n : ℕ} (π : Perms n)
    (o : ℤ) (d : ℕ → ℝ) (hd : StrictMono d) (t : ℕ)
    (first : ∀ i l r : ℤ, |i| ≤ o-2*t →
      LineRun (w.x 0) l r → l ≤ i → i ≤ r → r-l ≤ (t:ℤ))
    (lo : 0 < t) (eq : (n:ℤ) = 2*o)
    (init : ∀ j : ℤ, 0 ≤ o+j → o+j < n → AtLabel (input π) d (o+j) (w.x 0 j))
    (s : ℕ) (hs : 1 ≤ s) (i : ℤ) (hi : |i| + 3*s ≤ o-2*t) :
    AtLabel (row (input π) s) d (o+i) (w.x s i) := by
  induction s, hs using Nat.le_induction generalizing i with
  | base =>
    obtain ⟨l,r,run,hl,hr⟩ := w.cover 0 i
    have sz := first _ _ _ (by omega) run hl hr
    have hi' := abs_le.mp (show |i| ≤ o-2*t-3 by omega)
    apply extend_run w run hl hr _ _ _ hd
    intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    exact init j (by omega) (by omega)
  | succ s hs ih =>
    obtain ⟨l,r,run,hl,hr⟩ := w.cover s i
    have sz := w.short hs run
    rw [row]
    apply extend_run w run hl hr _ _ _ hd
    intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    have hh := abs_le.mp (show |i| ≤ o-2*t-3*(s+1:ℕ) by omega)
    apply ih
    rw [← le_sub_iff_add_le,abs_le]
    omega

private theorem odd_bound (C t R : ℕ) (ht : 3*R+2 ≤ t)
    {ω : Ω} (hd : Function.Injective (x ω)) (hb : ∀ i, x ω i ∈ Set.Ioo (0:ℝ) 1)
    (h₀ : (sample 0 ω).x 0 = x ω)
    (first : ∀ i l r : ℤ, |i| ≤ ((↑(C+1:ℕ):ℤ)*t) →
      LineRun ((sample 0 ω).x 0) l r → l ≤ i → i ≤ r → 1*(r-l) ≤ (t:ℤ))
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ R) :
    (oddGaps ((sample 0 ω).down r) (Icc (-((C:ℤ)*t)) ((C:ℤ)*t))).card ≤
      localCount (restricted (2*(C+3)*t) (((C:ℤ)+3)*t) ω) r := by
  let n := 2*(C+3)*t
  let o := ((C:ℤ)+3)*t
  have on : (n:ℤ) = 2*o := by unfold n o; push_cast; ring
  have eo : o - 2*t = (C:ℤ)*t + t := by unfold o; ring
  have e : ((↑(C+1:ℕ):ℤ)*t) = (C:ℤ)*t + t := by push_cast; ring
  rw [e] at first
  obtain ⟨d,hm,init⟩ := restricted_labels n o hd hb
  rw [← h₀] at init
  have lab := local_labels (sample 0 ω) _ o d hm t (by simpa only [eo,one_mul] using first)
    (by omega) on init r hr
  apply gap_bridge (o := o)
  · intro a ha b hbb j h₁ h₂
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1.trans h₁,h₂.trans (mem_Icc.mp hbb).2⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have p := lab i (by rw [eo,← le_sub_iff_add_le,abs_le]; omega)
  have q := lab (i+1) (by rw [eo,← le_sub_iff_add_le,abs_le]; omega)
  rw [← add_assoc] at q
  exact p.desc_iff q hm

/-- For every target accuracy the reference row can be chosen in a
fixed finite range for all sufficiently large window sizes. -/
theorem rare_gaps (h : law.NoPlateau) (C k : ℕ) :
    ∀ᵐ ω ∂μ, ∃ R : ℕ, ∀ᶠ t : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ r ≤ R ∧
      k * (oddGaps ((sample 0 ω).down r) (Icc (-((C:ℤ)*t)) ((C:ℤ)*t))).card ≤ t := by
  let B := 2*(C+3)
  let o := fun t : ℕ => ((C:ℤ)+3)*t
  let η := 1 / (((k:ℝ)+1)*B)
  have hB : 1 ≤ B := by unfold B; omega
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R,hR⟩ := ae_small_count h η hη B hB o
  filter_upwards [hR,ae_distinct,ae_labels,sample_start 0,short_first (C+1) 1]
    with ω hR' hd hb h₀ hf
  refine ⟨R, ?_⟩
  filter_upwards [hR',hf,eventually_ge_atTop (3*R+2)] with t ht hf' ht'
  obtain ⟨r,hr,hr',hm⟩ := ht
  refine ⟨r,hr,hr', ?_⟩
  apply (Nat.mul_le_mul_left k (odd_bound C t R ht' hd hb h₀ (by simpa using hf') r hr hr')).trans
  let s := localCount (restricted (B*t) (o t) ω) r
  have hs : (s:ℝ) ≤ (t:ℝ)/((k:ℝ)+1) := by
    refine hm.trans (le_of_eq ?_)
    unfold η
    rw [Nat.cast_mul B t]
    field_simp
  have hs' := (le_div_iff₀' (by positivity : (0:ℝ) < (k:ℝ)+1)).mp hs
  have hv : (k:ℝ)*s ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) s]
  change k*s ≤ t
  exact_mod_cast hv

end PopStack.IID
end
end
