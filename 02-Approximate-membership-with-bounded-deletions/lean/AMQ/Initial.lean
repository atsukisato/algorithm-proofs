module

public import AMQ.Arena
public import AMQ.StartLaw
public import AMQ.Replay
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Initializing the experiment from a correct membership filter

Once the sets of old and fresh labels and the reservoir are fixed,
every branch is a legal tape-independent history. This is the point
where the filter's false-positive bound is needed.
-/

namespace AMQ

noncomputable section
open scoped Classical
open Finset Real Terminal

variable {τ : Type} {u m n k b d h i D K v : ℕ} {ε P : ℝ}
    {M : Machine u τ (Fin (2^m))} {μ : τ → ℝ} {V : Finset (Fin u)}

namespace Initial

def accepted (M : Machine u τ (Fin (2^m))) (V : Finset (Fin u)) (t : τ) (f : Fin (2^m)) :=
  M.accepted t f ∩ V

/-- The chronological deletion order is increasing. Lists of updates
store the newest element first. -/
def edge (W : Finset (Fin u)) (Z : Fin d → Fin u) : Replay.Edge u :=
  ⟨W.sort (· ≥ ·), List.ofFn Z⟩

def advance (M : Machine u τ (Fin (2^m))) (t : τ) (f : Fin (2^m))
    (W : Finset (Fin u)) (Z : Fin d → Fin u) :=
  Replay.visit M t f [edge W Z]

/-- Along real paths, the current set still contains the entire unused
reservoir, and every insertion yet to be made is fresh. -/
structure Ready (V : Finset (Fin u)) (n D i : ℕ) (w : List (Update u))
    (S : Finset (Fin u)) (z : Fin k → Fin d → Fin u) (r : R u b d h) : Prop where
  legal : Legal n D w S i
  within : S ⊆ V
  budget : i + h*d ≤ D
  valid : Valid S r
  future : ∀ j : Fin k, k-h ≤ j.val → ∀ a, z j a ∈ V \ S
  distinct : Function.Injective (fun x : Fin k × Fin d => z x.1 x.2)

variable {w : List (Update u)} {S : Finset (Fin u)} {z : Fin k → Fin d → Fin u}

private theorem one_edge (hw : Legal n D w S i) (W : Finset (Fin u)) (Z : Fin d → Fin u)
    (hm : W ⊆ S) (hc : W.card = d) (hi : Function.Injective Z)
    (hf : ∀ j, Z j ∉ S) (hb : i+d ≤ D) :
    Legal n D ([edge W Z].flatMap Replay.Edge.ops ++ w)
      ((S \ W) ∪ univ.image Z) (i+d) := by
  have hz : (List.ofFn Z).toFinset = univ.image Z := by
    ext x
    simp [List.mem_ofFn]
  have hp : Replay.Valid S [edge W Z] := by
    constructor
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      simp [edge, hc]
    · simp [edge]
    · simp [edge, List.nodup_ofFn, hi]
    · simpa [Replay.dropped, edge] using hm
    · simp only [Replay.added, edge, List.flatMap_cons, List.flatMap_nil, List.append_nil, hz]
      refine disjoint_left.mpr fun x hx => ?_
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hf _
  have hh := Replay.legal hw hp (by simpa [edge, hc] using hb)
  simpa [Replay.dropped, Replay.added, edge, hc, hz] using hh

theorem Ready.step {r : R u b d (h+1)}
    (a : Ready V n D i w S z r) (hk : h+1 ≤ k) (j : Fin b) :
    Ready V n D (i+d) ([edge (block r j) (fresh z h hk)].flatMap Replay.Edge.ops ++ w)
      ((S \ block r j) ∪ univ.image (fresh z h hk)) z (rest r) := by
  have hf (l : Fin d) : fresh z h hk l ∈ V \ S := a.future _ le_rfl l
  have hinj : Function.Injective (fresh z h hk) := by
    intro x y he
    exact (Prod.mk.inj (a.distinct (a₁ := (⟨k-(h+1), by omega⟩,x))
      (a₂ := (⟨k-(h+1),by omega⟩,y)) he)).2
  have hb := a.budget
  rw [Nat.succ_mul] at hb
  obtain ⟨hsub,hcard⟩ := a.valid.block_ok j
  refine ⟨one_edge a.legal _ _ hsub hcard hinj (fun l => (mem_sdiff.mp (hf l)).2)
    (by omega), ?_, by omega, ⟨a.valid.tail.inj,?_⟩, ?_, a.distinct⟩
  · exact union_subset (sdiff_subset.trans a.within)
      (image_subset_iff.mpr fun l _ => (mem_sdiff.mp (hf l)).1)
  · intro l
    apply mem_union_left
    refine mem_sdiff.mpr ⟨a.valid.tail.mem l, fun he => ?_⟩
    obtain ⟨q,_,hq⟩ := mem_image.mp he
    exact (mem_sdiff.mp (a.valid.head_mem j q)).2 (mem_image.mpr ⟨l,mem_univ _,hq.symm⟩)
  · intro l hl q
    obtain ⟨hu,hn⟩ := mem_sdiff.mp (a.future l (by omega) q)
    refine mem_sdiff.mpr ⟨hu,fun he => ?_⟩
    rcases mem_union.mp he with hm | hm
    · exact hn (mem_sdiff.mp hm).1
    · obtain ⟨g,_,hg⟩ := mem_image.mp hm
      have hu := (Prod.mk.inj (a.distinct (a₁ := (⟨k-(h+1),by omega⟩,g))
        (a₂ := (l,q)) hg)).1
      have hv := congrArg Fin.val hu
      dsimp only at hv
      omega

variable [Fintype τ]

/-- Every surviving old label and every fresh insertion passes the
simultaneous membership tests on all legal continuations. -/
theorem Ready.safe {r : R u b d h} (a : Ready V n D i w S z r) (hk : h ≤ k)
    (hc : Correct n D ε M μ) (t : τ) :
    S ⊆ Safe (accepted M V) (advance M) t (M.run t w) z r hk ∧
    FreshOK (accepted M V) (advance M) t (M.run t w) z r hk := by
  induction h generalizing i w S with
  | zero =>
    rw [Safe, FreshOK]
    exact ⟨fun x hx => mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _,hc.accepts a.legal hx t⟩, a.within hx⟩, trivial⟩
  | succ h ih =>
    have child (j : Fin b) := ih (a.step hk j) (Nat.le_of_succ_le hk)
    constructor
    · intro x hx
      rw [Safe]
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,hc.accepts a.legal hx t⟩, a.within hx⟩, fun j => ?_⟩
      by_cases hb : x ∈ block r j
      · exact .inl hb
      · right
        rw [advance, Replay.replay]
        exact (child j).1 (mem_union_left _ (mem_sdiff.mpr ⟨hx,hb⟩))
    · rw [FreshOK]
      intro j
      dsimp only
      rw [advance, Replay.replay]
      exact ⟨fun l => (child j).1 (mem_union_right _
        (mem_image_of_mem _ (mem_univ l))), (child j).2⟩

/-- A cap violation can increase a cost bounded below by minus one
by at most P+1. The bound is charged on the tape average. -/
private theorem cap_charge {f g a : τ → ℝ} {B L : ℝ}
    (hc : Correct n D ε M μ) (hK : 0 < K) (hP : 0 ≤ P)
    (ha : ∀ t, 0 ≤ a t) (hf : ∀ t, -1 ≤ f t)
    (hg : ∀ t, g t = if K < a t then P else f t)
    (he : ∑ t, μ t * a t ≤ B) (h : ∑ t, μ t * f t ≤ L) :
    ∑ t, μ t * g t ≤ L + (P+1) * B / K := by
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have point (t) : g t ≤ f t + (P+1)/K * a t := by
    rw [hg]
    split
    · next hgt =>
      have hs := mul_le_mul_of_nonneg_left hgt.le
        (show 0 ≤ (P+1)/(K : ℝ) by positivity)
      rw [div_mul_cancel₀ _ hk.ne'] at hs
      linarith only [hs,hf t]
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (ha t))
  refine (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (point t) (hc.nonneg t)).trans ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (μ _) ((P+1)/(K : ℝ)), ← mul_sum]
  refine add_le_add h ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Ready.score {r : R u b d h} (a : Ready V n D i w S z r) (hk : h ≤ k)
    (hc : Correct n D ε M μ) (he : 0 < ε) (hv : 0 < V.card)
    (hb : 0 < b) (hK : 0 < K) (hP : 0 ≤ P) :
    (∑ t, μ t * avgCost (accepted M V) (advance M) K (ε*V.card) P
      t (M.run t w) z r hk) ≤
      n / (ε*V.card) + (h+1) * ((P+1) * (n+ε*V.card) / K) := by
  let H := ε * V.card
  have hH : 0 < H := by unfold H; positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  induction h generalizing i w S with
  | zero =>
    let A := fun t => ((accepted M V t (M.run t w)).card : ℝ)
    have hn (t) : 0 ≤ A t := Nat.cast_nonneg _
    have hbase : (∑ t, μ t * (A t / H - 1)) ≤ n / H := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hc.total, ← mul_div_assoc, ← sum_div]
      have ha : (∑ t, μ t * A t) ≤ n + H := hc.expected_in he.le a.legal V
      have hi := div_le_div_of_nonneg_right ha hH.le
      rw [add_div, div_self hH.ne'] at hi
      linarith only [hi]
    rw [Nat.cast_zero, zero_add,one_mul]
    exact cap_charge (a := A) (f := fun t => A t / H - 1) hc hK hP hn
      (fun t => by linarith only [div_nonneg (hn t) hH.le]) (fun t => by rw [avgCost])
      (hc.expected_in he.le a.legal V) hbase
  | succ h ih =>
    let A := fun t => ((accepted M V t (M.run t w)).card : ℝ)
    let cost := fun (t : τ) (j : Fin b) =>
      avgCost (accepted M V) (advance M) K H P t
        (advance M t (M.run t w) (block r j) (fresh z h hk)) z
        (rest r) (Nat.le_of_succ_le hk)
    let L := n / H + (h+1) * ((P+1) * (n+H) / K)
    have hchild (j) : ∑ t, μ t * cost t j ≤ L := by
      simp only [cost, advance, Replay.replay]
      exact ih (a.step hk j) (Nat.le_of_succ_le hk)
    have havg : (∑ t, μ t * ((∑ j, cost t j) / b)) ≤ L := by
      simp only [← mul_div_assoc, mul_sum, ← sum_div]
      rw [sum_comm, div_le_iff₀ hb']
      simpa [mul_comm] using sum_le_card_nsmul univ _ L (fun j _ => hchild j)
    have hfloor (t) : -1 ≤ (∑ j, cost t j) / b := by
      rw [le_div_iff₀ hb']
      have hf (j) : -1 ≤ cost t j :=
        avgCost_lower _ _ _ _ _ _ _ _ _ _ hb hH (by linarith only [hP])
      simpa using sum_le_sum (s := univ) (fun j _ => hf j)
    apply le_trans (b := L + (P+1) * (n+H) / K)
    · exact cap_charge (a := A) hc hK hP (fun _ => Nat.cast_nonneg _) hfloor
        (fun t => by rw [avgCost]) (hc.expected_in he.le a.legal V) havg
    · unfold L H
      rw [Nat.cast_succ]
      exact le_of_eq (by ring)

/-- The initial insertion history depends only on the old set. -/
private def seed (n D : ℕ) (s : Finset (Fin u)) : List (Update u) :=
  if hs : s.card = n then StartLaw.insertions n D s hs else []

private theorem ready {r : Fin (k*(b*d)) → Fin u}
    (hs : StartLaw.Valid V n S z r) (hD : k*d ≤ D) :
    Ready V n D 0 (seed n D S) S z (unflat r) := by
  refine ⟨?_,hs.old,by simpa using hD,?_,fun j _ => hs.fresh j,hs.distinct⟩
  · rw [seed, dite_eq_left hs.size]
    exact StartLaw.insertions_legal n D S hs.size
  · constructor
    · rw [flat_unflat]
      exact hs.injective
    · rw [flat_unflat]
      exact hs.subset

private theorem score_average (B : StartLaw n D k d b v ε M μ V) (hD : k*d ≤ D)
    (he : 0 < ε) (hb : 0 < b) (hK : 0 < K) (hP : 0 ≤ P) :
    B.law.avg (fun x => avgCost (accepted M V) (advance M) K (ε*V.card) P
        (StartLaw.T x) (B.F x) (B.Z x) (unflat (B.R x)) (le_refl k)) ≤
    n / (ε*v) + (k+1) * (P+1) * (n+ε*v) / K := by
  let f := fun t s z r => avgCost (accepted M V) (advance M) K (ε*V.card) P
    t (M.run t (seed n D s)) z (unflat (b := b) (d := d) r) (le_refl k)
  have hv : 0 < V.card := B.card.symm ▸ B.positive
  have hf (x : StartLaw.Sample μ v n) :
      M.run (StartLaw.T x) (seed n D (B.S x)) = B.F x := by
    rw [seed, dite_eq_left (B.card_S x)]
    rfl
  apply le_trans (b := B.law.avg fun x => f (StartLaw.T x) (B.S x) (B.Z x) (B.R x))
  · apply le_of_eq
    refine B.law.avg_congr fun x => ?_
    unfold f
    rw [hf]
  · apply B.avg_le
    intro s z r h
    apply ((ready h hD).score (le_refl k) B.correct he hv hb hK hP).trans
    rw [B.card]
    exact le_of_eq (by ring)

end Initial

open Initial

/-- Every correct m-bit filter supplies an initial experiment. The two
independent orders in StartLaw generate the input and its reservoir.
The real-path score includes all k+1 possible cap violations. -/
theorem Correct.initial [Fintype τ] (hc : Correct n D ε M μ)
    (V : Finset (Fin u)) (hV : V.card = v)
    (hn : 0 < n) (hv : 0 < v) (he : 0 < ε) (hb : 0 < b) (hd : 0 < d)
    (hK : 0 < K) (hP : 0 ≤ P) (hcap : log K - log (ε*v) ≤ P)
    (hD : k*d ≤ D) (hsize : 2 * (n+k*d) ≤ v) (hres : k*(b*d) ≤ n) :
    ∃ a : Arena τ u m k b d,
      a.n = n ∧ a.K = K ∧ a.V.card = v ∧ a.ε = ε ∧ a.P = P ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Law Ω) (x : Ω → a.Row k),
        (∀ i, (x i).Valid (le_refl k) n) ∧
        Arena.Rich p x n (2 * ((n : ℝ) + k * (d : ℝ))^2 / v) ∧
        p.avg (fun i => (x i).score (le_refl k)) ≤
          n / (ε*v) + (k+1) * (P+1) * (n+ε*v) / K := by
  let B : StartLaw n D k d b v ε M μ V := ⟨hc,hV,hv,hsize,hres⟩
  let a : Arena τ u m k b d :=
    ⟨n,V,accepted M V,advance M,K,ε,P,hn,by omega,hK,he,hb,hd,
      by linarith only [hP], by rw [hV]; exact hcap⟩
  let x : StartLaw.Sample μ v n → a.Row k :=
    fun z => ⟨StartLaw.T z, B.F z, B.Z z, B.S z, unflat (B.R z)⟩
  refine ⟨a,rfl,rfl,hV,rfl,rfl,StartLaw.Sample μ v n,inferInstance,B.law,x,
    ?_,?_,score_average B hD he hb hK hP⟩
  · intro j
    have hj := B.valid j
    have hr := ready hj hD
    have hs := hr.safe (le_refl k) hc (StartLaw.T j)
    rw [seed, dite_eq_left hj.size] at hs
    exact ⟨hj.size,hj.old,fun l q => (mem_sdiff.mp (hj.fresh l q)).1,
      fun l q => (mem_sdiff.mp (hj.fresh l q)).2,hr.valid,hs.1,
      fun _ h => by omega,hs.2⟩
  · constructor
    · change ((n : ℝ) + k * (d : ℝ)) * log V.card - _ - _ ≤ _
      rw [hV]
      exact B.H_source
    · change _ ≤ B.law.H (fun j => flat (unflat (B.R j)))
        (fun j => (StartLaw.T j,B.F j,B.Z j,B.S j))
      simp only [flat_unflat,B.H_reserve]
      exact sub_le_self _ (by positivity)

end
end AMQ
