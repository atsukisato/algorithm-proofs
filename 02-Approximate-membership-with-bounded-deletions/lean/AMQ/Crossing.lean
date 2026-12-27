module

public import AMQ.Branch
public import AMQ.Landing
public import AMQ.PrefixLoss

@[expose] public section

/-!
# Crossing two conditional draws

The left draw determines the deletion block and the resulting machine
state. The right draw supplies the old set. All coordinates of the
context agree, including the labels of the remaining reservoir. The
left marginal therefore gives the score, and the right marginal gives
both entropy bounds before any trimming.
-/

namespace AMQ.Arena

noncomputable section

open Real Finset Terminal Law
open scoped Classical

variable {τ : Type} {u m k b d h N M : ℕ} {a : Arena τ u m k b d} {hk : h+1 ≤ k}

/-- The context and a proposed deletion block determine the entire
test below that block. The last coordinate is the auxiliary record. -/
def crossSafe (a : Arena τ u m k b d) (hk : h+1 ≤ k)
    (c : τ × Fin (2^m) × (Fin k → Fin d → Fin u) ×
      (Fin (h*(b*d)) → Fin u) × Cert u h) (w : Fin d → Fin u) : Finset (Fin u) :=
  Safe a.A a.advance c.1
    (a.advance c.1 c.2.1 (univ.image w) (fresh c.2.2.1 h hk))
    c.2.2.1 (unflat c.2.2.2.1) (Nat.le_of_succ_le hk)

theorem Row.crossSafe_eq (x : a.Row (h+1)) (hk : h+1 ≤ k) (e : Cert u h) (i : Fin b) :
    a.crossSafe hk (x.ctx e) (x.W i) = (x.child hk i).keep (Nat.le_of_succ_le hk) := by
  simp only [crossSafe, ctx, U, unflat_flat, W, child, keep, block]

namespace Row

variable {s t : a.Row (h+1)} {i : Fin b} {e f : Cert u h}

/-- Remaining deletion labels, being distinct from the chosen block,
are all safe at the child. -/
theorem Valid.rest_kept (hs : s.Valid hk N) (i : Fin b) (j : Fin (h*(b*d))) :
    s.U j ∈ (s.child hk i).keep (Nat.le_of_succ_le hk) := by
  apply hs.kept i
  refine mem_sdiff.mpr ⟨hs.labels.tail.mem j,?_⟩
  intro hm
  obtain ⟨l,_,hl⟩ := mem_image.mp hm
  exact (mem_sdiff.mp (hs.labels.head_mem i l)).2 (mem_image.mpr ⟨j,mem_univ _,hl.symm⟩)

/-- Both earlier insertions and this stage's new block are safe at
the child. Earlier insertion labels do not occur in the deletion set. -/
private theorem Valid.child_past (hs : s.Valid hk N) (i : Fin b)
    (l : Fin k) (hl : l.val < k-h) (j : Fin d) :
    s.Z l j ∈ (s.child hk i).keep (Nat.le_of_succ_le hk) := by
  by_cases he : l.val < k-(h+1)
  · have hm := hs.past l he j
    rw [keep,Safe] at hm
    exact ((mem_filter.mp hm).2 i).resolve_left fun ha =>
      hs.sep l j ((hs.labels.block_ok i).1 ha)
  · have hx : l = ⟨k-(h+1),by omega⟩ := Fin.ext (by simp; omega)
    have hr := hs.future
    rw [FreshOK] at hr
    rw [hx]
    exact (hr i).1 j

/-- Written using the right draw's common coordinates so that the
pre-transition conditioning information is exactly its old context. -/
private def crossed (hk : h+1 ≤ k) (i : Fin b) (s t : a.Row (h+1)) : a.Landing h :=
  ⟨⟨t.T,a.advance t.T t.F (block s.R i) (fresh t.Z h hk),t.Z,t.S,rest t.R⟩,
    t.F,block s.R i⟩

private theorem crossed_eq (hk : h+1 ≤ k) (i : Fin b) (he : s.ctx e = t.ctx f) :
    crossed hk i s t =
      ⟨{s.child hk i with S := t.S},s.F,block s.R i⟩ := by
  simp only [ctx,Prod.mk.injEq] at he
  have hr : rest s.R = rest t.R := (flatEquiv u b d h).injective he.2.2.2.1
  simp only [crossed,child,he.1,he.2.1,he.2.2.1,hr]

private theorem crossed_valid (hs : s.Valid hk N) (ht : t.Valid hk N)
    (hc : (a.A s.T s.F).card ≤ a.K) (i : Fin b) (he : s.ctx e = t.ctx f) :
    (crossed hk i s t).Valid hk N := by
  rw [crossed_eq hk i he]
  simp only [ctx,Prod.mk.injEq] at he
  have hr : rest s.R = rest t.R := (flatEquiv u b d h).injective he.2.2.2.1
  have hf := hs.future
  rw [FreshOK] at hf
  refine ⟨ht.size,ht.old,hs.ins,?_,?_,hs.child_past i,(hf i).2,hs.rest_kept i,
    rfl,(hs.labels.block_ok i).2,?_,hc⟩
  · change ∀ j l, s.Z j l ∉ t.S
    rw [he.2.2.1]
    exact ht.sep
  · change Terminal.Valid t.S (rest s.R)
    rw [hr]
    exact ht.labels.tail
  · exact (hs.labels.block_ok i).1.trans
      (hs.safe.trans (safe_subset _ _ _ _ _ _ _))

private theorem crossed_score (hk : h+1 ≤ k) (i : Fin b) (he : s.ctx e = t.ctx f) :
    (crossed hk i s t).x.score (Nat.le_of_succ_le hk) = s.value hk i := by
  rw [crossed_eq hk i he]
  rfl

private theorem crossed_loss (hs : s.Valid hk N) (i : Fin b) (he : s.ctx e = t.ctx f) :
    (crossed hk i s t).loss (Nat.le_of_succ_le hk) =
      (t.pool \ (s.child hk i).keep (Nat.le_of_succ_le hk)).card := by
  rw [crossed_eq hk i he]
  change (t.S \ (s.child hk i).keep _).card = _
  have hu : s.U = t.U := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
    (Prod.mk.inj he).2).2).2).1
  have hsub : univ.image t.U ⊆ (s.child hk i).keep (Nat.le_of_succ_le hk) := by
    rw [← hu]
    exact image_subset_iff.mpr fun j _ => hs.rest_kept i j
  congr 1
  ext a
  simp only [pool, mem_sdiff]
  exact ⟨fun h => ⟨⟨h.1, fun h' => h.2 (hsub h')⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end Row


variable {Ω : Type} [Fintype Ω] {p : Law Ω} {x : Ω → a.Row (h+1)} {E : Ω → Cert u h}
    {r₀ r z ρ l : ℝ} {i : Fin b}

/-- Cross at any fixed prefix length. Both source and reservoir
entropies are measured before trimming. Loss is measured on the full
old set and equals the prefix loss because all future labels are safe. -/
theorem crossing (hv : ∀ j, (x j).Valid hk N)
    (hc : ∀ j, (a.A (x j).T (x j).F).card ≤ a.K)
    (hr : Rich p x N r₀) (hp : Pick p x E hk N r z ρ i) (hrle : r₀ ≤ r)
    (hlow : ∀ j, l ≤ (x j).low hk)
    (hY : ∀ j, ((x j).Y i).card = M)
    (safe : (τ × Fin (2^m) × (Fin k → Fin d → Fin u) ×
      (Fin (h*(b*d)) → Fin u) × Cert u h) → (Fin d → Fin u) → Finset (Fin u))
    (hsafe : ∀ j, safe ((x j).ctx (E j)) ((x j).W i) =
      ((x j).child hk i).keep (Nat.le_of_succ_le hk)) (w : ℕ) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (q : Law Ξ) (y : Ξ → a.Landing h),
      (∀ j, (y j).Valid hk N) ∧ Landing.Rich q y N r ∧
      (∀ j, l ≤ (y j).x.score (Nat.le_of_succ_le hk)) ∧
      q.avg (fun j => (y j).x.score (Nat.le_of_succ_le hk)) ≤ z ∧
      q.avg (fun j => ((y j).loss (Nat.le_of_succ_le hk) : ℝ) / d) =
        p.prefixLoss hY (fun j => (x j).ctx (E j)) (fun j => (x j).W i)
          (fun j => (x j).pool) safe w / d := by
  let C := fun j => (x j).ctx (E j)
  let Ξ := PrefixPair hY C w
  let q : Law Ξ := p.prefixPair hY C w
  let y := fun v : Ξ => Row.crossed hk i (x v.left.1) (x v.right.1)
  have same (v : Ξ) : (x v.left.1).ctx (E v.left.1) = (x v.right.1).ctx (E v.right.1) :=
    (Prod.mk.inj v.same).1
  have right {A B : Type} (X : Ω → A) (Z : Ω → B) :
      q.H (fun v => X v.right.1) (fun v => Z v.right.1) = p.H X Z :=
    ((p.shuffle M).pair_H_right (prefixData hY C w) (fun t => X t.1)
      (fun t => Z t.1)).trans (p.H_shuffle M X Z)
  have score (v : Ξ) :
      (y v).x.score (Nat.le_of_succ_le hk) = (x v.left.1).value hk i :=
    Row.crossed_score hk i (same v)
  refine ⟨Ξ, inferInstance, q, y, ?_, ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro v
    exact Row.crossed_valid (hv v.left.1) (hv v.right.1) (hc v.left.1) i (same v)
  · exact ((sub_le_sub_left hrle _).trans hr.source).trans_eq
      (right (fun j => ((x j).S,(x j).Z)) (fun j => (x j).T)).symm
  · exact hp.rest.trans_eq (right (fun j => (x j).U) (fun j => (x j).base)).symm
  · intro v
    rw [score]
    have hcap : ((a.A (x v.left.1).T (x v.left.1).F).card : ℝ) ≤ a.K := by
      exact_mod_cast hc v.left.1
    have hmin : (x v.left.1).low hk ≤
        ((x v.left.1).child hk i).low (Nat.le_of_succ_le hk) :=
      minCost_le_child a.A a.advance a.K a.H a.P _ _ _ _ hk hcap i
    exact (hlow _).trans (hmin.trans (Row.low_le _ _))
  · have he := (p.shuffle M).pair_avg_left (prefixData hY C w)
      (fun t => (x t.1).value hk i)
    exact (q.avg_congr score).trans_le (he.trans_le
      ((p.avg_shuffle M (fun j => (x j).value hk i)).trans_le hp.cost))
  · have he : q.avg (fun v => ((y v).loss (Nat.le_of_succ_le hk) : ℝ)) =
        p.prefixLoss hY C (fun j => (x j).W i) (fun j => (x j).pool) safe w := by
      unfold prefixLoss
      apply q.avg_congr
      intro v
      unfold C
      rw [hsafe]
      exact congrArg Nat.cast (Row.crossed_loss (hv v.left.1) i (same v))
    rw [← he]
    simp only [avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]

end
end AMQ.Arena
