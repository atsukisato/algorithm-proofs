module
public import Hanoi.MarkMerge

/-! Finite parametrizations with multiplicity. The observation may identify
different parameters, so the no-duplication requirement is on the parameters. -/
@[expose] public section
namespace Hanoi.Merge

def Lists {α β : Type} (xs : List β) (P : α → Prop) (f : α → β) : Prop :=
  ∃ ys : List α, ys.Nodup ∧ (∀ y, y ∈ ys ↔ P y) ∧ xs.Perm (ys.map f)

namespace Lists
variable {α β γ δ : Type} {xs : List β} {P : α → Prop} {f : α → β}

private theorem nodup_count [DecidableEq α] {ys : List α}
    (h : ys.Nodup) (x : α) : ys.count x ≤ 1 := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    by_cases eq : a = x
    · subst a
      simp [List.count_eq_zero.mpr ne]
    · simpa [List.count_cons,eq] using ih nd

theorem perm {ys : List β} (h : Lists xs P f) (k : Lists ys P f) : xs.Perm ys := by
  classical
  obtain ⟨u,nu,mu,pu⟩ := h
  obtain ⟨v,nv,mv,pv⟩ := k
  have p : u.Perm v := by
    apply List.perm_iff_count.mpr
    intro x
    by_cases h : P x
    · have := List.count_pos_iff.mpr ((mu x).mpr h)
      have := List.count_pos_iff.mpr ((mv x).mpr h)
      have := nodup_count nu x
      have := nodup_count nv x
      omega
    · rw [List.count_eq_zero.mpr (mt (mu x).mp h),List.count_eq_zero.mpr (mt (mv x).mp h)]
  exact pu.trans ((p.map f).trans pv.symm)

theorem map (h : Lists xs P f) (g : β → γ) :
    Lists (xs.map g) P (fun x => g (f x)) := by
  obtain ⟨u,nu,mu,pu⟩ := h
  exact ⟨u,nu,mu,by simpa only [List.map_map,Function.comp_def] using pu.map g⟩

theorem congr {ys : List β} {Q : α → Prop} {g : α → β}
    (h : Lists xs P f) (p : ys.Perm xs) (same : ∀ x, P x ↔ Q x)
    (value : ∀ x, P x → f x = g x) : Lists ys Q g := by
  obtain ⟨u,nu,mu,pu⟩ := h
  refine ⟨u,nu,fun x => (mu x).trans (same x),?_⟩
  rw [← List.map_congr_left (l := u) (f := f) (fun x hx => value x ((mu x).mp hx))]
  exact p.trans pu

theorem image {Q : γ → Prop} {g : γ → β}
    (h : Lists xs P f) (e : α → γ)
    (onto : ∀ z, Q z ↔ ∃ x, P x ∧ e x = z)
    (inj : ∀ x, P x → ∀ y, P y → e x = e y → x = y)
    (value : ∀ x, P x → f x = g (e x)) : Lists xs Q g := by
  obtain ⟨u,nu,mu,pu⟩ := h
  refine ⟨u.map e,?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact nu.imp_of_mem fun {x y} hx hy ne eq =>
      ne (inj x ((mu x).mp hx) y ((mu y).mp hy) eq)
  · intro z
    simp only [List.mem_map,mu,onto]
  · rw [List.map_map,← List.map_congr_left (l := u) (f := f) (g := g ∘ e)
      (fun x hx => value x ((mu x).mp hx))]
    exact pu

theorem append {ys : List β} {Q : α → Prop} (h : Lists xs P f) (k : Lists ys Q f)
    (disj : ∀ x, P x → Q x → False) : Lists (xs ++ ys) (fun x => P x ∨ Q x) f := by
  obtain ⟨u,nu,mu,pu⟩ := h
  obtain ⟨v,nv,mv,pv⟩ := k
  refine ⟨u++v,List.nodup_append.mpr ⟨nu,nv,?_⟩,?_,?_⟩
  · rintro x hx y hy rfl
    exact disj x ((mu x).mp hx) ((mv x).mp hy)
  · simp only [List.mem_append,mu,mv,implies_true]
  · rw [List.map_append]; exact pu.append pv

theorem bind {k : β → List γ} {Q : α → δ → Prop} {g : α → δ → γ}
    (h : Lists xs P f) (step : ∀ x, P x → Lists (k (f x)) (Q x) (g x)) :
    Lists (xs.flatMap k) (fun z : α × δ => P z.1 ∧ Q z.1 z.2) (fun z => g z.1 z.2) := by
  obtain ⟨u,nu,mu,pu⟩ := h
  suffices aux : ∀ v : List α, v.Nodup → (∀ x ∈ v, P x) →
      Lists ((v.map f).flatMap k) (fun z : α × δ => z.1 ∈ v ∧ Q z.1 z.2)
        (fun z => g z.1 z.2) by
    apply (aux u nu (fun x hx => (mu x).mp hx)).congr (pu.flatMap_right k)
    · simp only [mu,implies_true]
    · exact fun _ _ => rfl
  intro v
  induction v with
  | nil => intro _ _; exact ⟨[],by simp,by simp,by simp⟩
  | cons x v ih =>
    intro nd hv
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    have head : Lists (k (f x)) (fun z : α × δ => z.1 = x ∧ Q z.1 z.2)
        (fun z => g z.1 z.2) := by
      apply (step x (hv x List.mem_cons_self)).image (Prod.mk x)
      · rintro ⟨a,b⟩
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨rfl,hb⟩; exact ⟨b,hb,rfl,rfl⟩
        · rintro ⟨y,h,rfl,rfl⟩; exact ⟨rfl,h⟩
      · exact fun a _ b _ eq => (Prod.mk.inj eq).2
      · exact fun _ _ => rfl
    have tail' := ih tail (fun a ha => hv a (List.mem_cons_of_mem _ ha))
    have all := head.append tail' (by
      intro z hz hz'
      exact ne (hz.1 ▸ hz'.1))
    apply all.congr (by simp only [List.map_cons,List.flatMap_cons,List.Perm.refl])
    · simp only [List.mem_cons,or_and_right,implies_true]
    · exact fun _ _ => rfl

end Lists
end Hanoi.Merge
end
