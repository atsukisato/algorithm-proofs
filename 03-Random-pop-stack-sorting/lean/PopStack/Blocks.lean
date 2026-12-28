module

public import PopStack.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Exponential lower bound for a fractional saving

A permutation respecting contiguous rank blocks of width `w` satisfies the
height bound with width `w`, even if the last block is shorter. To count
such permutations it suffices to choose a representative of each word of
block indices and divide by that representative.
-/
namespace PopStack

private theorem input_at {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ)
    (h : j < (input π).length) : (input π)[j] = (π ⟨j, by simpa using h⟩).val :=
  List.getElem_ofFn _

private theorem block_height {n w : ℕ} (π : Equiv.Perm (Fin n))
    (hw : 0 < w) (hπ : ∀ j, (π j).val / w = j.val / w) (q i : ℕ) :
    min i ((input π).countP (fun x => decide (x ≤ q))) ≤ height (input π) q i ∨
    i + (input π).countP (fun x => decide (x ≤ q)) ≤ w + 2 * height (input π) q i := by
  let a := q / w * w
  let b := a + w
  let p := fun x => decide (x ≤ q)
  -- Every position strictly before the block of q contains a low rank.
  have hlo : ∀ j ≤ a, height (input π) q j = min j n := by
    intro j hj
    have hall : ((input π).take j).countP p = ((input π).take j).length := by
      apply List.countP_eq_length.mpr
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
      have hr' : r < a := by rw [List.length_take] at hr; omega
      dsimp only [p]
      rw [decide_eq_true_eq, List.getElem_take, input_at]
      apply le_of_lt
      apply Nat.lt_of_div_lt_div (c := w)
      rw [hπ]
      exact (Nat.div_lt_iff_lt_mul hw).mpr hr'
    rw [List.length_take, input_length] at hall
    exact hall
  -- Everything after the block is high, so a prefix of length b suffices.
  have hhi : height (input π) q b = (input π).countP p := by
    have hnone : ((input π).drop b).countP p = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
      dsimp only [p]
      rw [decide_eq_true_eq, List.getElem_drop, input_at]
      apply not_le.mpr
      apply Nat.lt_of_div_lt_div (c := w)
      rw [hπ]
      apply (Nat.le_div_iff_mul_le hw).mpr
      change (q / w + 1) * w ≤ b + r
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_right b r
    have hs := List.countP_append (l₁ := (input π).take b) (l₂ := (input π).drop b)
      (p := p)
    rw [List.take_append_drop, hnone, Nat.add_zero] at hs
    exact hs.symm
  change min i ((input π).countP p) ≤ height (input π) q i ∨
    i + (input π).countP p ≤ w + 2 * height (input π) q i
  have hk : (input π).countP p ≤ n :=
    List.countP_le_length.trans_eq (input_length π)
  by_cases hi : i ≤ a
  · left
    rw [hlo i hi]
    omega
  by_cases hb : b ≤ i
  · left
    rw [← hhi]
    exact (min_le_right _ _).trans (List.take_sublist_take_left hb).countP_le
  have hp : height (input π) q a ≤ height (input π) q i :=
    (List.take_sublist_take_left (by omega : a ≤ i)).countP_le
  rw [hlo a le_rfl] at hp
  have hsum : height (input π) q b = height (input π) q i +
      (((input π).drop i).take (b-i)).countP p := by
    conv => lhs; rw [show b = i + (b-i) by omega]
    unfold height
    rw [List.take_add, List.countP_append]
  have hcap : (((input π).drop i).take (b-i)).countP p ≤ b - i :=
    List.countP_le_length.trans (by simp)
  dsimp only [b] at *
  omega

/-- Permuting ranks within blocks of width `w` requires at most `w-1` passes. -/
theorem passes_of_blocks {n w : ℕ} (π : Equiv.Perm (Fin n)) (hw : 0 < w)
    (hπ : ∀ j, (π j).val / w = j.val / w) : passes π ≤ w - 1 := by
  apply passes_min
  apply List.Perm.eq_of_pairwise' _ (List.pairwise_lt_range.imp fun h => h.le)
    ((row_perm _ _).trans (input_perm π))
  apply sorted_of_height
  intro q i
  rw [(row_perm _ _).countP_eq]
  have h := height_from (input π) q (w - 1) i w (block_height π hw hπ q)
  dsimp only at h
  omega

/-- At least a fraction `k^(-n)` sort within `⌊n/k⌋` passes. -/
theorem block_bound (k n : ℕ) (hk : 0 < k) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
      k^n * (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => passes π ≤ n/k)).card := by
  let w := n / k + 1
  have hw : 0 < w := Nat.succ_pos _
  let word : Equiv.Perm (Fin n) → Fin n → Fin k := fun π i =>
    ⟨(π i).val / w, (Nat.div_lt_iff_lt_mul hw).mpr
      ((π i).isLt.trans (Nat.lt_mul_div_succ n hk))⟩
  let rep := Function.invFun word
  let within := fun π => (rep (word π)).symm.trans π
  have fast : ∀ π, passes (within π) ≤ n / k := by
    intro π
    apply passes_of_blocks (within π) hw
    intro j
    have he : word (rep (word π)) = word π :=
      Function.invFun_eq ⟨π, rfl⟩
    have hj := congrFun he ((rep (word π)).symm j)
    apply_fun Fin.val at hj
    dsimp only [word] at hj
    rw [Equiv.apply_symm_apply] at hj
    exact hj.symm
  let code : Equiv.Perm (Fin n) → (Fin n → Fin k) ×
      {π : Equiv.Perm (Fin n) // passes π ≤ n/k} :=
    fun π => (word π, ⟨within π, fast π⟩)
  have hinj : Function.Injective code := by
    intro π σ he
    have hword : word π = word σ := congrArg Prod.fst he
    have hwit : within π = within σ := congrArg (fun c => c.2.val) he
    dsimp only [within] at hwit
    rw [hword] at hwit
    apply Equiv.ext
    intro i
    simpa using congrArg (fun e : Equiv.Perm (Fin n) => e (rep (word σ) i)) hwit
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_subtype] at h
  exact h

end PopStack
end
