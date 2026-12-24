module
public import Hanoi.FiveIndex

/-!
# From the five entries to one stage of the four-peg upper bound

The two ratios t/p and max(x,y,z)/t are bounded without division.
This proof uses the initial values and the five-entry recurrence only.
-/

namespace Hanoi
open FourTable

private def Small (k : Nat) (u : Five) : Prop :=
  u.t ≤ 2^k * u.p ∧ u.x ≤ 2^k * u.t ∧ u.y ≤ 2^k * u.t ∧ u.z ≤ 2^k * u.t

private theorem add_small {k : Nat} {u v : Five} (hu : Small k u) (hv : Small k v) :
    Small k (u.plus v) := by
  simp only [Small, Five.plus, Nat.mul_add] at *
  omega

private theorem part_small {k : Nat} {u : Five} (h : Small k u) (b : Nat) :
    Small (k+1) (u.part b) := by
  let y := if b%2 = 0 then u.y else u.z
  let z := if b%2 = 0 then u.z else u.y
  obtain ⟨_,hx,hy',hz'⟩ := h
  have hy : y ≤ 2^k*u.t := by unfold y; split <;> assumption
  have hz : z ≤ 2^k*u.t := by unfold z; split <;> assumption
  let D := 2^(k+1)
  have hD : D = 2^k * 2 := Nat.pow_succ ..
  have square : u.x^2 + z^2 ≤ 2^k * u.t * (u.x+z) := by
    rw [Nat.mul_add, Nat.pow_two, Nat.pow_two]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hz)
  have enlarge : 2^k * u.t * (u.x+z) ≤ D * (u.t*(u.x+z)) := by
    rw [Nat.mul_assoc, hD]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, Nat.le_trans square enlarge, ?_⟩
  · change u.t * (u.x+z) ≤ D * (2*u.t^2)
    calc
      _ ≤ u.t * (D * u.t) := Nat.mul_le_mul_left _ (by rw [hD, Nat.mul_comm (2^k) 2, Nat.mul_assoc]; omega)
      _ = D * u.t^2 := by rw [Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · change 2*y*(u.x+z) ≤ D * (u.t*(u.x+z))
    rw [← Nat.mul_assoc D]
    exact Nat.mul_le_mul_right _ (by rw [hD, Nat.mul_comm (2^k) 2, Nat.mul_assoc]; omega)
  · change 2*u.x*z ≤ D * (u.t*(u.x+z))
    have hz' := Nat.mul_le_mul_right u.x hz
    have hx' := Nat.mul_le_mul_right z hx
    apply Nat.le_trans _ enlarge
    rw [Nat.mul_comm z u.x] at hz'
    rw [Nat.mul_add, Nat.mul_assoc 2]
    omega

private theorem from_children {k n : Nat} (hk : 4 ≤ k) (hl : triangle k ≤ n)
    (hr : n ≤ triangle (k+1)) :
    ∃ a b, FourSplit k n a ∧ FourSplit k n b ∧
      (five n = (five a).part (n-a) ∨
       five n = ((five a).part (n-a)).plus ((five b).part (n-b))) := by
  have big : 10 ≤ n := Nat.le_trans (by decide : 10 ≤ triangle 4)
    (Nat.le_trans (triangle_mono hk) hl)
  have prev : triangle k = triangle (k-1) + k := by
    simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using triangle_succ (k-1)
  have next := triangle_succ k
  have eq := five_step n big
  dsimp only at eq
  unfold FourSplit
  by_cases endpoint : n = triangle (k+1)
  · have index : (cell n).1 = k+1 := cell_index (by omega) (by rw [triangle_succ (k+1)]; omega)
    rw [index, ite_eq_left endpoint] at eq
    refine ⟨n-(k+1), n-(k+1), by omega, by omega, Or.inl ?_⟩
    rwa [show n-(n-(k+1))=k+1 by omega]
  rw [cell_index hl (by omega)] at eq
  by_cases first : n = triangle k
  · rw [ite_eq_left first] at eq
    refine ⟨n-k,n-k, by omega, by omega, Or.inl ?_⟩
    rwa [show n-(n-k)=k by omega]
  rw [ite_eq_right first] at eq
  refine ⟨n-k,n-(k+1), by omega, by omega, Or.inr ?_⟩
  rwa [show n-(n-k)=k by omega,show n-(n-(k+1))=k+1 by omega]

private theorem small_stage {k : Nat} (hk : 3 ≤ k) (n : Nat)
    (hl : triangle k ≤ n) (hr : n ≤ triangle (k+1)) : Small k (five n) := by
  induction hk generalizing n with
  | refl =>
    change 6 ≤ n at hl
    change n ≤ 10 at hr
    by_cases last : n = 10
    · subst n
      have eq : five 10 = (five 6).part 4 := by
        have h := five_step 10 (by decide)
        dsimp only at h
        rw [show (cell 10).1 = 4 by decide, ite_eq_left (by decide : 10 = triangle 4)] at h
        exact h
      rw [eq, five_init 6 (by decide)]
      unfold Small
      decide
    rw [five_init n (by omega)]
    have : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> unfold Small <;> decide
  | @step k hk ih =>
    obtain ⟨a,b,ha,hb,e⟩ := from_children (Nat.succ_le_succ hk) hl hr
    have h₁ := part_small (ih a ha.1 ha.2.1) (n-a)
    have h₂ := part_small (ih b hb.1 hb.2.1) (n-b)
    rcases e with e|e
    · rw [e]; exact h₁
    · rw [e]; exact add_small h₁ h₂

/-- Two parking choices for each of at most two splits. Each half has
at most 2^(k-1) marked paths per unmarked path on average. -/
public theorem five_stage_upper
    (k : Nat) (hk : 4 ≤ k) (n : Nat) (hl : triangle k ≤ n) (hr : n ≤ triangle (k+1)) :
    ∃ m, FourSplit k n m ∧ (five n).p ≤ 2^(2*k) * (five m).p ^ 2 := by
  obtain ⟨a,b,ha,hb,e⟩ := from_children hk hl hr
  obtain ⟨m,hm,h⟩ : ∃ m, FourSplit k n m ∧ (five n).p ≤ 4 * (five m).t^2 := by
    rcases e with e|e
    · rw [e]
      exact ⟨a,ha, by simp only [Five.part]; omega⟩
    rw [e]
    simp only [Five.plus, Five.part]
    rcases Nat.le_total ((five a).t^2) ((five b).t^2) with le|le
    · exact ⟨b,hb,by omega⟩
    · exact ⟨a,ha,by omega⟩
  have prev : 3 ≤ k-1 := by omega
  have t := (small_stage prev m hm.1
    (by rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]; exact hm.2.1)).1
  refine ⟨m,hm,Nat.le_trans h ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left t 2))
  rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_mul, show 4 = 2^2 by decide, ← Nat.pow_add,
    show 2 + (k-1)*2 = 2*k by omega]
  exact Nat.le_refl _

end Hanoi
