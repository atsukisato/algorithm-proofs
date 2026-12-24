module

public import HanoiIntervalUpgrade

@[expose] public section

/-! Frame–Stewart and essential-path minima for all peg counts.
The recurrence is specified without any reference to legal paths.
The two exactness theorems use the physical peg count p. -/
namespace Hanoi
open Propagation Replay.AllPegWitness

theorem all_plans_exist (i n : Nat) : ∃ f, Plan i n f := by
  induction i with
  | zero => exact ⟨_,.three n⟩
  | succ i ih =>
    obtain ⟨g,large⟩ := ih
    by_cases h : n = 0
    · exact ⟨0,h.symm ▸ Plan.empty i⟩
    · exact ⟨_,by simpa using Plan.split (Nat.pos_of_ne_zero h) (.empty i) large⟩

/-- Minimum cost of a recursive split plan. Only p ≥ 3 is used. -/
noncomputable def frameStewart (p n : Nat) :=
  (least_witness (all_plans_exist (p-3) n)).choose

theorem frameStewart_spec (i n : Nat) :
    Plan i n (frameStewart (i+3) n) ∧ ∀ f, Plan i n f → frameStewart (i+3) n ≤ f := by
  exact (least_witness (all_plans_exist i n)).choose_spec

/-- Three pegs, the empty tower, and the minimum over u+k=n with k positive.
The last two clauses give both the bound for every split and attainment. -/
def FrameStewartRecurrence (F : Nat → Nat → Nat) : Prop :=
  (∀ n, F 3 n = 2^n-1) ∧
  (∀ i, F (i+4) 0 = 0) ∧
  (∀ i u k, 0 < k → F (i+4) (u+k) ≤ 2*F (i+4) u + F (i+3) k) ∧
  (∀ i n, 0 < n → ∃ u k, 0 < k ∧ n = u+k ∧ F (i+4) n = 2*F (i+4) u + F (i+3) k)

theorem frameStewart_recurrence : FrameStewartRecurrence frameStewart := by
  have split (i u k : Nat) (hk : 0 < k) :
      frameStewart (i+4) (u+k) ≤ 2*frameStewart (i+4) u + frameStewart (i+3) k :=
    (frameStewart_spec (i+1) _).2 _ (.split hk (frameStewart_spec (i+1) u).1
      (frameStewart_spec i k).1)
  refine ⟨?_,fun i => Nat.eq_zero_of_le_zero ((frameStewart_spec (i+1) 0).2 0 (.empty i)),
    split,?_⟩
  · have base : ∀ n f, Plan 0 n f → f = 2^n-1 := by
      intro n f h
      cases h
      rfl
    exact fun n => base n _ (frameStewart_spec 0 n).1
  intro i
  suffices step : ∀ n f, Plan (i+1) n f → 0 < n → f = frameStewart (i+4) n →
      ∃ u k, 0 < k ∧ n = u+k ∧
        frameStewart (i+4) n = 2*frameStewart (i+4) u + frameStewart (i+3) k from
    fun n hn => step n _ (frameStewart_spec (i+1) n).1 hn rfl
  intro n f plan hn eq
  cases plan with
  | empty => omega
  | @split _ u k a b hk small large =>
    have first : frameStewart (i+4) u ≤ a := (frameStewart_spec (i+1) u).2 _ small
    have second := (frameStewart_spec i k).2 _ large
    exact ⟨u,k,hk,rfl,Nat.le_antisymm (split i u k hk) (by omega)⟩

theorem FrameStewartRecurrence.unique {F G : Nat → Nat → Nat} (f : FrameStewartRecurrence F)
    (g : FrameStewartRecurrence G) (p n : Nat) (hp : 3 ≤ p) : F p n = G p n := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  induction i generalizing n with
  | zero => exact (f.1 n).trans (g.1 n).symm
  | succ i lower =>
    change F (i+4) n = G (i+4) n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases zero : n = 0
      · rw [zero,f.2.1,g.2.1]
      obtain ⟨u,k,hk,ek,ef⟩ := f.2.2.2 i n (by omega)
      obtain ⟨v,j,hj,ej,eg⟩ := g.2.2.2 i n (by omega)
      have hf := f.2.2.1 i v j hj
      have hg := g.2.2.1 i u k hk
      rw [← ej,ih v (by omega),lower j (by omega)] at hf
      rw [← ek,← ih u (by omega),← lower k (by omega)] at hg
      omega

theorem frameStewart_distance (i n : Nat) : distance i n = frameStewart (i+3) n :=
  Nat.le_antisymm ((tower upgrade i n).2.1 _ (frameStewart_spec i n).1)
    ((frameStewart_spec i n).2 _ (tower upgrade i n).1)

/-- Tower transfers between arbitrary distinct pegs. -/
theorem frame_stewart_exact (p n : Nat) (hp : 3 ≤ p) (a b : Fin p) (ab : a ≠ b) :
    (∃ ms : List (Move n p), LegalPath (fun _ => a) ms ∧
      run (fun _ => a) ms = (fun _ => b) ∧ ms.length = frameStewart p n) ∧
    (∀ ms : List (Move n p), LegalPath (fun _ => a) ms →
      run (fun _ => a) ms = (fun _ => b) → frameStewart p n ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  have lower := tower_lower i n a b ab
  rw [frameStewart_distance] at lower
  obtain ⟨ms,leg,last,len⟩ := (frameStewart_spec i n).1.transfer a b
  exact ⟨⟨ms,leg,last,Nat.le_antisymm len (lower ms leg last)⟩,lower⟩

/-- Free initial and final configurations. Every disk must move at least once. -/
theorem grosu_exact (p n : Nat) (hp : 3 ≤ p) :
    ∃ f, (if n < p-1 then f = n else 4*f = frameStewart p n + 2*p-1) ∧
      (∃ (c : Board n p) (ms : List (Move n p)), LegalPath c ms ∧
        (∀ j, Essential.Visits ms j) ∧ ms.length = f) ∧
      (∀ (c : Board n p) (ms : List (Move n p)), LegalPath c ms →
        (∀ j, Essential.Visits ms j) → f ≤ ms.length) := by
  obtain ⟨i,rfl⟩ : ∃ i, p = i+3 := ⟨p-3,by omega⟩
  obtain ⟨f,price,path,lower⟩ := gamma upgrade i n
  rw [frameStewart_distance] at price
  exact ⟨f,by split at price <;> split <;> omega,path,lower⟩

end Hanoi
