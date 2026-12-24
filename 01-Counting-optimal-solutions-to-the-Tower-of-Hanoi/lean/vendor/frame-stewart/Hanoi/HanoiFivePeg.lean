module

public import HanoiFourPeg

@[expose] public section

/-! The five-peg Frame–Stewart recurrence gives upper bounds on actual
transfers. No optimality assumption for five pegs enters preparation. -/
namespace Hanoi

inductive FiveSplitPlan : Nat → Nat → Prop where
  | empty : FiveSplitPlan 0 0
  | split {u f : Nat} (v : Nat) (small : FiveSplitPlan u f) :
      FiveSplitPlan (u+(v+1)) (2*f+frameFour (v+1))

theorem has_five_plan (n : Nat) : ∃ f, FiveSplitPlan n f := by
  cases n with
  | zero => exact ⟨_,.empty⟩
  | succ v => exact ⟨frameFour (v+1),by simpa using FiveSplitPlan.split (u := 0) v .empty⟩

noncomputable def frameFive (n : Nat) := (least_witness (has_five_plan n)).choose

theorem frameFive_spec (n : Nat) :
    FiveSplitPlan n (frameFive n) ∧ ∀ f, FiveSplitPlan n f → frameFive n ≤ f :=
  (least_witness (has_five_plan n)).choose_spec

theorem frameFive_transfer (n : Nat) (a b : Fin 5) :
    Reach (n := n) (fun _ => a) (fun _ => b) (frameFive n) := by
  suffices h : ∀ {j f}, FiveSplitPlan j f → ∀ s t : Fin 5, Reach (n := j) (fun _ => s) (fun _ => t) f from
    h (frameFive_spec n).1 a b
  intro j f plan
  induction plan with
  | empty =>
    intro s t
    have eq : (fun _ : Fin 0 => s) = (fun _ => t) := funext (fun i => Fin.elim0 i)
    rw [eq]; exact Reach.refl _
  | split v _ ih => exact split_transfer_five (v+1) ih

theorem frameFive_prepare (t n : Nat) (c : Board n 5) (target : Fin 5)
    (fixed : ∀ i, t ≤ i.val → c i = target) :
    Reach c (fun _ => target) (t*(frameFive t + 1)) := by
  have tower (j : Nat) (lt : j < t) (a b : Fin 5) :
      Reach (n := j) (fun _ => a) (fun _ => b) (frameFive t) := by
    let f : Fin j → Fin t := fun i => ⟨i.val,Nat.lt_trans i.isLt lt⟩
    obtain ⟨ms,hl,he,hc⟩ := frameFive_transfer t a b
    obtain ⟨replay,legal,last,cost⟩ := project_selected f (fun _ _ h => h)
      (fun _ => true) (fun _ => rfl) (fun _ => a) ms hl
    rw [he] at last
    refine ⟨replay,legal,last,Nat.le_trans ?_ hc⟩
    simpa using cost
  exact (gather_five_prefix t _ tower n c target fixed).weaken
    (Nat.mul_le_mul_right _ (Nat.min_le_left ..))

end Hanoi
