module
public import Hanoi.PrefixGrowth

/-!
# Cost of a prefix with a sequence of unavailable pegs

Follow the unused peg with an auxiliary tower. Project the resulting
path onto the auxiliary disks and the active original disks. Its initial
transfer ensures that all the auxiliary disks move.
-/

@[expose] public section
namespace Hanoi
open Essential Replay

variable {n p : Nat}

/-- In a block neither end of any move may use the designated peg.
The index k bounds how many times we may switch to another peg. -/
inductive Blocked : Nat → Fin p → Board n p → List (Move n p) → Prop where
  | nil {k x c} : Blocked k x c []
  | step {k x c i a xs} : x ≠ c i → x ≠ a →
      Blocked k x (place c i a) xs → Blocked k x c ((i,a)::xs)
  | change {k x y c xs} : Blocked k y c xs → Blocked (k+1) x c xs

theorem tower_reach (hp : 3 ≤ p) (d : Nat) (x y : Fin p) :
    Reach (n := d) (fun _ => x) (fun _ => y) (frameStewart p d) := by
  by_cases eq : x = y
  · subst y; exact (Reach.refl _).weaken (Nat.zero_le _)
  obtain ⟨xs,h,e,u⟩ := (frame_stewart_exact p d hp x y eq).1
  exact ⟨xs,h,e,Nat.le_of_eq u⟩

theorem stack_join {d : Nat} (a : Board d p) (b : Board n p) :
    stack a b = joinRanks a b := by
  funext i
  induction i using Fin.addCases with
  | left i => simp [joinRanks, i.isLt]
  | right i => simp [joinRanks]; intro h; omega

private theorem park (hp : 3 ≤ p) (d : Nat) (x y : Fin p) (c : Board n p) :
    Reach (stack (r:=d) (fun _ => x) c) (stack (fun _ => y) c) (frameStewart p d) := by
  rw [stack_join,stack_join]
  exact (tower_reach hp d x y).above_fixed c

private theorem simulate (hp : 3 ≤ p) (d : Nat) {k : Nat} {x : Fin p}
    {c : Board n p} {xs : List (Move n p)} (h : Blocked k x c xs) (leg : LegalPath c xs) :
    ∃ ys : List (Move (d+n) p), LegalPath (stack (fun _ => x) c) ys ∧
      ys.length ≤ xs.length + k * frameStewart p d ∧
      ∀ i, Visits xs i → Visits ys (Fin.natAdd d i) := by
  induction h with
  | nil => exact ⟨[],trivial,Nat.zero_le _,fun i hi => by simp [Visits] at hi⟩
  | @step k x c i a xs hx ha _ ih =>
    obtain ⟨ys,ly,le,seen⟩ := ih leg.2
    refine ⟨(Fin.natAdd d i,a)::ys,
      ⟨(legal_right _ _ _ _).mpr ⟨leg.1,fun _ => ⟨hx,ha⟩⟩,by rwa [place_right]⟩,
      by simp only [List.length_cons]; omega,?_⟩
    intro j hj
    rw [visits_cons] at hj ⊢
    rcases hj with he | he
    · exact Or.inl (congrArg (Fin.natAdd d) he)
    · exact Or.inr (seen j he)
  | @change k x y c xs _ ih =>
    obtain ⟨ys,ly,le,seen⟩ := ih leg
    obtain ⟨zs,lz,ez,cz⟩ := park hp d x y c
    refine ⟨zs++ys,(legalPath_append ..).mpr ⟨lz,by rwa [ez]⟩,
      by rw [List.length_append,Nat.succ_mul]; omega,fun i hi => ?_⟩
    exact (visits_append ..).mpr (Or.inr (seen _ hi))

private theorem doubling (hp : 3 ≤ p) {d k : Nat} (hd : d ≤ n) {x : Fin p}
    {c : Board n p} {xs : List (Move n p)} (h : Blocked k x c xs) (leg : LegalPath c xs)
    (active : ∀ i : Fin n, i.val < d → Visits xs i) :
    frameStewart p (2*d) ≤ 4 * (xs.length + (k+1)*frameStewart p d) := by
  obtain ⟨y,hy,_⟩ := spare_peg hp x x
  obtain ⟨zs,lz,ez,cz⟩ := park hp d y x c
  obtain ⟨ys,ly,le,seen⟩ := simulate hp d h leg
  have both := (legalPath_append _ zs ys).mpr ⟨lz,by rwa [ez]⟩
  let f : Fin (2*d) → Fin (d+n) := fun i => ⟨i.val, by omega⟩
  refine Nat.le_trans (essential_projected_bound hp both f (fun _ _ lt => lt) ?_)
    (Nat.mul_le_mul_left _ (by rw [List.length_append,Nat.succ_mul]; omega))
  intro i
  rw [visits_append]
  by_cases hi : i.val < d
  · left
    let j : Fin d := ⟨i.val,hi⟩
    have eq : f i = j.castAdd n := rfl
    rw [eq]
    apply Classical.byContradiction
    intro no
    have stay := run_stationary (stack (fun _ : Fin d => y) c) (j.castAdd n) zs
      (fun a ha e => no ⟨a,ha,e⟩)
    rw [ez,stack_left,stack_left] at stay
    exact hy stay.symm
  · right
    let j : Fin n := ⟨i.val-d,by omega⟩
    have eq : f i = Fin.natAdd d j := by ext; simp [f,j]; omega
    rw [eq]
    exact seen j (active _ (by unfold j; simp; omega))

private theorem initial_active {s : Fin p} {xs : List (Move n p)}
    (leg : LegalPath (fun _ => s) xs) :
    ∃ d, d ≤ n ∧ (∀ i : Fin n, i.val < d → Visits xs i) ∧
      ∀ i : Fin n, d ≤ i.val → run (fun _ => s) xs i = s := by
  suffices H : ∀ b t, t+b = n → (∀ i : Fin n, i.val < t → Visits xs i) →
      ∃ d, d ≤ n ∧ (∀ i : Fin n, i.val < d → Visits xs i) ∧
        ∀ i : Fin n, d ≤ i.val → run (fun _ => s) xs i = s from
    H n 0 (Nat.zero_add _) (by intro i h; omega)
  intro b
  induction b with
  | zero => exact fun t ht h => ⟨t,by omega,h,by intro i hi; omega⟩
  | succ b ih =>
    intro t ht active
    have lt : t < n := by omega
    let i : Fin n := ⟨t,lt⟩
    by_cases seen : Visits xs i
    · apply ih (t+1) (by omega)
      intro j hj
      by_cases hj' : j.val < t
      · exact active _ hj'
      · rwa [show j = i by ext; simp [i]; omega]
    · refine ⟨t,Nat.le_of_lt lt,active,?_⟩
      exact larger_wait_for_departure _ i s xs (fun _ _ => rfl) leg
        (fun a ha e => seen ⟨a,ha,e⟩)

private theorem gather_bound {p : Nat} (hp : 3 ≤ p) {s z : Fin p} (sz : s ≠ z)
    {xs ys : List (Move n p)} (opt : OptimalTransfer s z (xs++ys))
    {d : Nat} (fixed : ∀ i : Fin n, d ≤ i.val → run (fun _ => s) xs i = s) :
    xs.length ≤ d * (frameStewart p d+1) := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  have gather := gather_prefix_of_transfers hp d (frameStewart (q+1) d)
    (fun j hj a b => (tower_reach hp j a b).weaken (frameStewart_monotone hp (Nat.le_of_lt hj)))
    n _ s fixed
  obtain ⟨us,lu,eu,cu⟩ := gather.back
  obtain ⟨leg,done,len⟩ := opt
  rw [run_append] at done
  have path := (legalPath_append _ us ys).mpr ⟨lu,by rw [eu]; exact ((legalPath_append ..).mp leg).2⟩
  have low := (frame_stewart_exact _ _ hp s z sz).2 _ path (by rw [run_append,eu,done])
  rw [List.length_append] at low len
  exact Nat.le_trans (by omega : xs.length ≤ min d n * (frameStewart (q+1) d+1))
    (Nat.mul_le_mul_right _ (Nat.min_le_left ..))

/-- A prefix of a shortest transfer with at most N changes of blocked peg
has length polynomial in the stage number of the original N-disk puzzle. -/
theorem blocked_prefix_bound (hp : 4 ≤ p) :
    ∃ M e : Nat, ∀ k N n l, N ≤ start (p+1) (k+2) → n ≤ N → l ≤ N →
    ∀ {s z x : Fin p}, s ≠ z → ∀ {xs ys : List (Move n p)}, OptimalTransfer s z (xs++ys) →
    Blocked l x (fun _ => s) xs → xs.length ≤ M*(k+1)^e := by
  obtain ⟨M,e,H⟩ := prefix_growth hp
  refine ⟨M,e,?_⟩
  intro k N n l hn hn' hl s z x sz xs ys opt h
  have leg := ((legalPath_append ..).mp opt.1).1
  obtain ⟨d,hd,active,fixed⟩ := initial_active leg
  have hp' : 3 ≤ p := by omega
  have G := gather_bound hp' sz opt fixed
  have D := doubling hp' hd h leg active
  have U := Nat.le_trans G (Nat.mul_le_mul_right _ (show d ≤ N+1 by omega))
  have V := Nat.mul_le_mul (show l+1 ≤ N+1 by omega) (show frameStewart p d ≤ frameStewart p d+1 by omega)
  apply H k N d _ hn (by omega)
  · rw [Nat.mul_assoc]; omega
  · rw [Nat.mul_assoc]; omega

end Hanoi
end
