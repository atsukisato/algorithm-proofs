module
public import Hanoi.StructureBounds

/-!
# Polynomial length of the interleaving at each end

A short path on d active disks with a spare peg in every block lets
another d disks participate at low cost. We compare the resulting
bound on T(2d) with the exact lengths at two nearby stage boundaries.
-/

@[expose] public section
namespace Hanoi

private theorem width_strict {p : Nat} (hp : 3 ≤ p) (k : Nat) : 0 < width p k := by
  have := copies_pos (show 4 ≤ p+1 by omega) k
  unfold copies at this
  unfold width
  rwa [show p+1-4 = p-3 by omega, show k+(p+1)-4 = k+p-3 by omega] at this

private theorem stage_for {p : Nat} (hp : 3 ≤ p) (d : Nat) :
    ∃ h r, r < width p h ∧ d = start p h + r := by
  induction d with
  | zero => exact ⟨0,0,width_strict hp 0,by rw [start_zero hp]⟩
  | succ d ih =>
    obtain ⟨h,r,hr,rfl⟩ := ih
    by_cases H : r+1 < width p h
    · exact ⟨h,r+1,H,rfl⟩
    · exact ⟨h+1,0,width_strict hp _,by rw [start_succ hp]; omega⟩

theorem frameStewart_monotone {p : Nat} (hp : 3 ≤ p) {a b : Nat} (hab : a ≤ b) :
    frameStewart p a ≤ frameStewart p b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    refine Nat.le_trans ih ?_
    obtain ⟨h,r,hr,rfl⟩ := stage_for hp b
    have inc := (frameStewart_lengthFormula p hp).2.2 h
    rw [Nat.succ_eq_add_one, Nat.add_assoc, inc _ (show r+1 ≤ width p h from hr), inc _ (Nat.le_of_lt hr),
        Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.le_add_right _ _

private theorem mark_width {p : Nat} (hp : 3 ≤ p) (k : Nat) :
    (p-2) * start p k = k * width p k := by
  have H := width_mul (show 4 ≤ p+1 by omega) k
  have ew : width (p+1) k = start p (k+1) := by
    unfold width start
    rw [show p+1-3 = p-2 by omega, show k+(p+1)-3 = k+1+p-3 by omega]
  have ec : copies (p+1) k = width p k := by
    unfold width copies
    rw [show p+1-4 = p-3 by omega, show k+(p+1)-4 = k+p-3 by omega]
  rw [ew, ec, start_succ hp, show p+1-3 = p-2 by omega,
    show k+(p+1)-3 = k+(p-2) by omega, Nat.mul_add, Nat.add_mul] at H
  omega

private theorem grow_width {p : Nat} (hp : 4 ≤ p) (k t : Nat) :
    start p (k+t) ≤ start p k + t * width p (k+t) := by
  obtain ⟨q,rfl⟩ : ∃ q, p = q+1 := ⟨p-1,by omega⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have H := width_add (show 3 ≤ q by omega) (k+t)
    have hw : width (q+1) (k+t) ≤ width (q+1) (k+t+1) := by omega
    rw [← Nat.add_assoc, start_succ (by omega), Nat.succ_mul]
    have := Nat.mul_le_mul_left t hw
    omega

private theorem double_stage {p h t : Nat} (hp : 4 ≤ p) (ht : 2*p*t ≤ h) :
    start p (h+t) ≤ 2 * start p h := by
  have H := mark_width (show 3 ≤ p by omega) (h+t)
  have h1 := Nat.mul_le_mul_right (width p (h+t)) (show 2*p*t ≤ h+t by omega)
  have h2 := Nat.mul_le_mul_right (start p (h+t)) (show p-2 ≤ p by omega)
  rw [show 2*p*t*width p (h+t) = p * (2 * (t * width p (h+t))) by ac_rfl] at h1
  have : 2 * (t * width p (h+t)) ≤ start p (h+t) :=
    Nat.le_of_mul_le_mul_left (by omega) (by omega : 0 < p)
  have := grow_width hp h t
  omega

private theorem stage_lower {p j : Nat} (hp : 3 ≤ p) (hj : 0 < j) :
    2^j ≤ 2 * frameStewart p (start p j) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [start_succ hp, (frameStewart_lengthFormula _ hp).2.2 j _ (Nat.le_refl _),
      Nat.pow_succ]
    have := Nat.mul_le_mul_right (2^j) (width_strict hp j)
    rw [Nat.one_mul] at this
    omega

private theorem bound_exponent {p h n d : Nat} (hp : 4 ≤ p) (hd : d ≤ n)
    (hs : start p h ≤ d) (hu : frameStewart p d ≤ d * 2^h)
    (h2 : frameStewart p (2*d) ≤ 16*(n+1)*(frameStewart p d+1)) :
    2^h ≤ (66*(n+1)^2)^(2*p) := by
  let t := h / (2*p)
  have hq : 3 ≤ p := by omega
  have ht : 2*p*t ≤ h := Nat.mul_div_le h _
  have hx : h ≤ (t+1)*(2*p) := by
    have hh := Nat.mod_add_div h (2*p)
    have hm := Nat.mod_lt h (by omega : 0 < 2*p)
    rw [Nat.succ_mul, Nat.mul_comm t]; unfold t; omega
  have hu' : frameStewart p d+1 ≤ (n+1)*2^h := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (2^h) hd
    have := Nat.two_pow_pos h
    omega
  have lower : 2^(h+t) ≤ 2 * frameStewart p (2*d) + 1 := by
    by_cases h0 : h+t = 0
    · simp [h0]
    · have le := double_stage hp ht
      have mono := frameStewart_monotone hq (show start p (h+t) ≤ 2*d by omega)
      have := stage_lower hq (Nat.pos_of_ne_zero h0)
      omega
  have high : 2^(h+t) ≤ 32*(n+1)^2*2^h + 1 := by
    have aux := Nat.le_trans h2 (Nat.mul_le_mul_left (16*(n+1)) hu')
    rw [show 32*(n+1)^2*2^h = 2*(16*(n+1)*((n+1)*2^h)) by
          rw [Nat.pow_two]; grind]
    omega
  have bound : 2^t ≤ 33*(n+1)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
    have hpos := Nat.mul_pos (Nat.pow_pos (show 0 < n+1 by omega) (n:=2)) (Nat.two_pow_pos h)
    rw [Nat.pow_add, Nat.mul_comm (2^h), Nat.mul_assoc] at high
    rw [Nat.mul_assoc]
    omega
  calc
    _ ≤ 2^((t+1)*(2*p)) := Nat.pow_le_pow_right (by decide) hx
    _ = (2^(t+1))^(2*p) := Nat.pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left (by rw [Nat.pow_succ]; omega) _

private theorem binom_bound (k r : Nat) : binom k r ≤ (k+1)^r := by
  induction k generalizing r with
  | zero => cases r <;> simp [binom]
  | succ k ih =>
    cases r with
    | zero => simp [binom]
    | succ r =>
      rw [binom, Nat.pow_succ]
      have a := ih (r+1)
      rw [Nat.pow_succ] at a
      have b := Nat.pow_le_pow_left (Nat.le_succ (k+1)) r
      refine Nat.le_trans (Nat.add_le_add (ih _) a) ?_
      rw [Nat.add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ b

private theorem stage_size_bound {p k n : Nat} (hp : 4 ≤ p)
    (hn : n ≤ start (p+1) (k+2)) :
    n+1 ≤ (2*(p+2)^(p-1)) * (k+1)^(p-1) := by
  have le : n ≤ ((p+2)*(k+1))^(p-1) := by
    unfold start at hn
    rw [show p+1-2 = p-1 by omega] at hn
    exact Nat.le_trans hn (Nat.le_trans (binom_bound _ _) (Nat.pow_le_pow_left
      (by rw [Nat.mul_succ, Nat.add_mul]; omega) _))
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  have := Nat.pow_pos (Nat.mul_pos (by omega : 0 < p+2) (by omega : 0 < k+1)) (n:=p-1)
  omega

/-- A common bound for the prefixes at both ends. The two length
inequalities come from gathering the active disks and adding a tower
to the free peg in each block, respectively. -/
theorem prefix_growth {p : Nat} (hp : 4 ≤ p) :
    ∃ M s : Nat, ∀ k n d t, n ≤ start (p+1) (k+2) → d ≤ n →
      t ≤ 2*(n+1)*(frameStewart p d+1) →
      frameStewart p (2*d) ≤ 16*(n+1)*(frameStewart p d+1) →
      t ≤ M*(k+1)^s := by
  let B := 2*(p+2)^(p-1)
  let e := 2+2*(2*p)
  refine ⟨(2*66^(2*p))*B^e, (p-1)*e, ?_⟩
  intro k n d t hn hd ht h2
  have hq : 3 ≤ p := by omega
  obtain ⟨h,r,hr,he⟩ := stage_for hq d
  have hu : frameStewart p d ≤ d*2^h := by
    rw [he]
    have H := frameStewart_stage_slope hq (Nat.le_of_lt hr) (Nat.zero_le _)
    rwa [(frameStewart_lengthFormula _ hq).1, Nat.zero_add, Nat.sub_zero] at H
  have hx := bound_exponent hp hd (show start p h ≤ d by omega) hu h2
  have hu' : frameStewart p d+1 ≤ (n+1)*2^h := by
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (2^h) hd
    have := Nat.two_pow_pos h
    omega
  calc
    t ≤ 2*(n+1)*((n+1)*(66*(n+1)^2)^(2*p)) :=
      Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.le_trans hu' (Nat.mul_le_mul_left _ hx)))
    _ = 2*66^(2*p)*(n+1)^e := by
      unfold e
      rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul, Nat.pow_two (n+1)]
      ac_rfl
    _ ≤ 2*66^(2*p)*(B*(k+1)^(p-1))^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (stage_size_bound hp hn) e)
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc (2*66^(2*p))]

end Hanoi
end
