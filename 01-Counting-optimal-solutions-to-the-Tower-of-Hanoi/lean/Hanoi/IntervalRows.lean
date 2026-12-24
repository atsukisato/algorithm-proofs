module
public import Hanoi.RowLimit

/-! Directed rounding after one quadratic update. A stage shares one
binary exponent across all its entries. -/
@[expose] public section
namespace Hanoi
namespace IntervalRows

def scale (d : Nat) (v : Five) : Five :=
  ⟨v.p*d, v.t*d, v.x*d, v.y*d, v.z*d⟩

def rounded (up : Bool) (d : Nat) (v : Five) : Five :=
  let f := fun n => (n + (if up then d-1 else 0)) / d
  ⟨f v.p, f v.t, f v.x, f v.y, f v.z⟩

def exponent (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2 * exponent s j + s j

def update (k : Nat) (v : Nat → Five) (r : Nat) : Five :=
  (if r ≤ k+1 then (v r).part (k+1) else zeroFive).plus
    (if r = 0 then zeroFive else (v (r-1)).part (k+2))

def run (s : Nat → Nat) (up : Bool) : Nat → Nat → Five
  | 0, r => (initRows[r]?).getD zeroFive
  | j+1, r => rounded up (2^s j) (update (j+3) (run s up j) r)

def readP (peak : Bool) (s : Nat → Nat) (up : Bool) (j : Nat) :=
  if peak then maxThrough (fun i => (run s up j i).p) (j+4)
  else (run s up j 0).p

/-- Componentwise order on the five counts. -/
private def Below (v w : Five) : Prop :=
  v.p ≤ w.p ∧ v.t ≤ w.t ∧ v.x ≤ w.x ∧ v.y ≤ w.y ∧ v.z ≤ w.z

private theorem refl5 (v : Five) : Below v v := by
  simp [Below]

private theorem trans5 {u v w} (h : Below u v) (g : Below v w) : Below u w := by
  unfold Below at *
  omega

private theorem plus5 {u v x y} (h : Below u v) (g : Below x y) :
    Below (u.plus x) (v.plus y) := by
  simp only [Below, Five.plus] at *
  omega

private theorem part5 {u v} (h : Below u v) (b : Nat) :
    Below (u.part b) (v.part b) := by
  obtain ⟨_,ht,hx,hy,hz⟩ := h
  unfold Below Five.part
  dsimp only
  split <;>
    exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _),
      Nat.mul_le_mul ht (Nat.add_le_add hx (by assumption)),
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by assumption)) (Nat.add_le_add hx (by assumption)),
      Nat.add_le_add (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left (by assumption) _),
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (by assumption)⟩

private theorem update_mono {u v : Nat → Five} (k r : Nat) (hr : r ≤ k+2)
    (h : ∀ i, i ≤ k+1 → Below (u i) (v i)) :
    Below (update k u r) (update k v r) := by
  unfold update
  apply plus5
  · split
    · exact part5 (h _ (by omega)) _
    · exact refl5 _
  · split
    · exact refl5 _
    · exact part5 (h _ (by omega)) _

private theorem scale_part (d b : Nat) (v : Five) :
    (scale d v).part b = scale (d*d) (v.part b) := by
  simp only [Five.part, scale]
  split <;> simp only [Nat.add_mul, Nat.mul_add, Nat.pow_two, Five.mk.injEq] <;>
    repeat' first | apply And.intro | apply congrArg₂ Nat.add | ac_rfl

private theorem scale_update (k r d : Nat) (v : Nat → Five) :
    update k (fun i => scale d (v i)) r = scale (d*d) (update k v r) := by
  have z : scale (d*d) zeroFive = zeroFive := by simp [scale, zeroFive]
  have add (x y : Five) : scale (d*d) (x.plus y) = (scale (d*d) x).plus (scale (d*d) y) := by
    simp [scale, Five.plus, Nat.add_mul]
  unfold update
  rw [add]
  congr 1 <;> split <;> first | exact scale_part .. | exact z.symm

private theorem scale_mono {u v} (d : Nat) (h : Below u v) :
    Below (scale d u) (scale d v) :=
  ⟨Nat.mul_le_mul_right _ h.1, Nat.mul_le_mul_right _ h.2.1,
   Nat.mul_le_mul_right _ h.2.2.1, Nat.mul_le_mul_right _ h.2.2.2.1,
   Nat.mul_le_mul_right _ h.2.2.2.2⟩

private theorem round_step (v : Five) (e s : Nat) :
    Below (scale (2^(2*e+s)) (rounded false (2^s) v)) (scale (2^e*2^e) v) ∧
    Below (scale (2^e*2^e) v) (scale (2^(2*e+s)) (rounded true (2^s) v)) := by
  let d := 2^s
  have hd : 0 < d := Nat.two_pow_pos _
  have down (x : Nat) : x / d * d ≤ x := Nat.div_mul_le_self _ _
  have up (x : Nat) : x ≤ (x+(d-1)) / d * d := by
    have := Nat.mod_lt (x+(d-1)) hd
    have mod := Nat.mod_add_div (x+(d-1)) d
    rw [Nat.mul_comm d] at mod
    omega
  have eq (w : Five) : scale (2^(2*e+s)) w = scale (2^e*2^e) (scale d w) := by
    rw [Nat.mul_comm 2 e, Nat.pow_add, Nat.pow_mul, Nat.pow_two, Nat.mul_comm _ (2^s)]
    simp [scale, d, Nat.mul_assoc]
  rw [eq, eq]
  constructor <;> apply scale_mono
  · simp only [Below, rounded, scale, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨down _, down _, down _, down _, down _⟩
  · exact ⟨up _, up _, up _, up _, up _⟩

private theorem enclose (s : Nat → Nat) (j r : Nat) (hr : r ≤ j+4) :
    Below (scale (2^exponent s j) (run s false j r)) (stageRow (j+3) r) ∧
    Below (stageRow (j+3) r) (scale (2^exponent s j) (run s true j r)) := by
  induction j generalizing r with
  | zero =>
    rw [stageRow_init r hr]
    simp [run, scale, exponent, Below]
  | succ j ih =>
    have eq := stageRow_step (k := j+3) (r := r) (by omega) hr
    change stageRow (j+1+3) r = update (j+3) (stageRow (j+3)) r at eq
    rw [eq, run, run, exponent]
    constructor
    · refine trans5 (round_step _ _ _).1 ?_
      rw [← scale_update]
      exact update_mono _ _ hr (fun i hi => (ih i hi).1)
    · refine trans5 ?_ (round_step _ _ _).2
      rw [← scale_update]
      exact update_mono _ _ hr (fun i hi => (ih i hi).2)

/-- An enclosure for the left entry or the maximum, in integer units
of 2^exponent. The shift schedule is entirely arbitrary. -/
theorem enclose_read (peak : Bool) (s : Nat → Nat) (j : Nat) :
    readP peak s false j * 2^exponent s j ≤ rowSeries peak (j+3) ∧
    rowSeries peak (j+3) ≤ readP peak s true j * 2^exponent s j := by
  rw [rowSeries, ite_eq_right (by omega)]
  cases peak with
  | false =>
    have h := enclose s j 0 (Nat.zero_le _)
    exact ⟨h.1.1, h.2.1⟩
  | true =>
    let L := fun r => (run s false j r).p
    let V := fun r => (stageRow (j+3) r).p
    let U := fun r => (run s true j r).p
    change maxThrough L (j+4) * _ ≤ maxThrough V (j+4) ∧
      maxThrough V (j+4) ≤ maxThrough U (j+4) * _
    constructor
    · obtain ⟨r,hr,e⟩ := maxThrough_attained L (j+4)
      rw [e]
      exact Nat.le_trans (enclose s j r hr).1.1 (le_maxThrough V hr)
    · obtain ⟨r,hr,e⟩ := maxThrough_attained V (j+4)
      rw [e]
      exact Nat.le_trans (enclose s j r hr).2.1
        (Nat.mul_le_mul_right _ (le_maxThrough U hr))

/-- If both mantissas lie in the same power-of-two interval, the
same bracketing powers apply to the count after rescaling. -/
theorem exponent_bounds (peak : Bool) (s : Nat → Nat) (j e b : Nat)
    (he : exponent s j = e) (hl : 2^b ≤ readP peak s false j)
    (hu : readP peak s true j ≤ 2^(b+1)) :
    2^(b+e) ≤ rowSeries peak (j+3) ∧ rowSeries peak (j+3) ≤ 2^(b+e+1) := by
  have h := enclose_read peak s j
  rw [he] at h
  rw [show b+e+1 = b+1+e by omega, Nat.pow_add 2 b e, Nat.pow_add 2 (b+1) e]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hl) h.1,
    Nat.le_trans h.2 (Nat.mul_le_mul_right _ hu)⟩
end IntervalRows
end Hanoi
end
