module
public import Hanoi.Seed

/-! Bit-parallel reachability for the four finite initial rows. Bit x
represents the configuration with base-four digits x, smallest disk first. -/

@[expose] public section
namespace Hanoi.SeedProof

def unionBits (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => unionBits f m ||| f m

theorem union_iff (f : Nat → Nat) (m x : Nat) :
    (unionBits f m).testBit x = true ↔ ∃ i, i < m ∧ (f i).testBit x = true := by
  induction m with
  | zero => simp [unionBits]
  | succ m ih =>
    rw [unionBits, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,h,bit⟩|bit)
      · exact ⟨i, by omega,bit⟩
      · exact ⟨m, Nat.lt_succ_self _,bit⟩
    · rintro ⟨i,h,bit⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
      · exact .inr bit
      · exact .inl ⟨i,lt,bit⟩

def code (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => code f m + f m * 4^m

def shape (p : Nat → Nat → Bool) : Nat → Nat
  | 0 => 1
  | m+1 => unionBits (fun a => if p m a then shape p m <<< (a * 4^m) else 0) 4

private theorem shift_iff (x i j : Nat) : Nat.testBit (x <<< i) j = true ↔
    ∃ r, j = r + i ∧ x.testBit r = true := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ j
  · simp [h]
    constructor
    · exact fun e => ⟨j-i,by omega,e⟩
    · rintro ⟨r,rfl,hit⟩; simpa using hit
  · simp [h]
    omega

private theorem shape_step (p : Nat → Nat → Bool) (m j : Nat) :
    (shape p (m+1)).testBit j = true ↔
    ∃ a, a < 4 ∧ p m a = true ∧ ∃ r, j = r + a * 4^m ∧ (shape p m).testBit r = true := by
  rw [shape, union_iff]
  apply exists_congr
  intro a
  split
  · rw [shift_iff]
    simp [*]
  · simp [*]

private theorem shape_lt (p : Nat → Nat → Bool) {m j : Nat}
    (h : (shape p m).testBit j = true) : j < 4^m := by
  induction m generalizing j with
  | zero => simpa [shape, Nat.testBit_one_eq_true_iff_self_eq_zero] using h
  | succ m ih =>
    obtain ⟨a,ha,_,r,rfl,bit⟩ := (shape_step ..).mp h
    have le : a*4^m ≤ 3*4^m := Nat.mul_le_mul_right _ (by omega)
    have := ih bit
    rw [Nat.pow_succ]
    omega

private theorem code_lt (f : Nat → Nat) {m : Nat} (ok : ∀ i, i < m → f i < 4) :
    code f m < 4^m := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    have le : f m * 4^m ≤ 3*4^m := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (ok m (by omega)))
    have := ih (fun i h => ok i (by omega))
    rw [Nat.pow_succ, code]
    omega

theorem shape_iff (p : Nat → Nat → Bool) (f : Nat → Nat) {m : Nat}
    (ok : ∀ i, i < m → f i < 4) :
    (shape p m).testBit (code f m) = true ↔ ∀ i, i < m → p i (f i) = true := by
  induction m with
  | zero => simp [shape,code]
  | succ m ih =>
    have prev : ∀ i, i < m → f i < 4 := fun i h => ok i (by omega)
    rw [shape_step, code]
    constructor
    · rintro ⟨a,_,pa,r,e,b⟩
      have lr := shape_lt p b
      have lc := code_lt f prev
      have eq : f m = a := by
        rcases Nat.lt_trichotomy (f m) a with h|h|h
        · have t := Nat.mul_le_mul_right (4^m) (show f m + 1 ≤ a from h)
          rw [Nat.succ_mul] at t
          omega
        · exact h
        · have t := Nat.mul_le_mul_right (4^m) (show a + 1 ≤ f m from h)
          rw [Nat.succ_mul] at t
          omega
      subst a
      have : r = code f m := by omega
      subst r
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · exact pa
      · exact (ih prev).mp b i lt
    · intro h
      exact ⟨f m,ok m (by omega),h m (by omega),code f m,rfl,
        (ih prev).mpr (fun i hi => h i (by omega))⟩

def layer (i a b : Nat) (n : Nat) :=
  shape (fun j d => if j = i then d == a else
    if j < i then !(d == a || d == b) else true) n

def live (n : Nat) : Nat → Nat
  | 0 => shape (fun _ d => d == 1) n
  | t+1 => unionBits (fun i => unionBits (fun a => unionBits (fun b =>
      if a=b then 0 else ((live n t &&& layer i b a n) >>> (b*4^i)) <<< (a*4^i)
      ) 4) 4) n

def atDisk {n : Nat} (x : State n) (i : Nat) : Nat := if h : i < n then x ⟨i,h⟩ else 0

def index {n : Nat} (x : State n) := code (atDisk x) n

def Valid {n : Nat} (x : State n) := ∀ i, x i < 4

theorem shape_at {n : Nat} (p : Nat → Nat → Bool) {x : State n} (ok : Valid x) :
    (shape p n).testBit (index x) = true ↔ ∀ i : Fin n, p i (x i) = true := by
  have valid : ∀ i, i < n → atDisk x i < 4 := by
    intro i h
    rw [atDisk, dite_eq_left h]
    exact ok _
  rw [index, shape_iff _ _ valid]
  constructor
  · intro h i
    simpa [atDisk, i.isLt] using h i i.isLt
  · intro h i hi
    rw [atDisk, dite_eq_left hi]
    exact h ⟨i,hi⟩

theorem valid_move {n : Nat} {x : State n} (ok : Valid x) (i : Fin n) (b : Fin 4) :
    Valid (move x i b) := by
  intro j
  unfold move
  split
  · exact b.isLt
  · exact ok j

theorem layer_iff {n : Nat} {x : State n} (ok : Valid x) (i : Fin n) (a b : Nat) :
    (layer i a b n).testBit (index x) = true ↔
    x i = a ∧ ∀ j, j < i → x j ≠ a ∧ x j ≠ b := by
  rw [layer, shape_at _ ok]
  constructor
  · intro h
    refine ⟨by simpa using h i, ?_⟩
    intro j hj
    have l : j.val < i.val := hj
    simpa [l, Nat.ne_of_lt l] using h j
  · rintro ⟨rfl,h⟩ j
    by_cases he : j.val = i.val
    · have := Fin.ext he
      subst j
      simp
    by_cases hl : j.val < i.val
    · simpa [he, hl] using h j hl
    · simp [he, hl]

def digit (x i : Nat) := x / 4^i % 4

theorem index_digit {n : Nat} {x : State n} (ok : Valid x) (i : Fin n) :
    digit (index x) i = x i := by
  have valid : ∀ j, j < n → atDisk x j < 4 := by
    intro j hj
    rw [atDisk, dite_eq_left hj]
    apply ok
  have aux (m : Nat) (h : i.val < m) (hi : m ≤ n) :
      digit (code (atDisk x) m) i = x i := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [code,digit]
      have p : 0 < 4^i.val := Nat.pow_pos (by decide)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl'|lt
      · subst m
        rw [Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt (code_lt _ (fun j hj => valid j (by omega))),
          Nat.zero_add,Nat.mod_eq_of_lt (valid _ i.isLt),atDisk,dite_eq_left i.isLt]
      · have eq : 4^m = 4^(m-i.val-1) * 4 * 4^i.val := by
          rw [← Nat.pow_succ,← Nat.pow_add, show (m-i.val-1+1+i.val) = m by omega]
        rw [eq,← Nat.mul_assoc,← Nat.mul_assoc,Nat.add_mul_div_right _ _ p,
          Nat.add_mul_mod_self_right]
        exact ih lt (by omega)
  exact aux _ i.isLt (Nat.le_refl _)

theorem index_move {n : Nat} (x : State n) (i : Fin n) (b : Fin 4) :
    ∃ r, index x = r + x i * 4^i.val ∧ index (move x i b) = r + b.val * 4^i.val := by
  have e (m : Nat) (hm : m ≤ n) :
      ∃ r, code (atDisk x) m = r + (if i.val < m then x i * 4^i.val else 0) ∧
        code (atDisk (move x i b)) m = r + (if i.val < m then b.val * 4^i.val else 0) := by
    induction m with
    | zero => exact ⟨0,by simp [code],by simp [code]⟩
    | succ m ih =>
      have mn : m < n := hm
      obtain ⟨r,u,v⟩ := ih (by omega)
      rw [code, code, u, v]
      simp only [atDisk, dite_eq_left mn]
      by_cases eq : (⟨m,mn⟩ : Fin n) = i
      · have ei : i.val = m := (congrArg Fin.val eq).symm
        exact ⟨r, by simp [eq,ei], by simp [move,eq,ei]⟩
      · have ne : i.val ≠ m := fun h => eq (Fin.ext h.symm)
        refine ⟨r+x ⟨m,mn⟩ * 4^m,?_,?_⟩
        · split <;> split <;> omega
        · rw [move,ite_eq_right eq]
          split <;> split <;> omega
  simpa [index,i.isLt] using e n (Nat.le_refl _)

theorem live_of_path {n t : Nat} {x : State n} (ok : Valid x)
    {xs} (hx : xs ∈ paths 4 t x) : (live n t).testBit (index x) = true := by
  induction t generalizing x xs with
  | zero =>
    rw [paths] at hx
    split at hx
    · rename_i h
      rw [live, shape_at _ ok]
      exact fun i => beq_iff_eq.mpr (h i)
    · contradiction
  | succ t ih =>
    rw [paths] at hx
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
    split at hb
    case isFalse => contradiction
    rename_i h
    obtain ⟨ys,hy,_⟩ := List.mem_map.mp hb
    have valid := valid_move ok i b
    have bit := ih valid hy
    have mask : (layer i b (x i) n).testBit (index (move x i b)) = true := by
      apply (layer_iff valid ..).mpr
      refine ⟨by simp [move],?_⟩
      intro j hj
      rw [move,ite_eq_right (show j ≠ i from fun e => (Nat.lt_irrefl i.val) (e ▸ hj : i < i))]
      exact (h.2 j hj).symm
    rw [live, union_iff]
    refine ⟨i,i.isLt, (union_iff ..).mpr ⟨x i,ok _,(union_iff ..).mpr ⟨b,b.isLt,?_⟩⟩⟩
    rw [ite_eq_right h.1, shift_iff]
    obtain ⟨r,e,e'⟩ := index_move x i b
    refine ⟨r,e,?_⟩
    rw [Nat.testBit_shiftRight, Nat.add_comm, ← e', Nat.testBit_and, bit, mask]
    rfl
end Hanoi.SeedProof
end

