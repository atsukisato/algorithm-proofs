module
public import PopStack.Local

/-! # Locality of descents after a fixed number of passes

The first pass needs access to the entire run containing a position.
Ascents delimit an interval on which this pass can be performed in
isolation. Later, the length-three run bound gives uniform locality.
-/

@[expose] public section
namespace PopStack

private theorem split_scan (a : ℕ) (z xs : List ℕ) (i : ℕ)
    (h : ¬desc (a :: xs) i) :
    scan a z xs = scan a z (xs.take i) ++ pop (xs.drop i) := by
  induction i generalizing a z xs with
  | zero =>
    cases xs with
    | nil => simp [pop]
    | cons b xs =>
      have h' : ¬b < a := by simpa [desc] using h
      simp [scan, h', pop]
  | succ i ih =>
    cases xs with
    | nil => simp [pop]
    | cons b xs =>
      have h' : ¬desc (b :: xs) i := by simpa [desc, show 0 ≤ (i : ℤ)+1 by omega] using h
      simp only [List.take_succ_cons, List.drop_succ_cons, scan]
      split
      · exact ih b (a :: z) xs h'
      · rw [ih b [] xs h', List.append_assoc]

theorem pop_split (xs : List ℕ) (i : ℕ) (h : ¬desc xs i) :
    pop xs = pop (xs.take (i+1)) ++ pop (xs.drop (i+1)) := by
  cases xs with
  | nil => simp [pop]
  | cons a xs => exact split_scan a [] xs i h

private theorem desc_drop (xs : List ℕ) (l j : ℕ) :
    desc (xs.drop l) j ↔ desc xs (l+j : ℕ) := by
  simp only [desc, Int.natCast_nonneg, Int.toNat_natCast, List.getElem?_drop, Nat.add_assoc]

private theorem pop_drop (xs : List ℕ) (l : ℕ) (hl : l ≤ xs.length)
    (h : ¬desc xs ((l : ℤ)-1)) :
    (pop xs).drop l = pop (xs.drop l) := by
  cases l with
  | zero => simp
  | succ l =>
    rw [pop_split xs l (by simpa using h)]
    exact List.drop_left' ((pop_perm _).length_eq.trans (by simp [hl]))

private theorem pop_take (xs : List ℕ) (r : ℕ) (hr : r < xs.length)
    (h : ¬desc xs r) : (pop xs).take (r+1) = pop (xs.take (r+1)) := by
  rw [pop_split xs r h]
  exact List.take_left' ((pop_perm _).length_eq.trans (by simp [show r+1 ≤ xs.length from hr]))

/-- Pop on any interval delimited by two non-descent boundaries. -/
theorem pop_segment (xs : List ℕ) (l r : ℕ) (hlr : l ≤ r) (hr : r < xs.length)
    (hl : ¬desc xs ((l : ℤ)-1)) (hu : ¬desc xs r) :
    ((pop xs).drop l).take (r-l+1) = pop ((xs.drop l).take (r-l+1)) := by
  rw [pop_drop xs l (by omega) hl,
      pop_take (xs.drop l) (r-l) (by rw [List.length_drop]; omega)
        (by rw [desc_drop, Nat.add_sub_of_le hlr]; exact hu)]

private theorem scan_decreasing (a : ℕ) (z xs : List ℕ)
    (hd : ∀ j : ℕ, j < xs.length → desc (a::xs) j) :
    scan a z xs = xs.reverse ++ a :: z := by
  induction xs generalizing a z with
  | nil => simp [scan]
  | cons b xs ih =>
    have h : b < a := by simpa [desc] using hd 0 (by simp)
    have h' : ∀ j : ℕ, j < xs.length → desc (b::xs) j := by
      intro j hj
      simpa [desc, show 0 ≤ (j : ℤ)+1 by omega] using hd (j+1) (by simpa)
    simp [scan, h, ih b (a::z) h']

private theorem pop_decreasing (xs : List ℕ)
    (hd : ∀ j : ℕ, j+1 < xs.length → desc xs j) : pop xs = xs.reverse := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    have h : ∀ j : ℕ, j < xs.length → desc (a::xs) j :=
      fun j hj => hd j (by simpa)
    simpa [pop] using scan_decreasing a [] xs h

theorem pop_at_segment (xs : List ℕ) (l r i : ℕ) (hli : l ≤ i) (hir : i ≤ r)
    (hr : r < xs.length) (hl : ¬desc xs ((l : ℤ)-1)) (hu : ¬desc xs r) :
    (pop xs)[i]? = (pop ((xs.drop l).take (r-l+1)))[i-l]? := by
  rw [← pop_segment xs l r (by omega) hr hl hu,
      List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_of_le hli]

/-- The output at an index of a maximal descending run is the input
at the reflected index. Either boundary of the run may be an endpoint. -/
theorem pop_run (xs : List ℕ) (l r i : ℕ) (hli : l ≤ i) (hir : i ≤ r)
    (hr : r < xs.length) (hl : ¬desc xs ((l : ℤ)-1)) (hu : ¬desc xs r)
    (hd : ∀ j : ℕ, l ≤ j → j < r → desc xs j) :
    (pop xs)[i]? = xs[l+r-i]? := by
  have len : ((xs.drop l).take (r-l+1)).length = r-l+1 := by
    rw [List.length_take, List.length_drop]; omega
  have rev : pop ((xs.drop l).take (r-l+1)) = ((xs.drop l).take (r-l+1)).reverse := by
    apply pop_decreasing
    intro j hj
    rw [len] at hj
    have h := (desc_drop xs l j).mpr (hd _ (by omega) (by omega))
    unfold desc at *
    rw [Int.toNat_natCast, List.getElem?_take_of_lt (by omega),
      List.getElem?_take_of_lt (by omega)]
    simpa only [Int.toNat_natCast] using h
  rw [pop_at_segment xs l r i hli hir hr hl hu, rev,
      List.getElem?_reverse (by omega), len, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop]
  congr 1
  omega

private def Agree (xs ys : List ℕ) (l u : ℤ) : Prop :=
  ∀ i : ℕ, l ≤ i → i ≤ u → xs[i]? = ys[i]?

private theorem agree_desc {xs ys : List ℕ} {l u : ℤ} (h : Agree xs ys l u) (i : ℤ)
    (hl : l ≤ i) (hu : i+1 ≤ u) (hi : 0 ≤ i) :
    desc xs i ↔ desc ys i := by
  unfold desc
  rw [h i.toNat (by omega) (by omega), h (i.toNat+1) (by omega) (by omega)]

private theorem agree_pop {xs ys : List ℕ} {l u : ℤ} (h : Agree xs ys l (u+1))
    (hl : ¬desc xs l) (hu : ¬desc xs u) (hl₀ : 0 ≤ l)
    (hx : u < xs.length) (hy : u < ys.length) (i : ℕ)
    (hli : l < i) (hir : (i : ℤ) ≤ u) :
    (pop xs)[i]? = (pop ys)[i]? := by
  let a := l.toNat+1
  have ha : (a : ℤ)-1 = l := by dsimp [a]; omega
  have hly := mt (agree_desc h l le_rfl (by omega) hl₀).mpr hl
  have huy := mt (agree_desc h u (by omega) (by omega) (by omega)).mpr hu
  have eq : (xs.drop a).take (u.toNat-a+1) = (ys.drop a).take (u.toNat-a+1) := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
    split
    · exact h _ (by omega) (by omega)
    · rfl
  rw [pop_at_segment xs a u.toNat i (by omega) (by omega) (by omega)
        (by rwa [ha]) (by rwa [Int.toNat_of_nonneg (by omega)]),
      pop_at_segment ys a u.toNat i (by omega) (by omega) (by omega)
        (by rwa [ha]) (by rwa [Int.toNat_of_nonneg (by omega)]), eq]

private theorem near_boundary (xs : List ℕ) (i : ℤ) :
    ∃ k, i ≤ k ∧ k ≤ i+2 ∧ ¬desc (pop xs) k := by
  by_cases h₁ : desc (pop xs) i
  · by_cases h₂ : desc (pop xs) (i+1)
    · exact ⟨i+2, by omega, le_rfl, desc_short xs i h₁ h₂⟩
    · exact ⟨i+1, by omega, by omega, h₂⟩
  · exact ⟨i, le_rfl, by omega, h₁⟩

private theorem agree_later {xs ys : List ℕ} {l u : ℤ}
    (h : Agree (pop xs) (pop ys) l u) (hl : 0 ≤ l)
    (hx : u < (pop xs).length) (hy : u < (pop ys).length) :
    Agree (pop (pop xs)) (pop (pop ys)) (l+3) (u-3) := by
  intro i hi hi'
  obtain ⟨a, ha, ha', hna⟩ := near_boundary xs ((i:ℤ)-3)
  obtain ⟨b, hb, hb', hnb⟩ := near_boundary xs i
  exact agree_pop (fun j hj hj' => h j (by omega) (by omega)) hna hnb
    (by omega) (by omega) (by omega) i (by omega) (by omega)

private theorem agree_rows {xs ys : List ℕ} {l u : ℤ}
    (h : Agree xs ys l (u+1)) (hl : ¬desc xs l) (hu : ¬desc xs u)
    (hl₀ : 0 ≤ l) (hx : u < xs.length) (hy : u < ys.length) (r : ℕ) (hr : 1 ≤ r) :
    Agree (row xs r) (row ys r) (l+3*r-2) (u+3-3*r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro i hi hi'
    exact agree_pop h hl hu hl₀ hx hy i (by omega) (by omega)
  | succ r hr ih =>
    intro i hi hi'
    have h₁ := (row_perm xs r).length_eq
    have h₂ := (row_perm ys r).length_eq
    cases r with
    | zero => omega
    | succ s =>
      rw [row] at ih h₁ h₂
      exact agree_later ih (by omega) (by omega) (by omega) i (by omega) (by omega)

/-- Agreement between initial ascents gives agreement at interior descent
cuts after any fixed positive number of passes. -/
theorem desc_agree {n : ℕ} (π σ : Equiv.Perm (Fin n)) (l u : ℤ)
    (h : ∀ i : Fin n, l ≤ (i.val : ℤ) → (i.val : ℤ) ≤ u+1 → π i = σ i)
    (hl : ¬desc (input π) l) (hu : ¬desc (input π) u)
    (hl0 : 0 ≤ l) (hu0 : u+1 < (n:ℤ)) (r : ℕ) (hr : 1 ≤ r)
    (j : ℤ) (hj : l+3*(r:ℤ) ≤ j) (hj' : j+3*(r:ℤ) ≤ u) :
    desc (row (input π) r) j ↔ desc (row (input σ) r) j := by
  have h₁ : Agree (input π) (input σ) l (u+1) := by
    intro i hi hi'
    rw [input, input, List.getElem?_ofFn, List.getElem?_ofFn]
    split
    next hlt => rw [h ⟨i,hlt⟩ hi hi']
    · rfl
  exact agree_desc (agree_rows h₁ hl hu hl0 (by simp; omega) (by simp; omega) r hr)
    j (by omega) (by omega) (by omega)

end PopStack
end
