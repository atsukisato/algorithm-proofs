module
public import Hanoi.SplitConverse
public import Hanoi.Timing

/-!
# Counting interleavings on five or more pegs

The structural input concerns individual paths. A record consists of three
normalized transfers and the insertion times at the two ends. The length of
the decoded path forces an optimal split and optimality of each projection.
Counting all records gives the upper estimate in Section 5.
-/

namespace Hanoi

namespace GeneralEncoding

/-- Swap one end of the normalized transfer with the parking peg. -/
@[expose] public def swapPeg (a y p : Nat) : Nat := if p = a then y else if p = y then a else p

/-- Insert the missing peg in the order-preserving labeling. -/
@[expose] public def restore (y a : Nat) := if a < y then a else a+1

/-- At time i the two records give lower and upper bounds on the number
of large moves. One is exact outside the middle interval. In the middle
exactly t small moves have occurred. -/
@[expose] public def largeSoFar (t big total i : Nat) (u v : List Nat) :=
  max (Timing.read u i) (min (big - Timing.read v (total-i)) (i-t))

@[expose] public def unpack (n y t : Nat) {m b : Nat} (small : List (State m))
    (large : List (State b)) (u v : List Nat) : List (State n) :=
  (List.range (small.length + large.length)).map fun i =>
    let j := largeSoFar t large.length (small.length + large.length) (i+1) u v
    fun d =>
      if h : d.val < m then
        (((fun _ => 0) :: small).getD (i+1-j) (fun _ => 0)) ⟨d.val,h⟩
      else if hb : d.val-m < b then
        restore y ((((fun _ => 0) :: large).getD j (fun _ => 0)) ⟨d.val-m,hb⟩)
      else 0

/-- Relabel the two small paths to run from 0 to y and then from y to 1.
The large path uses the labels 0 through p except y. -/
@[expose] public def merge (_p n y : Nat) {m b : Nat} (x z : List (State m))
    (w : List (State b)) (u v : List Nat) : List (State n) :=
  unpack n y x.length ((x.map fun s i => swapPeg 1 y (s i)) ++
    (z.map fun s i => swapPeg 0 y (s i))) w u v

end GeneralEncoding
open GeneralEncoding

/-- At sufficiently late stages, each shortest path is a merge with
polynomially many timestamps. The three paths need only be legal transfers.
The number of pegs is p+1. -/
@[expose] public def GeneralPathCover : Prop :=
  ∀ p, 4 ≤ p → ∃ K M s : Nat, ∀ k, K ≤ k → ∀ r, r ≤ width (p+1) (k+1) →
    let n := start (p+1) (k+1) + r
    let L := M*(k+1)^s
    ∀ xs : List (State n), xs.length = frameStewart (p+1) n → finishes (p+1) (fun _ => 0) xs →
      ∃ m b, m+b = n ∧ ∃ y, 2 ≤ y ∧ y ≤ p ∧
        ∃ (x z : List (State m)) (w : List (State b)) (u v : List Nat),
          finishes (p+1) (fun _ => 0) x ∧ finishes (p+1) (fun _ => 0) z ∧
          finishes p (fun _ => 0) w ∧
          List.length u = L ∧ List.length v = L ∧
          (∀ t ∈ u, t ≤ xs.length) ∧ (∀ t ∈ v, t ≤ xs.length) ∧
          xs = merge p n y x z w u v

namespace GeneralEncoding

private theorem merge_lengths {p n m b y : Nat} {x z : List (State m)}
    {w : List (State b)} {u v : List Nat} (hp : 3 ≤ p) (eq : m+b = n)
    (hx : finishes (p+1) (fun _ => 0) x) (hz : finishes (p+1) (fun _ => 0) z)
    (hw : finishes p (fun _ => 0) w)
    (len : (merge p n y x z w u v).length = frameStewart (p+1) n) :
    frameStewart (p+1) (m+b) = 2 * frameStewart (p+1) m + frameStewart p b ∧
    x.length = frameStewart (p+1) m ∧ z.length = frameStewart (p+1) m ∧
    w.length = frameStewart p b := by
  subst n
  have short := (shortest_iff_minimum ..).mp
    (frameStewart_shortest (p+1) m (Nat.le_succ_of_le hp))
  have left := short.2 x hx
  have right := short.2 z hz
  have middle := ((shortest_iff_minimum ..).mp (frameStewart_shortest _ b hp)).2 w hw
  have split : frameStewart (p+1) (m+b) ≤ 2 * frameStewart (p+1) m + frameStewart p b := by
    cases b with
    | zero => rw [Nat.add_zero m]; omega
    | succ b =>
      obtain ⟨d,rfl⟩ : ∃ d, p = d+3 := ⟨p-3, by omega⟩
      exact frameStewart_recurrence.2.2.1 d m (b+1) (Nat.succ_pos b)
  simp only [merge, unpack, List.length_map, List.length_range, List.length_append] at len
  omega

private theorem binom_le (n r : Nat) : binom n r ≤ 2^n := by
  induction n generalizing r with
  | zero => cases r <;> simp [binom]
  | succ n ih =>
    cases r with
    | zero => exact Nat.two_pow_pos _
    | succ r =>
      rw [binom, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

/-- The largest increment through stage k is 2^k. -/
private theorem cost_le {p : Nat} (hp : 3 ≤ p) (k r : Nat) (hr : r ≤ width p k) :
    frameStewart p (start p k + r) ≤ (start p k + r) * 2^k := by
  rw [(frameStewart_lengthFormula p hp).2.2 k r hr, Nat.add_mul]
  apply Nat.add_le_add_right
  clear hr
  induction k with
  | zero => simp [start_zero hp, (frameStewart_lengthFormula p hp).1]
  | succ k ih =>
    rw [start_succ hp, (frameStewart_lengthFormula p hp).2.2 _ _ (Nat.le_refl _)]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ k)))
    rw [Nat.add_mul]
    exact Nat.add_le_add_right ih _

private theorem bits {p k r : Nat} (hp : 4 ≤ p) (hr : r ≤ width (p+1) (k+1)) :
    let q := (p+4)*(k+1)
    r+1 ≤ 2^q ∧ p+1 ≤ 2^q ∧
      frameStewart (p+1) (start (p+1) (k+1) + r) + 1 ≤ 2^q := by
  have hp' : 3 ≤ p+1 := by omega
  have hn : start (p+1) (k+1) + r ≤ 2^(k+p) := by
    apply Nat.le_trans (Nat.add_le_add_left hr _)
    rw [← start_succ hp']
    unfold start
    rw [show k+1+1+(p+1)-3 = k+p by omega]
    exact binom_le _ _
  have ht := Nat.le_trans (cost_le hp' _ _ hr) (Nat.mul_le_mul_right _ hn)
  rw [← Nat.pow_add] at ht
  have grow (i a : Nat) (ha : a ≤ 2^i) (hi : i+1 ≤ (p+4)*(k+1)) :
      a+1 ≤ 2^((p+4)*(k+1)) := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) hi)
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos i
    omega
  dsimp
  refine ⟨grow (k+p) r (by omega) ?_, grow p p (Nat.le_of_lt Nat.lt_two_pow_self) ?_,
    grow _ _ ht ?_⟩ <;> rw [Nat.mul_succ, Nat.add_mul] <;> omega

private theorem overhead {p k r : Nat} (hp : 4 ≤ p) (hr : r ≤ width (p+1) (k+1))
    (M s : Nat) :
    let t := frameStewart (p+1) (start (p+1) (k+1) + r)
    let L := M*(k+1)^s
    (r+1) * ((p+1) * ((t+1)^L * (t+1)^L)) ≤ 2^(2*(p+4)*(M+1)*(k+1)^(s+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := bits hp hr
  let L := M*(k+1)^s
  have h₄ := Nat.pow_le_pow_left h₃ L
  apply Nat.le_trans (Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ (Nat.mul_le_mul h₄ h₄)))
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let q := (p+4)*(k+1)
  have hq : q ≤ q * (k+1)^s :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  change q + (q + (q*L + q*L)) ≤ _
  calc
    _ ≤ q*(k+1)^s + (q*(k+1)^s + (q*L + q*L)) :=
      Nat.add_le_add hq (Nat.add_le_add_right hq _)
    _ = _ := by unfold q L; rw [Nat.pow_succ, Nat.mul_succ (2 * _)]; grind

private def pairs {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap fun a => bs.map fun b => (a,b)

private theorem pairs_length {α β : Type} (as : List α) (bs : List β) :
    (pairs as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [pairs]
  | cons a as ih =>
    unfold pairs at *
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.succ_mul, Nat.add_comm]

private theorem mem_pairs {α β : Type} {as : List α} {bs : List β} {a : α} {b : β}
    (ha : a ∈ as) (hb : b ∈ bs) : (a,b) ∈ pairs as bs :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

/-- All length-m timestamp records with entries in [0,t]. -/
private def words (t : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (pairs (List.range (t+1)) (words t m)).map fun (i,w) => i :: w

private theorem words_length (t m : Nat) : (words t m).length = (t+1)^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words, List.length_map, pairs_length, ih, List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem mem_words {t m : Nat} {w : List Nat} (l : w.length = m) (bound : ∀ i ∈ w, i ≤ t) :
    w ∈ words t m := by
  subst m
  induction w with
  | nil => simp [words]
  | cons i w ih =>
    rw [List.length_cons, words]
    exact List.mem_map.mpr ⟨(i,w), mem_pairs (List.mem_range.mpr (Nat.lt_succ_of_le
      (bound i (by simp)))) (ih (fun j h => bound j (by simp [h]))), rfl⟩

private noncomputable def transfers (p n : Nat) :=
  paths p (frameStewart p n) (n := n) (fun _ => 0)

private theorem length_transfers {p n : Nat} (hp : 3 ≤ p) :
    (transfers p n).length = P p n := by
  rw [transfers, length_paths, P_eq_frameStewart_count _ _ hp]
  rfl

private noncomputable def candidates (p n m b L : Nat) :=
  let ts := words (frameStewart (p+1) n) L
  let small := transfers (p+1) m
  (pairs (List.range (p+1)) (pairs (pairs ts ts)
    (pairs (pairs small small) (transfers p b)))).map fun (y,(u,v),(x,z),w) =>
      merge p n y x z w u v

private theorem length_candidates {p n m b L : Nat} (hp : 3 ≤ p) :
    (candidates p n m b L).length =
      (p+1) * (((frameStewart (p+1) n+1)^L * (frameStewart (p+1) n+1)^L) *
        (P (p+1) m ^ 2 * P p b)) := by
  simp only [candidates, List.length_map, List.length_range, pairs_length, words_length,
    length_transfers hp, length_transfers (Nat.le_succ_of_le hp), Nat.pow_two]

/-- Clamping lets us index all legal splits by all r+1 possible offsets.
Repetition can only increase the size of a cover. -/
private def clamp (p k r t : Nat) :=
  min (min r (width (p+1) k)) (max (r - width p (k+1)) t)

private theorem range_length_le {α : Type} {f : Nat → List α} {N A : Nat}
    (h : ∀ t, t < N → (f t).length ≤ A) : ((List.range N).flatMap f).length ≤ N*A := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
      Nat.succ_mul]
    exact Nat.add_le_add (ih (fun t ht => h t (by omega))) (h N (by omega))

private noncomputable def weight (p k r t : Nat) :=
  let i := clamp p k r t
  P (p+1) (start (p+1) k + i)^2 * P p (start p (k+1) + (r-i))

private noncomputable def bySplit (p k r L t : Nat) :=
  let i := clamp p k r t
  candidates p (start (p+1) (k+1) + r) (start (p+1) k + i)
    (start p (k+1) + (r-i)) L

private theorem count {p k r L : Nat} (hp : 3 ≤ p)
    (sub : transfers (p+1) (start (p+1) (k+1) + r) ⊆
      (List.range (r+1)).flatMap (bySplit p k r L)) :
    let n := start (p+1) (k+1) + r
    let w := (frameStewart (p+1) n + 1)^L
    P (p+1) n ≤ (r+1) * ((p+1) * (w*w)) * maxThrough (weight p k r) r := by
  have hd : (transfers (p+1) (start (p+1) (k+1) + r)).Nodup := nodup_paths ..
  have h := hd.length_le_of_subset sub
  rw [length_transfers (Nat.le_succ_of_le hp)] at h
  apply Nat.le_trans h
  rw [Nat.mul_assoc (r+1)]
  apply range_length_le
  intro t ht
  unfold bySplit
  dsimp
  rw [length_candidates hp, Nat.mul_assoc (p+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_maxThrough (weight p k r)
    (show t ≤ r by omega)))

end GeneralEncoding

/-- Count records instead of paths. The coefficient absorbs the finitely many
stages before the structural hypothesis starts to apply. -/
public theorem interleaving_of_cover (cover : GeneralPathCover) : InterleavingBound := by
  intro p hp
  obtain ⟨K,M,s,H⟩ := cover p hp
  let early := fun k => maxThrough (fun r => P (p+1) (start (p+1) (k+1) + r))
    (width (p+1) (k+1))
  let B := maxThrough early K
  let A := 2*(p+4)*(M+1)
  refine ⟨A+B, s+1, ?_⟩
  intro k r hr
  have hp' : 3 ≤ p := by omega
  obtain ⟨t,_,ht⟩ := maxThrough_attained (weight p k r) r
  let i := clamp p k r t
  have hwidth := hr
  rw [width_add hp'] at hwidth
  refine ⟨i, r-i, ?_, ?_, ?_, ?_⟩
  · unfold i clamp; omega
  · unfold i clamp; omega
  · unfold i clamp; omega
  by_cases hk : K ≤ k
  · have sub : transfers (p+1) (start (p+1) (k+1) + r) ⊆
        (List.range (r+1)).flatMap (bySplit p k r (M*(k+1)^s)) := by
      intro xs hxs
      obtain ⟨len,fin⟩ := mem_paths.mp hxs
      obtain ⟨m,b,eq,y,_,hy,x,z,w,u,v,hx,hz,hw,hu,hv,bu,bv,he⟩ :=
        H k hk r hr xs len fin
      obtain ⟨opt,lx,lz,lw⟩ := merge_lengths hp' eq hx hz hw ((congrArg List.length he.symm).trans len)
      obtain ⟨a,c,ha,hc,hr',rfl,rfl⟩ := frameStewart_split_converse hp' hr eq opt
      apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (by omega),?_⟩
      have clamp_eq : clamp p k r a = a := by unfold clamp; omega
      unfold bySplit
      rw [clamp_eq]
      dsimp
      rw [show r-a=c by omega]
      rw [len] at bu bv
      exact List.mem_map.mpr ⟨(y,(u,v),(x,z),w),mem_pairs (List.mem_range.mpr (by omega))
        (mem_pairs (mem_pairs (mem_words hu bu) (mem_words hv bv))
          (mem_pairs (mem_pairs (mem_paths.mpr ⟨lx,hx⟩) (mem_paths.mpr ⟨lz,hz⟩))
            (mem_paths.mpr ⟨lw,hw⟩))),
          he.symm⟩
    have bound := count hp' sub
    rw [ht] at bound
    apply Nat.le_trans bound
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (overhead hp hr M s) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_right A B)))
  · have early_bound : P (p+1) (start (p+1) (k+1) + r) ≤ B := by
      have h : P (p+1) (start (p+1) (k+1) + r) ≤ early k :=
        le_maxThrough (fun j => P (p+1) (start (p+1) (k+1) + j)) hr
      exact Nat.le_trans h (le_maxThrough early (by omega))
    have hb : B ≤ (A+B)*(k+1)^(s+1) :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    apply Nat.le_trans (Nat.le_trans early_bound hb)
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _
      (Nat.mul_pos (Nat.pow_pos (P_pos _ _ (Nat.le_succ_of_le hp'))) (P_pos _ _ hp')))

end Hanoi
