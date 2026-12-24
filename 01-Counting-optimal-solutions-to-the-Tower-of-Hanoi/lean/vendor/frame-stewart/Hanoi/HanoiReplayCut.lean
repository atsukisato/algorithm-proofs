module

public import HanoiReplay

@[expose] public section

/-! A cut for simultaneous essential replays. The central move, if any, is
included in both outward paths. This makes every low disk active on both
sides and costs at most one extra letter. -/
namespace Hanoi.Replay
open Essential GrosuCut

variable {n p r : Nat} {w : Word p}

/-- The two arms are oriented away from the cut. The left arm is read
backwards in the original word. Only the upper boards must agree. -/
structure Fork (n : Nat) (w : Word p) where
  low : Nat
  bound : low ≤ n
  u : Board n p
  v : Board n p
  xs : List (Move n p)
  ys : List (Move n p)
  P : Fin p
  Q : Fin p
  diff : P ≠ Q
  left : LegalPath u xs
  right : LegalPath v ys
  loL : Covers low xs
  loR : Covers low ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  common : ∀ i : Fin n, low ≤ i.val → u i = v i
  offL : Avoids P (high low u xs)
  offR : Avoids Q (high low v ys)
  pre : (word u xs).reverse <+: w
  suf : word v ys <:+ w
  len : xs.length + ys.length ≤ w.length + 1

def Fork.flip (f : Fork n w) : Fork n w.reverse :=
  ⟨f.low, f.bound, f.v, f.u, f.ys, f.xs, f.Q, f.P, f.diff.symm,
   f.right, f.left, f.loR, f.loL, fun i => (f.seen i).symm,
   fun i h => (f.common i h).symm, f.offR, f.offL, f.suf.reverse,
   by simpa using f.pre.reverse, by rw [List.length_reverse,Nat.add_comm]; exact f.len⟩

theorem Avoids.sub {t : Word p} {P : Fin p} (h : Avoids P w) (inc : t.Sublist w) : Avoids P t :=
  fun e he => h e (inc.subset he)

theorem Avoids.step {P a b : Fin p} (h : Avoids P (edge a b::w)) :
    (a ≠ P ∧ b ≠ P) ∧ Avoids P w := by
  have hh := h _ List.mem_cons_self
  refine ⟨?_,fun e he => h e (List.mem_cons_of_mem _ he)⟩
  unfold edge at hh
  split at hh <;> simp only at hh <;> omega

theorem Avoids.start {P : Fin p} {c : Board n p} {xs : List (Move n p)}
    (h : Avoids P (word c xs)) {i : Fin n} (v : Visits xs i) : c i ≠ P := by
  induction xs generalizing c with
  | nil => simp [Visits] at v
  | cons a xs ih =>
    rw [word] at h
    by_cases eq : i = a.1
    · exact eq.symm ▸ h.step.1.1
    · have a' := ih h.step.2 (((visits_cons ..).mp v).resolve_left (Ne.symm eq))
      simpa [place,eq] using a'

theorem high_sub (r : Nat) (c : Board n p) (xs : List (Move n p)) :
    (high r c xs).Sublist (word c xs) := by
  induction xs generalizing c with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [high,word]
    split
    · exact .cons _ (ih _)
    · exact .cons₂ _ (ih _)

/-- A fixed end of an outward arm, including the exact board at
which its moves start. An empty block can prescribe just the endpoint. -/
structure EndBlock (n p : Nat) where
  atStart : Board n p
  moves : List (Move n p)

def EndBlock.Marks (L : EndBlock n p) (c : Board n p) (xs : List (Move n p)) :=
  ∃ before, xs = before ++ L.moves ∧ run c before = L.atStart

variable {L R : EndBlock n p}

theorem EndBlock.Marks.push {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c xs) (step : Legal c a) :
    L.Marks (place c a.1 a.2) ((a.1,c a.1)::xs) := by
  obtain ⟨us,rfl,e⟩ := h
  exact ⟨(a.1,c a.1)::us,rfl,by rw [run,(undo c a step).2]; exact e⟩

theorem EndBlock.Marks.pop {c : Board n p} {xs : List (Move n p)} {a : Move n p}
    (h : L.Marks c (a::xs)) (room : L.moves.length ≤ xs.length) :
    L.Marks (place c a.1 a.2) xs := by
  obtain ⟨us,e,r⟩ := h
  cases us with
  | nil =>
    have := congrArg List.length e
    simp only [List.length_cons,List.nil_append] at this
    omega
  | cons b us =>
    rw [List.cons_append] at e
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨us,rfl,r⟩

/- The two budgets bound the arms separately. At a budget boundary
the opposite word must avoid some peg, so the cut can stop there. -/
private def Fits (n : Nat) (L R : EndBlock n p) (w : Word p) (u v : Nat) : Prop :=
  ∃ f : Fork n w, f.xs.length ≤ u ∧ f.ys.length ≤ v ∧ L.Marks f.u f.xs ∧ R.Marks f.v f.ys

variable {u v : Nat}

private structure Join (L R : EndBlock n p) (w : Word p) (r : Nat) (c : Board n p)
    (xs ys : List (Move n p)) : Prop where
  left : LegalPath c xs
  right : LegalPath c ys
  loL : Covers r xs
  loR : Covers r ys
  seen : ∀ i, Visits xs i ∨ Visits ys i
  eq : (word c xs).reverse ++ word c ys = w
  markL : L.Marks c xs
  markR : R.Marks c ys

variable {c : Board n p} {xs ys : List (Move n p)}

private theorem Join.swap (h : Join L R w r c xs ys) : Join R L w.reverse r c ys xs :=
  ⟨h.right,h.left,h.loR,h.loL,fun i => (h.seen i).symm, by simp [← h.eq],h.markR,h.markL⟩

private theorem Join.finish (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (hr : r ≤ n)
    {P Q : Fin p} (ne : P ≠ Q) (a : Avoids P (high r c xs)) (b : Avoids Q (high r c ys)) :
    Fits n L R w u v := by
  refine ⟨⟨r,hr,c,c,xs,ys,P,Q,ne,h.left,h.right,h.loL,h.loR,h.seen,
    fun _ _ => rfl,a,b,?_,?_,?_⟩,hu,hv,h.markL,h.markR⟩
  · rw [← h.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq]

private def Possible (n : Nat) (L R : EndBlock n p) (w : Word p) (u v r : Nat) : Prop :=
  ∃ c : Board n p, ∃ xs ys, Join L R w r c xs ys ∧ xs.length ≤ u ∧ ys.length ≤ v

private theorem maximal {r : Nat} (hr : r ≤ n) (a : Possible n L R w u v r) :
    ∃ t, t ≤ n ∧ Possible n L R w u v t ∧ (t < n → ¬Possible n L R w u v (t+1)) := by
  by_cases improve : r < n ∧ Possible n L R w u v (r+1)
  · exact maximal (r := r+1) (by omega) improve.2
  · exact ⟨r,hr,a,fun lt b => improve ⟨lt,b⟩⟩
termination_by n-r

private theorem grow {b : Fin n} (hb : b.val = r) (h : Covers r xs)
    (v : Visits xs b) : Covers (r+1) xs := by
  intro i hi
  by_cases e : i = b
  · exact e.symm ▸ v
  · exact h i (by omega)

private theorem not_both (h : Join L R w r c xs ys) (hu : xs.length ≤ u) (hv : ys.length ≤ v) (no : ¬Possible n L R w u v (r+1))
    (b : Fin n) (hb : b.val = r) (a : Visits xs b) (d : Visits ys b) : False :=
  no ⟨c,xs,ys,{ h with loL := grow hb h.loL a, loR := grow hb h.loR d },hu,hv⟩

private theorem Join.slide {a : Move n p} (h : Join L R w r c xs (a::ys))
    (tail : Covers r ys) (room : R.moves.length ≤ ys.length) : Join L R w r (place c a.1 a.2) ((a.1,c a.1)::xs) ys := by
  obtain ⟨step,restore⟩ := undo c a h.right.1
  refine ⟨⟨step,by rw [restore]; exact h.left⟩,h.right.2,
    fun i hi => (visits_cons ..).mpr (.inr (h.loL i hi)),tail,?_,?_,h.markL.push h.right.1,h.markR.pop room⟩
  · intro i
    have v := h.seen i
    rw [visits_cons] at v ⊢
    exact v.elim (fun l => .inl (.inr l)) (fun t => t.elim (fun e => .inl (.inl e)) Or.inr)
  · simp only [← h.eq,word,restore,List.reverse_cons,List.append_assoc,List.singleton_append]
    simp [place,edge_symm (c a.1) a.2]

private theorem center {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length < u) (hv : (a::ys).length ≤ v)
    (no : ¬Possible n L R w u v (r+1)) (tail : Covers r ys)
    (room : R.moves.length ≤ ys.length) (ha : a.1.val = r) (fix : ¬Visits xs a.1) : Fits n L R w u v := by
  have s := h.slide tail room
  have v : Visits ((a.1,c a.1)::xs) a.1 := (visits_cons ..).mpr (.inl rfl)
  have v' : Visits (a::ys) a.1 := (visits_cons ..).mpr (.inl rfl)
  have fixed : ¬Visits ys a.1 := not_both s (show ((a.1,c a.1)::xs).length ≤ u from hu)
    (Nat.le_trans (by simp) hv) no a.1 ha v
  refine ⟨⟨r+1,by omega,_,_,_,_,_,_,h.right.1.1,s.left,h.right,
    grow ha s.loL v,grow ha h.loR v',?_,?_,?_,?_,?_,?_,?_⟩,hu,hv,s.markL,h.markR⟩
  · intro i
    exact (h.seen i).imp (fun l => (visits_cons ..).mpr (.inr l)) id
  · intro i hi
    simp [place,show i ≠ a.1 by omega]
  · have restore := (undo c a h.right.1).2
    simp only [high,if_pos (show a.1.val < r+1 by omega),restore]
    exact locked _ (by omega) _ _ h.left fix
  · have off := locked a.1 (show a.1.val ≤ r+1 by omega) _ _ h.right.2 fixed
    rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
    simpa only [high,if_pos (show a.1.val < r+1 by omega)] using off
  · rw [← s.eq]; exact List.prefix_append ..
  · rw [← h.eq]; exact List.suffix_append ..
  · simp [← h.eq,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem lastLow {a : Move n p} (h : Join L R w r c xs (a::ys))
    (hu : xs.length ≤ u) (hv : (a::ys).length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) (miss : ¬Covers r ys) :
    Fits n L R w u v := by
  have crit : a.1.val < r ∧ ¬Visits ys a.1 := by
    apply Classical.byContradiction
    intro fail
    apply miss
    intro i hi
    rcases (visits_cons ..).mp (h.loR i hi) with e | v
    · subst i; exact Classical.byContradiction (fun nv => fail ⟨hi,nv⟩)
    · exact v
  have vb : Visits ys b := by
    rcases (visits_cons ..).mp ((h.seen b).resolve_left fix) with e | v
    · omega
    · exact v
  have ne : c b ≠ a.2 := by
    have bar := barrier a.1 b (by omega) _ _ h.right.2 crit.2
    intro eq
    exact bar.1 (by simp [place,show b ≠ a.1 by omega,eq]) vb
  apply h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
  have off := locked a.1 (show a.1.val ≤ r by omega) _ _ h.right.2 crit.2
  rw [show place c a.1 a.2 a.1 = a.2 by simp [place]] at off
  simpa only [high,if_pos crit.1] using off

private theorem seek (h : Join L R w r c xs ys) (no : ¬Possible n L R w u v (r+1))
    (limit : R.moves.length + u ≤ w.length)
    (bound : ∀ A B : Word p, A ++ B = w → A.length = u → ∃ P, Avoids P B)
    (hu : xs.length ≤ u) (hv : ys.length ≤ v)
    (b : Fin n) (hb : b.val = r) (fix : ¬Visits xs b) : Fits n L R w u v := by
  induction ys generalizing c xs with
  | nil => simpa [Visits] using (h.seen b).resolve_left fix
  | cons a ys ih =>
    by_cases full : xs.length = u
    · obtain ⟨P,off⟩ := bound _ _ h.eq (by simpa using full)
      have ne := off.start ((h.seen b).resolve_left fix)
      exact h.finish hu hv (by omega) ne (locked b (by omega) _ _ h.left fix)
        (off.sub (high_sub ..))
    have room : R.moves.length ≤ ys.length := by
      have len := congrArg List.length h.eq
      simp only [List.length_append,List.length_reverse,length_word,List.length_cons] at len
      omega
    by_cases tail : Covers r ys
    · by_cases eq : a.1 = b
      · subst b; exact center h (by omega) hv no tail room hb fix
      · apply ih (h.slide tail room) (by simp; omega) (Nat.le_trans (by simp) hv)
        rw [visits_cons]
        exact fun moved => fix (moved.resolve_left eq)
    · exact lastLow h hu hv b hb fix tail

theorem high_empty (h : n ≤ r) (c : Board n p) (xs : List (Move n p)) :
    high r c xs = [] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih => simp only [high,if_pos (show a.1.val < r by omega),ih]

/-- Start with the whole path read backwards. The prescribed suffix
of that reading survives, with its actual disk labels and join board,
even if the central move is duplicated. -/
theorem fork_reserved (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    {c : Board n p} {ys : List (Move n p)}
    (ly : LegalPath c ys) (all : ∀ i, Visits ys i) (words : word c ys = (U++V).reverse)
    (away : Avoids P U) (mark : L.Marks c ys) (room : L.moves.length ≤ U.length) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length ∧ L.Marks f.u f.xs := by
  let R : EndBlock n p := ⟨c,[]⟩
  have seed : Possible n L R (U ++ V) (U ++ V).length V.length 0 := by
    refine ⟨_,ys,[],⟨ly,trivial,fun _ hi => by omega,fun _ hi => by omega,
      fun i => .inl (all i),?_,mark,⟨[],rfl,rfl⟩⟩,?_,Nat.zero_le _⟩
    · simp [words,word]
    · have len := congrArg List.length words
      rw [List.length_reverse,length_word] at len
      exact Nat.le_of_eq len
  obtain ⟨r,hr,⟨d,xs,zs,h,hu,hv⟩,maxr⟩ := maximal (Nat.zero_le n) seed
  by_cases lt : r < n
  · have no := maxr lt
    let b : Fin n := ⟨r,lt⟩
    by_cases moved : Visits xs b
    · have no' : ¬Possible n R L (U ++ V).reverse V.length (U ++ V).length (r+1) := by
        rintro ⟨e,as,bs,h',ha,hb⟩
        exact no ⟨e,bs,as,by simpa using h'.swap,hb,ha⟩
      have bound : ∀ A B : Word p, A ++ B = (U ++ V).reverse →
          A.length = V.length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [List.reverse_append] at he
        have equal : B = U.reverse := List.append_inj_right he (by simpa using len)
        exact ⟨P,fun e mem => away e (List.mem_reverse.mp (equal ▸ mem))⟩
      obtain ⟨f,small,_,_,kept⟩ := seek h.swap no'
        (by rw [List.length_reverse,List.length_append]; omega) bound hv hu b rfl
        (not_both h hu hv no b rfl moved)
      have result : ∃ g : Fork n (U ++ V).reverse.reverse,
          g.ys.length ≤ V.length ∧ L.Marks g.u g.xs := ⟨f.flip,small,kept⟩
      rw [List.reverse_reverse] at result
      exact result
    · have bound : ∀ A B : Word p, A ++ B = U ++ V →
          A.length = (U ++ V).length → ∃ Q, Avoids Q B := by
        intro A B he len
        rw [← he,List.length_append] at len
        have empty := List.eq_nil_of_length_eq_zero (show B.length = 0 by omega)
        exact ⟨P,by simp [empty,Avoids]⟩
      obtain ⟨f,_,small,kept,_⟩ := seek h no (by simp [R]) bound hu hv b rfl moved
      exact ⟨f,small,kept⟩
  · have ne : (⟨0,by omega⟩ : Fin p) ≠ ⟨1,by omega⟩ := by simp
    obtain ⟨f,_,small,kept,_⟩ := h.finish hu hv hr ne
      (by simp [high_empty (show n ≤ r by omega),Avoids])
      (by simp [high_empty (show n ≤ r by omega),Avoids])
    exact ⟨f,small,kept⟩

/-- If an initial segment avoids a peg, the cut can be taken so that
even the repeated central letter on the right belongs to the suffix. -/
theorem fork_after (hp : 2 ≤ p) {U V : Word p} {P : Fin p}
    (play : Plays n (U ++ V)) (away : Avoids P U) :
    ∃ f : Fork n (U ++ V), f.ys.length ≤ V.length := by
  obtain ⟨c,ms,leg,all,eq⟩ := play
  obtain ⟨ys,ly,_,words,seen⟩ := backwards c ms leg
  have mark : (EndBlock.mk (run (run c ms) ys) []).Marks (run c ms) ys :=
    ⟨ys,by simp,rfl⟩
  obtain ⟨f,small,_⟩ := fork_reserved hp ly (fun i => (seen i).mpr (all i))
    (by rw [words,eq]) away mark (Nat.zero_le _)
  exact ⟨f,small⟩

theorem fork (hp : 2 ≤ p) (c : Board n p) (ms : List (Move n p))
    (leg : LegalPath c ms) (all : ∀ i, Visits ms i) : Nonempty (Fork n (word c ms)) := by
  obtain ⟨f,_⟩ := fork_after (n := n) (P := ⟨0,by omega⟩)
    (U := []) (V := word c ms) hp ⟨c,ms,leg,all,rfl⟩ (by simp [Avoids])
  exact ⟨f⟩

end Hanoi.Replay
