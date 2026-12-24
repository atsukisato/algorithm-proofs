module
public import Hanoi.StructureExtraction

/-! Choose the first configuration minimizing the size of the outside
band. On one side of this minimum there is an empty pair of pegs for
the ranks below b. Only the interval between these two cuts needs
to pay for a simultaneous projection onto the smaller disks. -/

@[expose] public section
namespace Hanoi.Structure

variable {q n j k t R R₀ U H L l A Z : Nat} {Y : Fin (q+2)} {b : Fin n}
    {c d : Board n (q+2)} {ms : List (Move n (q+2))}

private theorem supply_after {m : Move n (q+2)} (legal : Legal c m)
    (pos : 1 ≤ (band Y b R c).length) : Supply Y b R R₀ U 1 (place c m.1 m.2) := by
  intro held _
  obtain ⟨i,hi,e⟩ := held
  let a : Fin (band Y b R c).length := ⟨0,pos⟩
  let v := (band Y b R c).get a
  have hv : R ≤ v.val ∧ v ≤ b ∧ c v ≠ Y := mem_band.mp (List.get_mem _ a)
  have hit : v ∈ band Y b R (place c m.1 m.2) := by
    refine mem_band.mpr ⟨hv.1,hv.2.1,?_⟩
    by_cases eq : v = m.1
    · have lt : i < m.1 := by omega
      have stay : c i = Y := by simpa [place,Fin.ne_of_lt lt] using e
      simp only [place,eq,ite_true]
      exact fun h => (legal.2 i lt).2 (stay.trans h.symm)
    · simpa [place,eq] using hv.2.2
  exact List.length_pos_of_mem hit

private theorem first_min (Y : Fin (q+2)) (b : Fin n) (R R₀ U : Nat)
    (legal : LegalPath c ms) (start : Supply Y b R R₀ U 1 c) :
    ∃ xs ys t, ms = xs ++ ys ∧ (band Y b R (run c xs)).length = t ∧
      Throughout (fun z => t ≤ (band Y b R z).length) c ms ∧
      Throughout (Supply Y b R R₀ U (max 1 t)) c xs := by
  induction ms generalizing c with
  | nil =>
    refine ⟨[],[],_,rfl,rfl,Nat.le_refl _,?_⟩
    exact fun h f => Nat.max_le.mpr ⟨start h f,Nat.le_refl _⟩
  | cons m ms ih =>
    by_cases none : (band Y b R c).length = 0
    · refine ⟨[],m::ms,0,rfl,none,throughout_of_prefixes _ _ (fun _ _ _ => Nat.zero_le _),?_⟩
      exact start
    obtain ⟨xs,ys,t,eq,count,lower,pre⟩ := ih legal.2 (supply_after legal.1 (by omega))
    by_cases here : (band Y b R c).length ≤ t
    · refine ⟨[],m::ms,_,rfl,rfl,⟨Nat.le_refl _,lower.mono (fun _ h => Nat.le_trans here h)⟩,?_⟩
      exact fun h f => Nat.max_le.mpr ⟨start h f,Nat.le_refl _⟩
    · exact ⟨m::xs,ys,t,by rw [eq]; rfl,count,⟨by omega,lower⟩,⟨fun _ _ => by omega,pre⟩⟩

/-- The two subdivision scales, the maximum number J of extra disks,
and a common bound C on the cost of the interval repairs. -/
structure Schedule (q n b k T R R₀ U J L l C : Nat) : Prop where
  range : R ≤ b
  order : R₀ ≤ R
  positive : 1 ≤ J
  room : J ≤ b
  long : 0 < L
  short : 0 < l
  coarse : 4 * L < frameStewart (q+1) R
  fine : 4 * l < frameStewart (q+1) R₀
  small : 4 * l < frameStewart q U
  fees : intervalCost q J R₀ U (T / L + 1) ((T / L + 1) * (L / l + 1)) ≤ C
  surplus : 2 * (gatherCost (q+1) R + 3*C + 2) < 2^k
  large : T + 2*C + 1 < frameStewart q (n-b+J)

variable {T J C : Nat}

private theorem Schedule.joint (s : Schedule (q+1) n b.val k T R R₀ U J L l C)
    (hq : 3 ≤ q+1) (hj : j ≤ J) (size : ms.length ≤ T)
    (leg : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (supply : Throughout (Supply Y b R R₀ U j) c ms) :
    Joint Y b j c (run c ms) (ms.length + C) := by
  have le : ms.length / L ≤ T / L := Nat.div_le_div_right size
  have cut := (partition (Y := Y) hq leg (Nat.le_succ_of_le s.range) s.order
    s.long s.short s.coarse s.fine s.small).weaken (Nat.succ_le_succ le)
    (Nat.mul_le_mul_right (L/l+1) (Nat.succ_le_succ le))
  obtain ⟨x,y,r,o,h⟩ := cut.joint hq hj s.order s.range leg off supply
  exact ⟨x,y,r,o,Nat.le_trans h (Nat.add_le_add_left s.fees _)⟩

private theorem Schedule.outer (s : Schedule (q+1) n b.val k T R R₀ U J L l C)
    (hq : 3 ≤ q+1) (hj : j ≤ J) (size : ms.length ≤ T)
    (leg : LegalPath c ms) (off : Throughout (LargerAvoid b Y) c ms)
    (supply : Throughout (Supply Y b R R₀ U j) c ms) :
    Outer Y b j c (run c ms) (ms.length + C) := by
  obtain ⟨x,y,_,o,h⟩ := s.joint hq hj size leg off supply
  exact o.weaken (by omega)

private theorem Schedule.capacity {S D : Fin (q+2)}
    (s : Schedule (q+1) n b.val k T R R₀ U J L l C) (hq : 3 ≤ q+1)
    (win : Window b S D Y c ms) (cost : 2 * ms.length ≤ T)
    (lower : Throughout (fun z => t ≤ (band Y b R z).length) c ms) : t < J := by
  apply Nat.lt_of_not_ge
  intro tooMany
  have all := lower.mono (B := Supply Y b R R₀ U J)
    (fun _ h _ _ => Nat.le_trans tooMany h)
  have full := s.outer hq (Nat.le_refl _) (by omega) win.legal win.off all
  have bound := Clears.bound hq (Outer.clears hq win.sd win.sy win.dy win.stack
    win.finish win.off.finish full)
  rw [show n-(b.val+1)+J+1 = n-b.val+J by omega] at bound
  have := s.large
  omega

private theorem Schedule.pair {S D X : Fin (q+2)} {a z : Board n (q+2)} {x y : Nat}
    (s : Schedule (q+1) n b.val k T R R₀ U J L l C) (hq : 3 ≤ q+1)
    (win : Window b S D Y c ms) (room : t ≤ J) (yx : Y ≠ X)
    (ev : ∀ i, i < b → a i ≠ Y ∧ a i ≠ X) (few : (band Y b R z).length ≤ t)
    (reach : Reach (belowBoard b a) (belowBoard b z) x)
    (outer : Outer Y b (max 1 t) c (run c ms) y) (fee : x+y ≤ ms.length + 3*C + 2) :
    Paired (q+1) n b.val k ms.length := by
  have lo := inner_clears (by omega : 3 ≤ q+2) yx b a z ev few reach
  have hi := Outer.clears hq win.sd win.sy win.dy win.stack win.finish win.off.finish outer
  have small := s.surplus
  rw [show q+1+1 = q+2 by rfl] at small
  exact ⟨t,_,_,Nat.le_trans room s.room,lo,hi,by omega⟩

/-- The first minimum either follows the first arrival of b (including
the one-extra-disk case) or precedes an arrival of b. In each case one
simultaneous projection suffices between the two cuts. -/
theorem Schedule.paired {S D : Fin (q+2)}
    (s : Schedule (q+1) n b.val k T R R₀ U J L l C) (hq : 3 ≤ q+1)
    (win : Window b S D Y c ms) (cost : 2 * ms.length ≤ T) :
    Paired (q+1) n b.val k ms.length := by
  have first : Supply Y b R R₀ U 1 c := by
    rintro ⟨i,hi,e⟩ _
    have ne : c b ≠ Y := by
      intro eq
      obtain ⟨_,_,clear⟩ := win.initial eq
      exact (clear i (Nat.lt_of_lt_of_le hi s.range)).1 e
    exact List.length_pos_of_mem (mem_band.mpr ⟨s.range,Fin.le_refl b,ne⟩)
  obtain ⟨xs,ys,t,eq,few,lower,pre⟩ := first_min Y b R R₀ U win.legal first
  have room := s.capacity hq win cost lower
  have hj : max 1 t ≤ J := Nat.max_le.mpr ⟨s.positive,Nat.le_of_lt room⟩
  subst ms
  have leg := (legalPath_append ..).mp win.legal
  have off := (throughout_split ..).mp win.off
  have rest := (throughout_split ..).mp lower
  have post : Throughout (Supply Y b R R₀ U t) (run c xs) ys :=
    rest.2.mono (fun _ h _ _ => h)
  rw [List.length_append] at cost
  by_cases hit : run c xs b = Y
  · have tail : Outer Y b (max 1 t) (run c xs) (run (run c xs) ys) (ys.length + C + 2) := by
      by_cases zero : t = 0
      · rw [zero,show max 1 0 = 1 by decide]
        exact (follow_tail leg.2 off.2 (throughout_suffix _ _ _ _ win.outside)).weaken (by omega)
      · rw [Nat.max_eq_right (by omega : 1 ≤ t)]
        exact (s.outer hq (Nat.le_of_lt room) (by omega) leg.2 off.2 post).weaken (by omega)
    obtain ⟨us,vs,X,split,yx,ev⟩ := arrival leg.1 hit win.initial
    subst xs
    obtain ⟨l₁,l₂⟩ := (legalPath_append ..).mp leg.1
    obtain ⟨o₁,o₂⟩ := (throughout_split ..).mp off.1
    rw [throughout_split] at pre
    rw [List.length_append] at cost
    have init := s.outer hq hj (by omega) l₁ o₁ pre.1
    obtain ⟨x,y,r,o,h⟩ := s.joint hq hj (by omega) l₂ o₂ pre.2
    rw [run_append] at few tail
    have full := (init.trans o).trans tail
    rw [← run_append, ← run_append, ← List.append_assoc] at full
    exact s.pair hq win (Nat.le_of_lt room) yx ev (Nat.le_of_eq few) r full
      (by simp only [List.length_append]; omega)
  · have pos : 1 ≤ t := by
      rw [← few]
      exact List.length_pos_of_mem (mem_band.mpr ⟨s.range,Fin.le_refl b,hit⟩)
    rw [← Nat.max_eq_right pos] at post
    have init := s.outer hq hj (by omega) leg.1 off.1 pre
    have endY := win.landed
    rw [run_append] at endY
    obtain ⟨us,vs,X,split,yx,ev⟩ := arrival leg.2 endY (fun h => False.elim (hit h))
    subst ys
    obtain ⟨l₁,l₂⟩ := (legalPath_append ..).mp leg.2
    obtain ⟨o₁,o₂⟩ := (throughout_split ..).mp off.2
    rw [throughout_split] at post
    rw [List.length_append] at cost
    obtain ⟨x,y,r,o,h⟩ := s.joint hq hj (by omega) l₁ o₁ post.1
    have tail := s.outer hq hj (by omega) l₂ o₂ post.2
    have full := (init.trans o).trans tail
    rw [← run_append, ← run_append] at full
    exact s.pair hq win (Nat.le_of_lt room) yx ev (Nat.le_of_eq few) r.back full
      (by simp only [List.length_append]; omega)

end Hanoi.Structure
end
