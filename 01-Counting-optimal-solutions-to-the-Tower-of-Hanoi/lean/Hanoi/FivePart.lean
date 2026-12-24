module
public import Hanoi.CyclicCuts

/-! Evaluate the two parking pegs and the possible cuts for one split. -/
@[expose] public section
namespace Hanoi

private def afterParity (v : Five) (b : Nat) : Five :=
  if b%2 = 0 then v else ⟨v.p,v.t,v.x,v.z,v.y⟩

private theorem half_nil {m b s d y z : Nat} {v : Five}
    (ok : Good m v) (q : Quad s d y z) (h : markCap m ≤ 2^(b-1)-1) :
    halfCount m b s d y z [] = v.t := by
  unfold halfCount insertionWord
  split
  · exact (ok.2 s y d z (by unfold Quad at *; omega) _ h).1
  · exact (ok.2 s y z d (by unfold Quad at *; omega) _ h).1

private theorem half_cycle {m b s d y z i j l u : Nat} {v : Five}
    (ok : Good m v) (q : Quad s d y z) (h : markCap m ≤ 2^(b-1)-1)
    (q' : Quad s i j l) (hu : markCap m ≤ u) :
    halfCount m b s d y z (cyc s i j l u).reverse =
      (afterParity v b).entry y d i := by
  unfold halfCount insertionWord afterParity
  split
  · exact (ok.2 s y d z (by unfold Quad at *; omega) _ h).2 i j l q' u hu
  · rw [(ok.2 s y z d (by unfold Quad at *; omega) _ h).2 i j l q' u hu]
    obtain ⟨_,hi,_,_,si,_⟩ := q'
    obtain ⟨hs,hd,hy,hz,sd,sy,sz,dy,dz,yz⟩ := q
    have choose : i = y ∨ i = z ∨ i = d := by omega
    rcases choose with rfl | rfl | rfl <;> simp [Five.entry, dy, dz, Ne.symm dz, Ne.symm yz]

theorem part_empty {n b s d a e : Nat} {v : Five}
    (ok : Good (n-b) v) (q : Quad s d a e) (h : markCap (n-b) ≤ 2^(b-1)-1) :
    two n b s d a e [] = (v.part b).p := by
  simp only [two, joint, splitsOf, total_cons, total_nil, List.all_nil, ↓reduceIte,
    List.reverse_nil, Nat.add_zero]
  rw [half_nil ok q h, half_nil ok (show Quad d s a e by unfold Quad at *; omega) h,
    half_nil ok (show Quad s d e a by unfold Quad at *; omega) h,
    half_nil ok (show Quad d s e a by unfold Quad at *; omega) h]
  simp [Five.part, Nat.pow_two, Nat.two_mul]

theorem part_right {n b s d a e r : Nat} {v : Five}
    (ok : Good (n-b) v) (q : Quad s d a e) (h : markCap (n-b) ≤ 2^(b-1)-1)
    (hr : markCap (n-b) ≤ r) :
    two n b s d a e (cyc d a e s r) = (v.part b).t := by
  have pos : 0 < r := Nat.lt_of_lt_of_le (Nat.succ_pos _) hr
  have R : Quad d a e s := by unfold Quad at *; omega
  rw [two, joint_dest q _ _ _ pos, joint_dest q _ _ _ pos,
    half_nil ok q h, half_nil ok (show Quad s d e a by unfold Quad at *; omega) h,
    half_cycle ok (show Quad d s a e by unfold Quad at *; omega) h R hr,
    half_cycle ok (show Quad d s e a by unfold Quad at *; omega) h R hr]
  have ae : a ≠ e := by unfold Quad at *; omega
  have as' : a ≠ s := by unfold Quad at *; omega
  simp [Five.entry, ae, as', Five.part, afterParity, Nat.mul_add]
  split <;> rfl

private theorem products {s d a e i j l : Nat} (v : Five)
    (q : Quad s d a e) (q' : Quad s i j l) :
    (v.entry a d i * v.entry a s a +
       (if i = d then v.entry a d j * v.entry a s s else 0)) +
    (v.entry e d i * v.entry e s a +
       (if i = d then v.entry e d j * v.entry e s s else 0)) =
    (if i = d then 2*v.y*(v.x+v.z) else if i = a then v.x^2+v.z^2 else 2*v.x*v.z) := by
  have options : (i = d ∧ (j = a ∨ j = e)) ∨ i = a ∨ i = e := by
    unfold Quad at *
    omega
  obtain ⟨_,_,_,_,sd,sa,se,da,de,ae⟩ := q
  rcases options with ⟨rfl,rfl | rfl⟩ | rfl | rfl <;>
    simp only [Five.entry, da, de, ae, Ne.symm da, Ne.symm de, Ne.symm ae,
      sa, se, Ne.symm sa, ↓reduceIte] <;> grind

theorem part_both {n b s d a e i j l u r : Nat} {v : Five}
    (ok : Good (n-b) v) (q : Quad s d a e) (h : markCap (n-b) ≤ 2^(b-1)-1)
    (q' : Quad s i j l) (hr : markCap (n-b) ≤ r) (hu : markCap (n-b) < u) :
    two n b s d a e ((cyc s i j l u).reverse ++ cyc d a e s r) =
      (v.part b).entry d a i := by
  have pos : 0 < r := Nat.lt_of_lt_of_le (Nat.succ_pos _) hr
  have len : 2 ≤ u := Nat.le_trans (Nat.succ_le_succ (Nat.succ_pos _)) hu
  have R : Quad d a e s := by unfold Quad at *; omega
  have R' : Quad d s a e := by unfold Quad at *; omega
  have L' : Quad s j l i := by unfold Quad at *; omega
  have len' : markCap (n-b) ≤ u-1 := by omega
  have q₂ : Quad s d e a := by unfold Quad at *; omega
  have r₂ : Quad d s e a := by unfold Quad at *; omega
  rw [two, joint_cycles q q' _ _ _ _ pos len, joint_cycles q q' _ _ _ _ pos len,
    half_cycle ok q h q' (Nat.le_of_lt hu), half_cycle ok R' h R hr,
    half_cycle ok q h L' len', half_cycle ok R' h R' (Nat.le_succ_of_le hr),
    half_cycle ok q₂ h q' (Nat.le_of_lt hu), half_cycle ok r₂ h R hr,
    half_cycle ok q₂ h L' len', half_cycle ok r₂ h R' (Nat.le_succ_of_le hr),
    products _ q q']
  by_cases parity : b%2 = 0 <;> simp [afterParity, Five.entry, Five.part, parity]

end Hanoi
end
