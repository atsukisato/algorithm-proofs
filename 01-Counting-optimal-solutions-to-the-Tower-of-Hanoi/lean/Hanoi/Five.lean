module
public import Hanoi.MarkRec

/-! Auxiliary counts in the four-peg recurrence. -/
@[expose] public section
namespace Hanoi

structure Five where
  p : Nat
  t : Nat
  x : Nat
  y : Nat
  z : Nat

def Five.plus (u v : Five) : Five :=
  ⟨u.p+v.p, u.t+v.t, u.x+v.x, u.y+v.y, u.z+v.z⟩

def Five.part (v : Five) (b : Nat) : Five :=
  let y := if b%2 = 0 then v.y else v.z
  let z := if b%2 = 0 then v.z else v.y
  ⟨2*v.t^2, v.t*(v.x+z), 2*y*(v.x+z), v.x^2+z^2, 2*v.x*z⟩

/-- Only the four rows at sizes six through nine enter the recurrence. -/
def seed (n : Nat) : Five :=
  match n with
  | 6 => ⟨18,33,88,61,60⟩
  | 7 => ⟨2468,6085,18784,16529,13500⟩
  | 8 => ⟨11698,27776,93240,71116,60792⟩
  | 9 => ⟨11426,26405,93720,65265,56792⟩
  | _ => ⟨0,0,0,0,0⟩

def Quad (s d a b : Nat) : Prop :=
  s < 4 ∧ d < 4 ∧ a < 4 ∧ b < 4 ∧
  s ≠ d ∧ s ≠ a ∧ s ≠ b ∧ d ≠ a ∧ d ≠ b ∧ a ≠ b

def Five.entry (v : Five) (d a i : Nat) : Nat :=
  if i = d then v.x else if i = a then v.y else v.z

/-- The entries are invariant under lengthening the cycles at the outer ends. -/
def Good (n : Nat) (v : Five) : Prop :=
  P 4 n = v.p ∧
  ∀ s d a b, Quad s d a b → ∀ r, markCap n ≤ r →
    observed n s d (cyc d a b s r) = v.t ∧
    ∀ i j l, Quad s i j l → ∀ u, markCap n ≤ u →
      observed n s d ((cyc s i j l u).reverse ++ cyc d a b s r) = v.entry d a i

end Hanoi
end
