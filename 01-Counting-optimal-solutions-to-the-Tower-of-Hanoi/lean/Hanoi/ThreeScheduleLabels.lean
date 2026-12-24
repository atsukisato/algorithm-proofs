module

/-! Index the periodic sequence of unused pegs in an optimal three-peg transfer. -/

@[expose] public section
namespace Hanoi

/-- On three pegs numbered by s, d and z, the peg omitted at move i.
The first move has index zero. -/
def threeUnused (b : Nat) (s d z : Nat) (i : Nat) : Nat :=
  if i%3 = 0 then (if b%2 = 0 then d else z)
  else if i%3 = 1 then (if b%2 = 0 then z else d)
  else s

end Hanoi
end
