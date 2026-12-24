module

public import HanoiIntervalChain

@[expose] public section

/-! Close the induction on a legal word by eliminating its smallest disk
or reducing the sum of powers of three of the local board sizes. -/
noncomputable section
open Classical
namespace Hanoi.Replay.AllPegWitness
open Essential Gates Prepared
variable {p t : Nat} {x y z : Fin p} {L R S D E : Mask p}
  {A B C W U V P Q X Y Z : Request p} {M : Mask p} {b u : Int}
variable {g h : Int} {a r : Nat}
variable {r₁ r₂ k k' : Nat} {c d e : Int}

theorem peel {n length : Nat} (emit : Emits (1+n) [] W length) :
    ∃ x y U, Walk x W U y ∧ U.length < W.length ∧ Emits n [] U U.length := by
  obtain ⟨c,zs,rd,all,_⟩ := emit
  rw [← stack_lower_upper (r:=1) (m:=n) c] at rd
  obtain ⟨xs,ys,U,l,r,⟨_,hit,hit'⟩,_⟩ := Gates.splitAt rd
  have seen : Visits xs 0 := (hit 0).mp (all _)
  obtain ⟨_,mem,_⟩ := seen
  have pos := List.length_pos_of_mem mem
  refine ⟨_,_,_,Walk.of_reads l,?_,_,ys,r,fun i => (hit' i).mp (all _),?_⟩
  · have := l.length; omega
  · simpa using r.length.symm

theorem zero_emits {length : Nat} (emit : Emits 0 [] W length) : W=[] := by
  obtain ⟨c,zs,rd,_,_⟩ := emit
  cases zs with
  | nil => cases rd; rfl
  | cons z zs => exact Fin.elim0 z.1

theorem Reduce.closed (cut : Reduce t blank blank W k c) :
    ∃ k' b, Chain t blank blank W k' b ∧ k' < k ∧ b ≤ c := by
  have emp : Side t (blank (p:=p)) blank [] 0 0 := .inr ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa using cut emp emp

theorem chain_bound (old : Old t p) (n : Nat) (k : Nat)
    (net : Chain t blank blank W k c) (emit : Emits n [] W W.length) :
    2*unitCredit t*n ≤ (W.length : Int)+c := by
  induction n generalizing W k c with
  | zero =>
    have e := zero_emits emit
    subst W
    have h := net.empty
    simpa using h
  | succ n lower =>
    induction k using Nat.strongRecOn generalizing W c with
    | ind k ih =>
      rw [Nat.add_comm n 1] at emit
      obtain ⟨x,y,U,walk,lt,tail⟩ := peel emit
      rcases net.step old walk with cut|⟨b,next,pay⟩
      · obtain ⟨k',b,next,less,le⟩ := cut.closed
        rw [Nat.add_comm 1 n] at emit
        have bound := ih k' less next emit
        omega
      · have paid := pay.active lt
        have empty (z : Fin p) : port t blank z = 0 := by
          unfold port
          exact ite_eq_right (fun h => h)
        simp only [empty] at paid
        have h := lower k next tail
        rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
        omega

theorem first_chain (old : Old t p) (x : Fin p) (W : Request p) :
    Chain t blank blank W (rankOf (whole (p:=p))) (cap (t+1) p) := by
  let S : Mask p := whole
  have f : Pin S blank [] := ⟨x,trivial,fun h => h,by simp [Free]⟩
  have introL (A : Request p) : Limit t blank A (low t S) :=
    limit_here old (x:=x) (S:=S) trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have bag : Bag t blank blank S W (low t S + low t S) := by
    refine ⟨fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ _ => trivial,
      Zone.start f f ⟨_,_,introL _,introL _,by omega⟩,?_⟩
    intro _
    have : 0 ≤ low t S := Int.ofNat_nonneg _
    omega
  have eq : costOf t S (low t S+low t S) = cap (t+1) p := by
    unfold costOf link
    rw [show num S = p from num_whole]
    omega
  rw [← eq]
  exact .single bag

/-- The general dyadic step. The only supporting lines used to split
or absorb intervals are those at the preceding exponent. -/
theorem upgrade : Upgrade := by
  intro t ih p n c xs leg all
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨W,rd⟩ := (no_requests c xs).mpr leg
    have len : W.length = xs.length := by simpa using rd.length
    have old : Old t p := fun a _ => ih a
    have paid := chain_bound old (n+1) _ (first_chain old (c 0) W)
      ⟨c,xs,rd,all,len.symm⟩
    rw [len] at paid
    rw [Nat.pow_succ,Nat.mul_comm _ 2]
    have eq : 2*unitCredit t*((n+1 : Nat) : Int) =
        ((2*2^t*(n+1) : Nat) : Int) := by simp [unitCredit]
    rw [eq] at paid
    omega


end Hanoi.Replay.AllPegWitness
end
