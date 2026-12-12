/-
  T330 piece 860. found/Pnp860 -- increment and decrement on an input block (route (a)-3: the
  index of a tableau check is a block of t bits and a block of j bits; the neighbours t + 1 and
  j - 1, j + 1 are computed on each block in place).

  shV o moves input i to input o + i (wires unchanged). The formulas renF (shV o) (incF i) and
  renF (shV o) (decF i) compute bit i of the increment and of the decrement of the block of inputs
  starting at o (ev_incB_at, ev_decB_at), with the same gate counts. The value of a block, valB
  (blk x o) n, is the number written in inputs o, ..., o + n - 1.
    * shV, blk; ev_shift, ev_incB_at, ev_decB_at, ev_zero_at, gates_shift.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp857
import found.Pnp842

namespace Found.Pnp860

open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (rdV)
open Found.Pnp830 (renF ev_renF ev_congr)
open Found.Pnp842 (gates_renF)
open Found.Pnp854 (incF incB ev_incF)
open Found.Pnp857 (decF decB zeroF allOff ev_decF ev_zeroF)

def shV (o : Nat) : Sum Nat Nat -> Sum Nat Nat
  | .inl i => .inl (o + i)
  | .inr w => .inr w

/-- The block of inputs starting at o. -/
def blk (x : Nat -> Bool) (o : Nat) : Nat -> Bool := fun i => x (o + i)

theorem ev_shift (x : Nat -> Bool) (vs : List Bool) (o : Nat) (f : FmV (Sum Nat Nat)) :
    evV (rdV x vs) (renF (shV o) f) = evV (rdV (blk x o) vs) f := by
  rw [ev_renF]
  refine ev_congr _ _ (fun v => ?_) f
  cases v with
  | inl i => rfl
  | inr w => rfl

theorem ev_incB_at (x : Nat -> Bool) (vs : List Bool) (o i : Nat) :
    evV (rdV x vs) (renF (shV o) (incF i)) = incB (blk x o) i := by
  rw [ev_shift, ev_incF]

theorem ev_decB_at (x : Nat -> Bool) (vs : List Bool) (o i : Nat) :
    evV (rdV x vs) (renF (shV o) (decF i)) = decB (blk x o) i := by
  rw [ev_shift, ev_decF]

theorem ev_zero_at (x : Nat -> Bool) (vs : List Bool) (o n : Nat) :
    evV (rdV x vs) (renF (shV o) (zeroF n)) = allOff (blk x o) n := by
  rw [ev_shift, ev_zeroF]

theorem gates_shift (o : Nat) (f : FmV (Sum Nat Nat)) : gatesV (renF (shV o) f) = gatesV f :=
  gates_renF _ f

end Found.Pnp860

#print axioms Found.Pnp860.ev_shift
#print axioms Found.Pnp860.ev_incB_at
#print axioms Found.Pnp860.ev_decB_at
#print axioms Found.Pnp860.ev_zero_at
#print axioms Found.Pnp860.gates_shift
