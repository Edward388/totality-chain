/-
  T330 piece 871. found/Pnp871 -- the next pc at each exit of the kind branch (route (a)-2, route
  R1: after the kind branch of Pnp859 each exit knows the kind, and the expected next pc is a fixed
  expression in the fields and the stored output: pc + 1 for a push, field 0 for a jmp, and the
  three-way choice of Pnp865 over fields 1, 2, 3 for a pop and over fields 2, 3, 4 for an rdx).

    * next_push, next_jmp, next_pop, next_rdx (each nextPc pc o (some ins) in that form).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp853
import found.Pnp865

namespace Found.Pnp871

open Found.Pnp774 (IIns)
open Found.Pnp786 (nextPc)
open Found.Pnp844 (flds)
open Found.Pnp849 (nthN)
open Found.Pnp853 (nextPc_sel pickPc selF)
open Found.Pnp865 (pick3)

theorem next_push (pc : Nat) (r : Nat) (b : Bool) (o : Option Bool) :
    nextPc pc o (some (.base (.push r b))) = pc + 1 := by
  rw [nextPc_sel]
  cases o with
  | none => rfl
  | some c => cases c <;> rfl

theorem next_jmp (pc : Nat) (l : Nat) (o : Option Bool) :
    nextPc pc o (some (.base (.jmp l))) = nthN (flds (.base (.jmp l))) 0 := by
  rw [nextPc_sel]
  cases o with
  | none => rfl
  | some c => cases c <;> rfl

theorem next_pop (pc : Nat) (r e z w : Nat) (o : Option Bool) :
    nextPc pc o (some (.base (.pop r e z w))) =
      pick3 (nthN (flds (.base (.pop r e z w))) 1) (nthN (flds (.base (.pop r e z w))) 2)
        (nthN (flds (.base (.pop r e z w))) 3) o := by
  rw [nextPc_sel]
  cases o with
  | none => rfl
  | some c => cases c <;> rfl

theorem next_rdx (pc : Nat) (k i e z w : Nat) (o : Option Bool) :
    nextPc pc o (some (.rdx k i e z w)) =
      pick3 (nthN (flds (.rdx k i e z w)) 2) (nthN (flds (.rdx k i e z w)) 3) (nthN (flds (.rdx k i e z w)) 4) o := by
  rw [nextPc_sel]
  cases o with
  | none => rfl
  | some c => cases c <;> rfl

end Found.Pnp871

#print axioms Found.Pnp871.next_push
#print axioms Found.Pnp871.next_jmp
#print axioms Found.Pnp871.next_pop
#print axioms Found.Pnp871.next_rdx
