/-
  T330 piece 853. found/Pnp853 -- the next pc as a choice of field (route (a)-2, route R1: the
  local pc check compares the pc of the next record with one field of the fetched instruction,
  chosen by its tag and the output bits of the record, or with pc + 1 for a push).

  selF ins o is the index of the field holding the next pc (none for a push). For every
  instruction and output, nextPc pc o (some ins) is that field of flds ins, or pc + 1 when selF
  gives none (nextPc_sel). The register read by the instruction is also a field: regOf (some ins)
  is field 0 of a pop and field 1 of an rdx (regOf_sel).
    * selF, pickPc, selR; nextPc_sel, regOf_sel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp849
import found.Pnp786
import found.Pnp790
import found.Pnp844

namespace Found.Pnp853

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns)
open Found.Pnp786 (nextPc)
open Found.Pnp790 (regOf)
open Found.Pnp844 (flds)
open Found.Pnp849 (nthN)

/-- The field index of the next pc (none: pc + 1). -/
def selF : IIns -> Option Bool -> Option Nat
  | .base (.push _ _), _ => none
  | .base (.pop _ _ _ _), none => some 1
  | .base (.pop _ _ _ _), some false => some 2
  | .base (.pop _ _ _ _), some true => some 3
  | .base (.jmp _), _ => some 0
  | .rdx _ _ _ _ _, none => some 2
  | .rdx _ _ _ _ _, some false => some 3
  | .rdx _ _ _ _ _, some true => some 4

def pickPc (pc : Nat) (ins : IIns) : Option Nat -> Nat
  | none => pc + 1
  | some m => nthN (flds ins) m

theorem nextPc_sel (pc : Nat) : forall (ins : IIns) (o : Option Bool), nextPc pc o (some ins) = pickPc pc ins (selF ins o)
  | .base (.push _ _), none => rfl
  | .base (.push _ _), some false => rfl
  | .base (.push _ _), some true => rfl
  | .base (.pop _ _ _ _), none => rfl
  | .base (.pop _ _ _ _), some false => rfl
  | .base (.pop _ _ _ _), some true => rfl
  | .base (.jmp _), none => rfl
  | .base (.jmp _), some false => rfl
  | .base (.jmp _), some true => rfl
  | .rdx _ _ _ _ _, none => rfl
  | .rdx _ _ _ _ _, some false => rfl
  | .rdx _ _ _ _ _, some true => rfl

/-- The field index of the register read (none: no register is read). -/
def selR : IIns -> Option Nat
  | .base (.push _ _) => none
  | .base (.pop _ _ _ _) => some 0
  | .base (.jmp _) => none
  | .rdx _ _ _ _ _ => some 1

theorem regOf_sel : forall ins : IIns, regOf (some ins) =
    (match selR ins with
     | none => none
     | some m => some (nthN (flds ins) m))
  | .base (.push _ _) => rfl
  | .base (.pop _ _ _ _) => rfl
  | .base (.jmp _) => rfl
  | .rdx _ _ _ _ _ => rfl

end Found.Pnp853

#print axioms Found.Pnp853.nextPc_sel
#print axioms Found.Pnp853.regOf_sel
