/-
  T330 piece 798. found/Pnp798 -- plain fragments inside indexed programs (route (a)-2, route R1:
  reusing every plain register-machine fragment, such as INC of Pnp779, in indexed programs).

  baseOf q is the plain program with every read replaced by a jump to itself (never taken in the
  cases used). If along n steps of the plain run of baseOf q every pc reached holds a plain
  instruction of q (OnBase), the indexed run of q is the plain run of baseOf q (irun_baseOf).
  So a plain fragment lemma stated with Runs (Pnp21) transfers to the indexed program whenever the
  fragment's instructions sit in q as base instructions.
    * baseI, baseOf, IsBase, OnBase; nthI_baseOf, istep_on_base, irun_baseOf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp774

namespace Found.Pnp798

open Found.Pnp20 (Ins Cfg exec nthI step run)
open Found.Pnp774 (IIns inthI iexec istep irun)

def baseI (n : Nat) : IIns -> Ins
  | .base ins => ins
  | .rdx _ _ _ _ _ => .jmp n

def baseOfAux : Nat -> List IIns -> List Ins
  | _, [] => []
  | n, i :: q => baseI n i :: baseOfAux (n + 1) q

def baseOf (q : List IIns) : List Ins := baseOfAux 0 q

theorem nthI_aux : forall (q : List IIns) (n m : Nat),
    nthI (baseOfAux n q) m = match inthI q m with
      | none => none
      | some i => some (baseI (n + m) i)
  | [], _, _ => rfl
  | _ :: _, n, 0 => rfl
  | _ :: q, n, m + 1 => by
    show nthI (baseOfAux (n + 1) q) m = _
    rw [nthI_aux q (n + 1) m, Nat.add_right_comm]
    rfl

theorem nthI_baseOf (q : List IIns) (m : Nat) :
    nthI (baseOf q) m = match inthI q m with
      | none => none
      | some i => some (baseI m i) := by
  rw [baseOf, nthI_aux, Nat.zero_add]

/-- The pc holds a plain instruction (or is outside the program). -/
def IsBase (q : List IIns) (pc : Nat) : Prop :=
  forall k i e z o, inthI q pc = some (.rdx k i e z o) -> False

def OnBase (q : List IIns) (n : Nat) (c : Cfg) : Prop :=
  forall m, m < n -> IsBase q (run (baseOf q) m c).pc

theorem istep_on_base (xs : List (List Bool)) (q : List IIns) (c : Cfg) (h : IsBase q c.pc) :
    istep xs q c = step (baseOf q) c := by
  show iexec xs c (inthI q c.pc) = exec c (nthI (baseOf q) c.pc)
  rw [nthI_baseOf]
  cases e : inthI q c.pc with
  | none => rfl
  | some i =>
    cases i with
    | base ins => rfl
    | rdx k i' e' z o => exact False.elim (h k i' e' z o e)

theorem irun_baseOf (xs : List (List Bool)) (q : List IIns) :
    forall (n : Nat) (c : Cfg), OnBase q n c -> irun xs q n c = run (baseOf q) n c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    show irun xs q n (istep xs q c) = run (baseOf q) n (step (baseOf q) c)
    rw [istep_on_base xs q c (h 0 (Nat.succ_pos n))]
    exact irun_baseOf xs q n _ (fun m hm => h (m + 1) (Nat.succ_lt_succ hm))

end Found.Pnp798

#print axioms Found.Pnp798.nthI_aux
#print axioms Found.Pnp798.nthI_baseOf
#print axioms Found.Pnp798.istep_on_base
#print axioms Found.Pnp798.irun_baseOf
