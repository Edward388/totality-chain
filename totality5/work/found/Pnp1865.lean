/-
  T330 piece 1865. found/Pnp1865 -- the witness-free input list (route (a)-2, PNP_MAP note 91 progress
  524, completeness step H9d1e25-8e): setS xs kz v replaces string kz of the input list by v (and leaves
  a too short list alone). It changes no other string (strAt_setS). So when no read instruction of the
  simulated program Pg names the witness string kz, the input list with the witness string emptied
  agrees with the input list on every string Pg reads (rdk_setS), which is the hypothesis hrk of
  honI_coneA (Pnp1864): the semantics on xs0 := setS xs kz [] is the semantics on xs, and xs0 does not
  depend on the witness string.

  setS; strAt_setS, setS_setS, rdk_of, rdk_setS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1860

namespace Found.Pnp1865

set_option autoImplicit false

open Found.Pnp774 (strAt IIns inthI)

/-- Replace string kz of the list by v. -/
def setS : List (List Bool) -> Nat -> List Bool -> List (List Bool)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, kz + 1, v => x :: setS xs kz v

theorem strAt_setS : forall (xs : List (List Bool)) (kz k : Nat) (v : List Bool), Not (k = kz) ->
    forall j, strAt (setS xs kz v) k j = strAt xs k j
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h, _ => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: xs, kz + 1, k + 1, v, h, j => strAt_setS xs kz k v (fun e => h (congrArg (fun n => n + 1) e)) j

/-- The witness-free list depends on the witness string only through setS: two lists that differ only
  in string kz give the same list. -/
theorem setS_setS : forall (xs : List (List Bool)) (kz : Nat) (v w : List Bool),
    setS (setS xs kz w) kz v = setS xs kz v
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | x :: xs, kz + 1, v, w => congrArg (fun t => x :: t) (setS_setS xs kz v w)

theorem rdk_of (Pg : List IIns) (xs xs0 : List (List Bool)) (kz : Nat)
    (hx : forall k, Not (k = kz) -> forall j, strAt xs k j = strAt xs0 k j)
    (hP : forall n k i e z o, inthI Pg n = some (IIns.rdx k i e z o) -> Not (k = kz)) :
    Found.Pnp1860.RdK Pg xs xs0 :=
  fun n k i e z o h j => hx k (hP n k i e z o h) j

theorem rdk_setS (Pg : List IIns) (xs : List (List Bool)) (kz : Nat)
    (hP : forall n k i e z o, inthI Pg n = some (IIns.rdx k i e z o) -> Not (k = kz)) :
    Found.Pnp1860.RdK Pg xs (setS xs kz []) :=
  rdk_of Pg xs (setS xs kz []) kz (fun k hk j => (strAt_setS xs kz k [] hk j).symm) hP

end Found.Pnp1865

#print axioms Found.Pnp1865.strAt_setS
#print axioms Found.Pnp1865.setS_setS
#print axioms Found.Pnp1865.rdk_of
#print axioms Found.Pnp1865.rdk_setS
