/-
  T330 piece 1898. found/Pnp1898 -- the honest witness string as a placed bit function (route (a)-2,
  PNP_MAP note 91 progress 561, completeness step H9d1e25-9n): the cone step (cone_stepX, Pnp1895)
  asks that string k of the witness list hold, at every position p < N, the bit of the placed
  function (putAll of the cells over the item fields). The list fnL f n of the first n bits of a bit
  function f reads f p at every p < n (bit_fnL), and replacing string kz of a list with at least kz + 1
  strings by it makes string kz read f there (strAt_setS_eq, str_place). The witness-free list of the
  replaced list is that of the original one (setS_setS, Pnp1865), so the run facts on the witness-free
  list are unchanged (rdk_place).

  fnL, bit_fnL, strAt_setS_eq, str_place, rdk_place.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1865

namespace Found.Pnp1898

set_option autoImplicit false

open Found.Pnp774 (IIns strAt bitAt inthI)
open Found.Pnp1865 (setS)

/-- The first n bits of a bit function. -/
def fnL (f : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | n + 1 => f 0 :: fnL (fun i => f (i + 1)) n

theorem bit_fnL : forall (n : Nat) (f : Nat -> Bool) (p : Nat), p < n -> bitAt (fnL f n) p = some (f p)
  | 0, _, p, h => absurd h (Nat.not_lt_zero p)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, p + 1, h => bit_fnL n (fun i => f (i + 1)) p (Nat.lt_of_succ_lt_succ h)

theorem strAt_setS_eq : forall (xs : List (List Bool)) (kz : Nat) (v : List Bool), kz < xs.length ->
    forall p, strAt (setS xs kz v) kz p = bitAt v p
  | [], kz, _, h, _ => absurd h (Nat.not_lt_zero kz)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, kz + 1, v, h, p => strAt_setS_eq xs kz v (Nat.lt_of_succ_lt_succ h) p

theorem str_place (xs : List (List Bool)) (kz N : Nat) (f : Nat -> Bool) (h : kz < xs.length) :
    forall p, p < N -> strAt (setS xs kz (fnL f N)) kz p = some (f p) :=
  fun p hp => (strAt_setS_eq xs kz (fnL f N) h p).trans (bit_fnL N f p hp)

theorem rdk_place (Pg : List IIns) (xs : List (List Bool)) (kz : Nat) (v : List Bool)
    (hP : forall n k i e z o, inthI Pg n = some (IIns.rdx k i e z o) -> Not (k = kz)) :
    Found.Pnp1860.RdK Pg (setS xs kz v) (setS xs kz []) := by
  have e := Found.Pnp1865.rdk_setS Pg (setS xs kz v) kz hP
  rw [Found.Pnp1865.setS_setS] at e
  exact e

end Found.Pnp1898

#print axioms Found.Pnp1898.fnL
#print axioms Found.Pnp1898.bit_fnL
#print axioms Found.Pnp1898.strAt_setS_eq
#print axioms Found.Pnp1898.str_place
#print axioms Found.Pnp1898.rdk_place
