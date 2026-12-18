/-
  T330 piece 1657. found/Pnp1657 -- the record checks pass when every record passes (route (a)-2,
  PNP_MAP note 91 progress 302, completeness step H5b-5): allA n (Pnp1431) is the conjunction of the
  record answers accR i for i < n, so it is true as soon as every record answer below n is true
  (allA_comp). The record answer itself is the window check wAccN and the read check okRC, so it is
  true when both are (accR_comp).

  allA_comp, accR_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1431

namespace Found.Pnp1657

set_option autoImplicit false

open Found.Pnp1430 (wAccN)
open Found.Pnp1431 (allA accR)
open Found.Pnp1359 (okRC)

theorem allA_comp (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool) :
    forall n, (forall i, i < n -> accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh i = true) ->
    allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n = true
  | 0, _ => rfl
  | n + 1, h => by
    show (allA xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n && accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n) = true
    rw [allA_comp xs k s W jv P C0 C1 Ps K0 P1 P2 Hh n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

theorem accR_comp (xs : List (List Bool)) (k s W : Nat) (jv : List Bool) (P : Nat) (C0 C1 Ps K0 P1 P2 Hh : Nat -> List Bool)
    (i : Nat) (hw : wAccN xs k s W jv (P + 8 * W * i) (K0 i) (P1 i) (P2 i) (C0 i) (C1 i) (Hh i) = true)
    (hr : okRC xs k W (C0 i) (C1 i) (Ps i) jv = true) :
    accR xs k s W jv P C0 C1 Ps K0 P1 P2 Hh i = true := by
  show (wAccN xs k s W jv (P + 8 * W * i) (K0 i) (P1 i) (P2 i) (C0 i) (C1 i) (Hh i) && okRC xs k W (C0 i) (C1 i) (Ps i) jv) = true
  rw [hw, hr]
  rfl

end Found.Pnp1657

#print axioms Found.Pnp1657.allA_comp
#print axioms Found.Pnp1657.accR_comp
