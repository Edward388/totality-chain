/-
  T330 piece 2101. found/Pnp2101 -- the universal last-toucher branch as one Bool function (route (a)-2,
  concrete checker H10 step (v), part (E2c-0) of PNP_MAP note 91 progress 727): lckZ xs k psK Wps s W K r
  e j w' reads the claim (fl, u) of register r, segment e at block j + 1 from the copied y (Cof, Pnp1471)
  and evaluates LCkB (Pnp2098) on the comparison of high fields hiR (Pnp2100). lckZ_sound: when it is
  true the last-toucher check of hallY holds at (j, r, e, w'); allY_of: when it is true at every index,
  hallY holds. The checker branch of part (E2c) is a register program computing lckZ.

  lckZ, lckZ_sound, allY_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2100
import found.Pnp1471

namespace Found.Pnp2101

set_option autoImplicit false

open Found.Pnp1179 (pw)
open Found.Pnp1286 (LCk)

/-- The universal last-toucher test at index (j, r, e, w'). -/
def lckZ (xs : List (List Bool)) (k : Nat) (psK Wps : Nat -> List Bool) (s W r e j w' : Nat) : Bool :=
  Found.Pnp2098.LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs k psK s W r m) (Found.Pnp2100.hiR xs k psK s W r (j + 1) + e))
    (j + 1) (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).1 (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).2 w'

theorem lckZ_sound (xs : List (List Bool)) (k : Nat) (psK Wps : Nat -> List Bool) (s W K r e j w' : Nat) (hr : r < K)
    (h : lckZ xs k psK Wps s W r e j w' = true) :
    LCk (Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W)) r e (j + 1)) (j + 1)
      (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).1 (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).2 w' :=
  Found.Pnp2100.lckY_sound xs k psK s W W K r e j hr _ _ _ h

theorem allY_of (xs : List (List Bool)) (k : Nat) (psK Wps : Nat -> List Bool) (s W K : Nat)
    (h : forall j r e w', r < K -> e < 2 -> lckZ xs k psK Wps s W r e j w' = true) :
    forall j r e w', r < K -> e < 2 ->
      LCk (Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W)) r e (j + 1)) (j + 1)
        (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).1 (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).2 w' :=
  fun j r e w' hr he => lckZ_sound xs k psK Wps s W K r e j w' hr (h j r e w' hr he)

end Found.Pnp2101

#print axioms Found.Pnp2101.lckZ_sound
#print axioms Found.Pnp2101.allY_of
