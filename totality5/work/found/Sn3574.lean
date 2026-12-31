/-
  T330 generated piece Sn3574 (gen_seedless.py from found/Nc3574, seedless count of Pnp3613/Pnp3614). found/Sn3574 -- H67 route (i), step 8f-5d-3: the decider's step bound is linear in the table length.
  The bound decXY Tb Y of Pnp3573 equals Tb * aD Y + bD Y, where the slope aD Y and the offset bD Y are fixed
  polynomials in Y alone (decXY_lin). So the decider runs within (table length) * aD Y + bD Y steps, linear in the
  table length once every other size is at most Y.
    * aD, bD, lin_dec, decXY_lin.
  CIC dependence: none.
-/
import found.Sn3573
import lib.Semi
import found.Sl3585
import found.Pnp3614
namespace Found.Sn3574
set_option autoImplicit false
open Found.Sn3503 (cX t3 cAX bX)
open Found.Sn3573 (cPY decXY)

/-- the slope. -/
def aD (Y : Nat) : Nat := 10 + (Y + 1) * 5 + Y * (10 + (bX Y + 2)) + (10 + (bX Y + 2))

/-- the offset. -/
def bD (Y : Nat) : Nat :=
  3 + (Y + 1) * 12 + (10 * Y + 3 + (3 * Y + 1)) + cAX Y + cAX Y +
    (Y * (3 + 1 + ((t3 Y + 1 + Y) + cX Y + t3 Y + 1) + 2) + 1) + cPY Y +
    (1 + 1 + (1 * (3 + 1 + ((t3 Y + 1 + Y) + cX Y + t3 Y + 1) + 2) + 1) + (3 * 1 + 1))

theorem lin_dec (T Y1 Y K A c C P : Nat) :
    (10 * T + 3 + Y1 * (5 * T + 12) + A + c + c) + (Y * ((10 * T + 3 + (K * T + 1) + C) + 2) + 1) + P +
      (1 + 1 + (1 * ((10 * T + 3 + (K * T + 1) + C) + 2) + 1) + (3 * 1 + 1)) =
    T * (10 + Y1 * 5 + Y * (10 + K) + (10 + K)) +
      (3 + Y1 * 12 + A + c + c + (Y * (3 + 1 + C + 2) + 1) + P + (1 + 1 + (1 * (3 + 1 + C + 2) + 1) + (3 * 1 + 1))) := by
  lib_nat

/-- **the step bound is linear in the table length.** -/
theorem decXY_lin (Tb Y : Nat) : decXY Tb Y = Tb * aD Y + bD Y :=
  lin_dec Tb (Y + 1) Y (bX Y + 2) (10 * Y + 3 + (3 * Y + 1)) (cAX Y) ((t3 Y + 1 + Y) + cX Y + t3 Y + 1) (cPY Y)

end Found.Sn3574

#print axioms Found.Sn3574.lin_dec
#print axioms Found.Sn3574.decXY_lin
