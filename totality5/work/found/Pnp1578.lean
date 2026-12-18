/-
  T330 piece 1578. found/Pnp1578 -- the offset compare as an add and a value compare (route (a)-2,
  PNP_MAP note 91 progress 213, step (c3)): multiplying by 2^s is putting s zero bits in front
  (binV (zB s ++ b) = 2^s binV b, binV_app, binV_zB). So the offset equation o + 2^s hi_u = 2^s hi_(j+1)
  of item_hsrc (Pnp1573) holds when the binary sum addL false o (zB s ++ hi_u) (Pnp1302, computed by the
  add gadget AddAtB) compares equal under eqV (Pnp1535) to zB s ++ hi_(j+1) (sum_off), and for the table
  fields this is the hypothesis hoffc (hoffc_tb).

  shl_val, sum_off, hoffc_tb.
    * sum_off, hoffc_tb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1302
import found.Pnp1535
import found.Pnp1537
import found.Pnp1415

namespace Found.Pnp1578

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1535 (eqV)
open Found.Pnp1415 (tbT)

/-- s zero bits in front multiply by 2^s. -/
theorem shl_val (s : Nat) (b : List Bool) : binV (zB s ++ b) = pw 2 s * binV b := by
  rw [Found.Pnp1234.binV_app, Found.Pnp1374.binV_zB, Found.Pnp1374.len_zB, Nat.zero_add]

/-- The offset equation from an add and a value compare. -/
theorem sum_off (s : Nat) (o b1 b2 : List Bool)
    (h : eqV (addL false o (zB s ++ b1)) (zB s ++ b2) = true) :
    binV o + pw 2 s * binV b1 = pw 2 s * binV b2 := by
  have t := Found.Pnp1535.eqV_sound _ _ h
  rw [Found.Pnp1302.binV_addL, shl_val, shl_val] at t
  exact t

/-- The hypothesis hoffc of item_hsrc from the add and compare on table fields. -/
theorem hoffc_tb (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W w u r : Nat) (o : List Bool)
    (h : eqV (addL false o (zB s ++ (tbT xs k psK s W W u r).2.1)) (zB s ++ (tbT xs k psK s W W w r).2.1) = true) :
    binV o + pw 2 s * binV (tbT xs k psK s W W u r).2.1 = pw 2 s * binV (tbT xs k psK s W W w r).2.1 :=
  sum_off s o _ _ h

end Found.Pnp1578

#print axioms Found.Pnp1578.shl_val
#print axioms Found.Pnp1578.sum_off
#print axioms Found.Pnp1578.hoffc_tb
