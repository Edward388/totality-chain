/-
  T330 piece 1562. found/Pnp1562 -- the count field compare (route (a)-2, PNP_MAP note 91 progress
  196, step (c3-a)): the low bits of the skeleton cell (w, r) are the s bits of the record at
  cPos psK w r (tbT, Pnp1415), and the count field of the readout of register r is the record
  fldA at pos + W. When the value compare eqV (Pnp1535) of the count field with the low bits
  passes, the count hypothesis hlo of out_F2S holds on the table skeleton (cnt_hlo, with hlo_tb of
  Pnp1561). The register run of this compare is the pointer read of both fields followed by EqVAt,
  as in the entry check.

  cnt_hlo.
    * cnt_hlo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1561
import found.Pnp1535

namespace Found.Pnp1562

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp1289 (rdL)
open Found.Pnp1339 (fldA)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT cPos)
open Found.Pnp1535 (eqV)

/-- A passed compare of the count field with the low bits of the cell gives hlo. -/
theorem cnt_hlo (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K w r pos : Nat) (hr : r < K)
    (h : eqV (fldA xs k pos W 1) (rdL xs k (cPos psK w r) s []) = true) :
    segI (pw 2 s) (nthP (skH s K (tbT xs k psK s W W) w) r).1 * pw 2 s + binV (fldA xs k pos W 1) =
      (nthP (skH s K (tbT xs k psK s W W) w) r).1 :=
  Found.Pnp1561.hlo_tb xs k psK s W K w r _ hr (Found.Pnp1339.len_rdL xs k _ s)
    (Found.Pnp1535.eqV_sound _ _ h)

end Found.Pnp1562

#print axioms Found.Pnp1562.cnt_hlo
