/-
  T330 piece 1797. found/Pnp1797 -- the readout check from valid cells (route (a)-2, PNP_MAP note
  91 progress 453, completeness step H9d1e6): okOC_gen (Pnp1690) needs the claimed source cells and
  the own cells to be the exact codes encC l0 and encC lo of the compared cell lists. In the soundness
  direction y is not laid out honestly, but its cells passed the validity checks; a valid cell code
  is the code of its own decoding (enc_dec, Pnp1338). So the readout check of an item passes as soon
  as its claim cell is a valid claim, the claimed source cells and the own cells are valid, and the
  decoded cells pass the comparison okCP (okOC_val).

  okOC_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1690

namespace Found.Pnp1797

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC)
open Found.Pnp1338 (decC validB enc_dec)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (okCP)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)

theorem okOC_val (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u s0 : List Bool)
    (h0 : fixC (rdL xs k (binV (rA psC jv)) W []) = some s0)
    (vl : validB (lstC xs k W psC ps jv) = true) (vo : validB (ownO xs k W ps jv) = true)
    (hc : okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) (decC (lstC xs k W psC ps jv)))
      (decC (ownO xs k W ps jv)) u = true) :
    Found.Pnp1361.okOC xs k pos w W psC ps jv u = true :=
  Found.Pnp1690.okOC_gen xs k pos w W psC ps jv u s0 (decC (lstC xs k W psC ps jv)) (decC (ownO xs k W ps jv)) h0
    (enc_dec _ vl).symm (enc_dec _ vo).symm hc

end Found.Pnp1797

#print axioms Found.Pnp1797.okOC_val
