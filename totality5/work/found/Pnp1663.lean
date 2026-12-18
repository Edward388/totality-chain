/-
  T330 piece 1663. found/Pnp1663 -- the readout check on honest cells (route (a)-2, PNP_MAP note 91
  progress 310, completeness step H5c-2): decoding a cell code list gives the list back (dec_enc).
  The readout check okOC (Pnp1361) of a register accepts when the claim cell has its flag on, the
  source list read through it is the cell code list of l0, the own list is the cell code list of lo,
  and the compare okCP (Pnp1346) holds on the decoded lists l0 and lo (okOC_of); chkP_comp (Pnp1347)
  gives that compare for the honest window.

  dec_enc, okOC_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1361
import found.Pnp1661

namespace Found.Pnp1663

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1338 (validB decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1346 (okCP)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (optB lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp1661 (valid_enc)

theorem dec_enc : forall l : List (Option Bool), decC (encC l) = l
  | [] => rfl
  | none :: l => congrArg (List.cons none) (dec_enc l)
  | some false :: l => congrArg (List.cons (some false)) (dec_enc l)
  | some true :: l => congrArg (List.cons (some true)) (dec_enc l)

theorem okOC_of (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u u0 : List Bool) (l0 lo : List (Option Bool))
    (h0 : rdL xs k (binV (rA psC jv)) W [] = true :: u0) (e0 : lstC xs k W psC ps jv = encC l0)
    (eo : ownO xs k W ps jv = encC lo)
    (hc : okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) l0) lo u = true) :
    okOC xs k pos w W psC ps jv u = true := by
  show (optB (fixC (rdL xs k (binV (rA psC jv)) W [])) && validB (lstC xs k W psC ps jv) &&
    validB (ownO xs k W ps jv) &&
    okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) (decC (lstC xs k W psC ps jv)))
      (decC (ownO xs k W ps jv)) u) = true
  rw [h0, e0, eo, valid_enc l0, valid_enc lo, dec_enc l0, dec_enc lo, hc]
  rfl

end Found.Pnp1663

#print axioms Found.Pnp1663.dec_enc
#print axioms Found.Pnp1663.okOC_of
