/-
  T330 piece 1690. found/Pnp1690 -- the claim and readout checks for any decoding claim (route (a)-2,
  PNP_MAP note 91 progress 339, completeness step H6q-5): okRC_of and okOC_of (Pnp1661, Pnp1663) ask
  for claim cells with the flag on. A claim with the flag off and all other bits zero also decodes,
  to the source field [] of node 0 (fixC_off). okRC_gen and okOC_gen: the checks pass for any claim
  cells that decode (fixC = some _), with the source lists and own list in the two-bit code.

  fixC_off, okRC_gen, okOC_gen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1663

namespace Found.Pnp1690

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
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (optB lstC okRC)
open Found.Pnp1361 (okOC)
open Found.Pnp1661 (valid_enc)
open Found.Pnp1663 (dec_enc)

theorem fixC_off (u : List Bool) (h : allF u = true) : fixC (false :: u) = some [] := by
  show (match allF u with
    | true => some []
    | false => none) = some []
  rw [h]

theorem okRC_gen (xs : List (List Bool)) (k W : Nat) (psC0 psC1 ps jv : List Bool) (s0 s1 : List Bool)
    (l0 l1 : List (Option Bool))
    (h0 : fixC (rdL xs k (binV (rA psC0 jv)) W []) = some s0) (h1 : fixC (rdL xs k (binV (rA psC1 jv)) W []) = some s1)
    (e0 : lstC xs k W psC0 ps jv = encC l0) (e1 : lstC xs k W psC1 ps jv = encC l1) :
    okRC xs k W psC0 psC1 ps jv = true := by
  show (optB (fixC (rdL xs k (binV (rA psC0 jv)) W [])) && optB (fixC (rdL xs k (binV (rA psC1 jv)) W [])) &&
    validB (lstC xs k W psC0 ps jv) && validB (lstC xs k W psC1 ps jv)) = true
  rw [h0, h1, e0, e1, valid_enc l0, valid_enc l1]
  rfl

theorem okOC_gen (xs : List (List Bool)) (k pos w W : Nat) (psC ps jv u s0 : List Bool) (l0 lo : List (Option Bool))
    (h0 : fixC (rdL xs k (binV (rA psC jv)) W []) = some s0) (e0 : lstC xs k W psC ps jv = encC l0)
    (eo : ownO xs k W ps jv = encC lo)
    (hc : okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) l0) lo u = true) :
    okOC xs k pos w W psC ps jv u = true := by
  show (optB (fixC (rdL xs k (binV (rA psC jv)) W [])) && validB (lstC xs k W psC ps jv) &&
    validB (ownO xs k W ps jv) &&
    okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) (decC (lstC xs k W psC ps jv)))
      (decC (ownO xs k W ps jv)) u) = true
  rw [h0, e0, eo, valid_enc l0, valid_enc lo, dec_enc l0, dec_enc lo, hc]
  rfl

end Found.Pnp1690

#print axioms Found.Pnp1690.fixC_off
#print axioms Found.Pnp1690.okRC_gen
#print axioms Found.Pnp1690.okOC_gen
