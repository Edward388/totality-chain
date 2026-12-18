/-
  T330 piece 1661. found/Pnp1661 -- the claim table load check on honest cells (route (a)-2, PNP_MAP
  note 91 progress 308, completeness step H5b-4): every cell code list encC l (Pnp1317) passes the
  format check validB (Pnp1338) (valid_enc); a claim cell with flag on decodes (fixC_on). So when both
  claim cells of the record carry the flag and the two source lists read through them are cell code
  lists, the load check okRC (Pnp1359) of the record accepts (okRC_of).

  valid_enc, fixC_on, okRC_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1359

namespace Found.Pnp1661

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1338 (validB)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (optB lstC okRC)

/-- Cell code lists pass the format check. -/
theorem valid_enc : forall l : List (Option Bool), validB (encC l) = true
  | [] => rfl
  | none :: l => valid_enc l
  | some false :: l => valid_enc l
  | some true :: l => valid_enc l

/-- A claim cell with its flag on decodes. -/
theorem fixC_on (u : List Bool) : fixC (true :: u) = some u := rfl

/-- The load check of a record on honest cells. -/
theorem okRC_of (xs : List (List Bool)) (k W : Nat) (psC0 psC1 ps jv : List Bool) (u0 u1 : List Bool)
    (l0 l1 : List (Option Bool))
    (h0 : rdL xs k (binV (rA psC0 jv)) W [] = true :: u0) (h1 : rdL xs k (binV (rA psC1 jv)) W [] = true :: u1)
    (e0 : lstC xs k W psC0 ps jv = encC l0) (e1 : lstC xs k W psC1 ps jv = encC l1) :
    okRC xs k W psC0 psC1 ps jv = true := by
  show (optB (fixC (rdL xs k (binV (rA psC0 jv)) W [])) && optB (fixC (rdL xs k (binV (rA psC1 jv)) W [])) &&
    validB (lstC xs k W psC0 ps jv) && validB (lstC xs k W psC1 ps jv)) = true
  rw [h0, h1, e0, e1, valid_enc l0, valid_enc l1]
  rfl

end Found.Pnp1661

#print axioms Found.Pnp1661.valid_enc
#print axioms Found.Pnp1661.fixC_on
#print axioms Found.Pnp1661.okRC_of
