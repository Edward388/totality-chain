/-
  T330 piece 1366. found/Pnp1366 -- the claimed source slot is the own slot of the claimed node
  (route (a)-2, step (viii), PNP_MAP note 91 progress 59, part (v)): src_own: when the claim entry
  read with slot bits psC gives the node number jv', the source list read through the claim table is
  the own slot read by the readout of node jv' with the same value slot bits (lstC = ownO). src_F2:
  so when the readout of register r of the claimed node passed (out_F2 there), the source list
  decodes to that node's F2 value outL followed by none cells. app_nN0: appending no none cells).

  app_nN0, src_own, src_F2.
    * src_own, src_F2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1365

namespace Found.Pnp1366

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1359 (lstC)

theorem app_nN0 : forall l : List (Option Bool), appO l (nN 0) = l
  | [] => rfl
  | c :: l => congrArg (List.cons c) (app_nN0 l)

/-- The source slot through the claim table is the own slot of the claimed node. -/
theorem src_own (xs : List (List Bool)) (k W : Nat) (psC ps jv jv' : List Bool)
    (h : fixC (rdL xs k (binV (rA psC jv)) W []) = some jv') : lstC xs k W psC ps jv = ownO xs k W ps jv' := by
  show rdL xs k (binV (rA ps (fldC (fixC (rdL xs k (binV (rA psC jv)) W []))))) W [] = _
  rw [h]; rfl

/-- The source list through the claim table decodes to the claimed node's value padded with none cells. -/
theorem src_F2 (xs : List (List Bool)) (k W : Nat) (psC ps jv jv' : List Bool) (L : List (Option Bool))
    (h : fixC (rdL xs k (binV (rA psC jv)) W []) = some jv')
    (ho : Exists fun k' => decC (ownO xs k W ps jv') = appO L (nN k')) :
    Exists fun k' => decC (lstC xs k W psC ps jv) = appO L (nN k') := by
  rw [src_own xs k W psC ps jv jv' h]; exact ho

end Found.Pnp1366

#print axioms Found.Pnp1366.app_nN0
#print axioms Found.Pnp1366.src_own
#print axioms Found.Pnp1366.src_F2
