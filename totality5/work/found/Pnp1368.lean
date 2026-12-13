/-
  T330 piece 1368. found/Pnp1368 -- the list condition of win_claim for a segment without source
  block (route (a)-2, step (viii), PNP_MAP note 91 progress 61, part (v)): when no earlier block
  touched the segment (srcV = none, so srcL is empty) and the claim entry gives a node number whose
  value slot of width W = 2 h holds only 0 bits (node 0 of the value table, Pnp1352), the list read
  through the claim table decodes to h none cells, so it is the empty source list padded (hl_zero)).

  hl_zero.
    * hl_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1367
import found.Pnp1352

namespace Found.Pnp1368

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA app_nil2)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp743 (Val)
open Found.Pnp1320 (srcV srcL)
open Found.Pnp1352 (zB rdL_zero dec_zero)

/-- A segment without source block reads the zero slot: the empty source list padded. -/
theorem hl_zero (xs : List (List Bool)) (kk h : Nat) (psC ps jv jv' : List Bool)
    (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d : Nat)
    (hs : srcV b H w r d = none)
    (hc : fixC (rdL xs kk (binV (rA psC jv)) (2 * h) []) = some jv')
    (hz : forall i, i < 2 * h -> Found.Pnp1289.rb xs kk (binV (rA ps jv') + i) = false) :
    Exists fun j => decC (lstC xs kk (2 * h) psC ps jv) = appO (srcL b H vals w r d) (nN j) := by
  refine ⟨h, ?_⟩
  have e1 : srcL b H vals w r d = [] := by
    show (match srcV b H w r d with | none => [] | some _ => _) = []
    rw [hs]
  rw [e1, Found.Pnp1366.src_own xs kk (2 * h) psC ps jv jv' hc]
  show decC (rdL xs kk (binV (rA ps jv')) (2 * h) []) = nN h
  rw [rdL_zero xs kk (2 * h) _ [] hz, app_nil2, dec_zero]

end Found.Pnp1368

#print axioms Found.Pnp1368.hl_zero
