/-
  T330 piece 1367. found/Pnp1367 -- the list condition of win_claim from the claimed node's readout
  (route (a)-2, step (viii), PNP_MAP note 91 progress 60, part (v)): srcL_val: when the predecessor
  value at position r + r + d + 1 of vals has the cell lists gLL f k (as an F2 value has) and the
  segment has a source block, srcL is f r (Pnp743.nthLL_gLL). hl_claim: when moreover the claim entry
  of window segment d gives the node number jv' and the readout of register r of node jv' passed with
  the value f r (src_F2 of Pnp1366), the list read through the claim table decodes to srcL padded
  with none cells, which is the hypothesis hl0 / hl1 of win_claim (Pnp1364)).

  srcL_val, hl_claim.
    * srcL_val, hl_claim.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1366

namespace Found.Pnp1367

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp743 (Val v0 nthLL gLL nthLL_gLL)
open Found.Pnp741 (nthA)
open Found.Pnp1320 (srcV srcL)

/-- The source list of a segment whose predecessor value has the cell lists gLL f k. -/
theorem srcL_val (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d k pc w' : Nat)
    (f : Nat -> List (Option Bool)) (hr : r < k) (hv : nthA v0 vals (r + r + d + 1) = (pc, gLL f k))
    (hs : srcV b H w r d = some w') : srcL b H vals w r d = f r := by
  show (match srcV b H w r d with | none => [] | some _ => nthLL (nthA v0 vals (r + r + d + 1)).2 r) = f r
  rw [hs, hv]; exact nthLL_gLL f k r hr

/-- The list condition of win_claim from the claimed node's passed readout. -/
theorem hl_claim (xs : List (List Bool)) (kk W : Nat) (psC ps jv jv' : List Bool)
    (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r d k pc w' : Nat)
    (f : Nat -> List (Option Bool)) (hr : r < k) (hv : nthA v0 vals (r + r + d + 1) = (pc, gLL f k))
    (hs : srcV b H w r d = some w')
    (hc : fixC (rdL xs kk (binV (rA psC jv)) W []) = some jv')
    (ho : Exists fun k' => decC (ownO xs kk W ps jv') = appO (f r) (nN k')) :
    Exists fun j => decC (lstC xs kk W psC ps jv) = appO (srcL b H vals w r d) (nN j) := by
  rw [srcL_val b H vals w r d k pc w' f hr hv hs]
  exact Found.Pnp1366.src_F2 xs kk W psC ps jv jv' (f r) hc ho

end Found.Pnp1367

#print axioms Found.Pnp1367.srcL_val
#print axioms Found.Pnp1367.hl_claim
