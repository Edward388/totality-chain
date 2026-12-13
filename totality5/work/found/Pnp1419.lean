/-
  T330 piece 1419. found/Pnp1419 -- slot bits of the cell chunks (route (a)-2, step (viii), PNP_MAP
  note 91 progress 82): the three chunks of the cell of node w and register r are read through slot
  bits ps0 = psK r, ps1, ps2 of the same length with val ps1 = val ps0 + s and val ps2 = val ps0 + s + W.
  slot_add: then the pointer of ps1 (ps2) from the node number p is the pointer of ps0 plus s
  (plus s + W); slot_cell: the three pointers are cPos psK (binV p) r, + s, + s + W, the positions tbT
  (Pnp1415) reads, so the chunks own_run (Pnp1418) returns are the cell of tbT with wh = L = W).

  slot_add, slot_cell.
    * slot_add, slot_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1418

namespace Found.Pnp1419

open Found.Pnp774 (binV)
open Found.Pnp1294 (rA)
open Found.Pnp1415 (cPos)

theorem slot_add (ps0 ps1 : List Bool) (p : List Bool) (t : Nat) (hl : ps1.length = ps0.length)
    (hv : Found.Pnp676.val ps1 = Found.Pnp676.val ps0 + t) : binV (rA ps1 p) = binV (rA ps0 p) + t := by
  rw [Found.Pnp1343.binV_rA, Found.Pnp1343.binV_rA, hl, hv]
  lib_nat

theorem slot_cell (psK : Nat -> List Bool) (r s W : Nat) (ps1 ps2 p : List Bool)
    (hl1 : ps1.length = (psK r).length) (hl2 : ps2.length = (psK r).length)
    (hv1 : Found.Pnp676.val ps1 = Found.Pnp676.val (psK r) + s)
    (hv2 : Found.Pnp676.val ps2 = Found.Pnp676.val (psK r) + s + W) :
    binV (rA (psK r) p) = cPos psK (binV p) r /\ binV (rA ps1 p) = cPos psK (binV p) r + s /\
    binV (rA ps2 p) = cPos psK (binV p) r + s + W := by
  have c0 := Found.Pnp1415.cPos_rA psK r p
  refine ⟨c0, ?_, ?_⟩
  · rw [slot_add (psK r) ps1 p s hl1 hv1, c0]
  · rw [slot_add (psK r) ps2 p (s + W) hl2 (by rw [hv2]; exact Nat.add_assoc _ _ _), c0]
    exact (Nat.add_assoc _ _ _).symm

end Found.Pnp1419

#print axioms Found.Pnp1419.slot_add
#print axioms Found.Pnp1419.slot_cell
