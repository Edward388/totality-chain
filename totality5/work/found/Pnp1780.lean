/-
  T330 piece 1780. found/Pnp1780 -- the node-1 skeleton from zero cells (route (a)-2, PNP_MAP note 91
  progress 431, completeness step H7-g3 (iv)): the block-0 check with node 0 outside J (z0_off,
  Pnp1777) needs the skeleton entry H 1 of the table to be the (0, 0) skeleton of the delayed run
  (v2_dly0, Pnp1775). The table skeleton skH of tbT (Pnp1387, Pnp1415) at a node is read from three
  cell fields per register; when all three fields of every register below K are zero bits, every
  entry is (0, 0) (sk_zero, by binV_zero of Pnp1778). The zero bits are what a zero cell check
  (Pnp1484) on the three fields at node 1 confirms.

  sk_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1778
import found.Pnp1415
import found.Pnp1388

namespace Found.Pnp1780

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1354 (allF)
open Found.Pnp1289 (rdL)
open Found.Pnp740 (skL)

theorem sk_zero (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L K w : Nat)
    (z1 : forall r, r < K -> allF (rdL xs k (Found.Pnp1415.cPos psK w r) s []) = true)
    (z2 : forall r, r < K -> allF (rdL xs k (Found.Pnp1415.cPos psK w r + s) wh []) = true)
    (z3 : forall r, r < K -> allF (rdL xs k (Found.Pnp1415.cPos psK w r + s + wh) L []) = true) :
    Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s wh L) w = skL (fun _ => (0, 0)) K := by
  apply Found.Pnp1388.skL_congr
  intro r hr
  show (binV (rdL xs k (Found.Pnp1415.cPos psK w r) s []) +
      Found.Pnp1179.pw 2 s * binV (rdL xs k (Found.Pnp1415.cPos psK w r + s) wh []),
    binV (rdL xs k (Found.Pnp1415.cPos psK w r + s + wh) L [])) = (0, 0)
  rw [Found.Pnp1778.binV_zero _ (z1 r hr), Found.Pnp1778.binV_zero _ (z2 r hr),
    Found.Pnp1778.binV_zero _ (z3 r hr)]
  rfl

end Found.Pnp1780

#print axioms Found.Pnp1780.sk_zero
