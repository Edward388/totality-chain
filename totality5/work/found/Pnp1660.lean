/-
  T330 piece 1660. found/Pnp1660 -- the window record check from its three parts (route (a)-2,
  PNP_MAP note 91 progress 307, completeness step H5b-3c): when both claim cells of the record decode
  (fixC, Pnp1357) and the two skip checks and the count check accept on the cells the record check
  reads (the second skip part passed in one of its three ways, Pnp1664, Pnp1665), the window record check wAccN (Pnp1430)
  accepts (wacc_of). The honest fields of Pnp1658 and
  Pnp1659 give the three checks.

  wacc_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1430
import found.Pnp1426

namespace Found.Pnp1660

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC)
open Found.Pnp1430 (wAccN fN)
open Found.Pnp1405 (cntZ)
open Found.Pnp1408 (skZ0)
open Found.Pnp1409 (skZ1)

/-- The window record check accepts when its claim cells decode and its three checks accept. -/
theorem wacc_of (xs : List (List Bool)) (k s W : Nat) (p : List Bool) (P : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool)
    (f0 f1 : List Bool)
    (h0 : fixC (rdL xs k (binV (rA c0 p)) W []) = some f0) (h1 : fixC (rdL xs k (binV (rA c1 p)) W []) = some f1)
    (s0 : skZ0 (rdL xs k (binV (rA c0 p)) W []) (fN xs k P W 4) (rdL xs k (binV (rA h f0)) W [])
      (rdL xs k (binV (rA ps1 p)) W []) (rdL xs k (binV (rA ps0 p)) s []) (fN xs k P W 0) = true)
    (s1 : (Found.Pnp1354.allF (fN xs k P W 3) || skZ1 (rdL xs k (binV (rA c1 p)) W []) (fN xs k P W 5)
      (rdL xs k (binV (rA ps1 p)) W []) (rdL xs k (binV (rA h f1)) W []) (rdL xs k (binV (rA ps0 p)) s [])
      (fN xs k P W 2) || Found.Pnp1665.skA (rdL xs k (binV (rA c1 p)) W []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h f1)) W []) (rdL xs k (binV (rA ps0 p)) s []) (fN xs k P W 2)) = true)
    (c : cntZ (rdL xs k (binV (rA ps0 p)) s []) (fN xs k P W 1) (fN xs k P W 3) (fN xs k P W 6) (fN xs k P W 7)
      (rdL xs k (binV (rA ps2 p)) W []) = true) :
    wAccN xs k s W p P ps0 ps1 ps2 c0 c1 h = true := by
  unfold wAccN
  rw [h0, h1]
  exact Found.Pnp1426.winZ_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0 s1 c

end Found.Pnp1660

#print axioms Found.Pnp1660.wacc_of
