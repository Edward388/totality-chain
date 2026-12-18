/-
  T330 piece 1656. found/Pnp1656 -- the honest condition of one item from its cell values (route
  (a)-2, PNP_MAP note 91 progress 300, completeness step H5a): when the block number field of the item
  is bitsW W (u + 1), the predecessor cell of that node is bitsW W u, the pc cell of the predecessor is
  the pc field of the item and that pc is at most the program length, the first three conjuncts of
  HonI (Pnp1650) hold; with the record, end pc, pre-check and readout facts this gives HonI (honI_of).

  honI_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1650
import found.Pnp1385

namespace Found.Pnp1656

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1437 (itemP)
open Found.Pnp1650 (HonI)

/-- HonI from the cell values of one item. -/
theorem honI_of (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) (u : Nat) (hu : u + 1 < pw 2 W)
    (hj : fN xs k Q W 0 = bitsW W (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW W (u + 1)))) W [] = bitsW W u)
    (hpc : rdL xs k (binV (rA ps (bitsW W u))) W [] = fN xs k (Q + 1 * W) W 0)
    (hle : binV (fN xs k (Q + 1 * W) W 0) <= Pg.length)
    (hA : allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) = mnL (irunW m xs Pg b c).pc Pg.length)
    (hco : forall r, r < T -> Found.Pnp1596.coRd xs k s W W ((itemP Q W) + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = true)
    (hok : forall r, r < T -> okOC xs k (oC ((itemP Q W) + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
      ((irunW m xs Pg b c).regs r) = true) :
    HonI xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg Q c := by
  refine ⟨?_, ?_, hle, hA, hE, hco, hok⟩
  · rw [hj, hd, binV_bitsW W (u + 1) hu, binV_bitsW W u (Nat.lt_of_succ_lt hu)]
  · rw [hj, hd, hpc]

end Found.Pnp1656

#print axioms Found.Pnp1656.honI_of
