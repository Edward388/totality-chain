/-
  T330 piece 1814. found/Pnp1814 -- the predecessor cell of a checked node (route (a)-2, PNP_MAP note
  91 progress 471, completeness step H9d1e17): the goal check of block u + 1 reads the predecessor cell
  dB of its node (psPd at the node bits) and checks binV (node bits) = binV dB + 1 with the node bits
  standing for u + 1 (hd, hj of goal_qc, Pnp1554). Cells of width W are fixed by their numbers
  (cell_exact, Pnp1813), so the node bits are bitsW W (u + 1) and the predecessor cell at them is
  exactly bitsW W u (pd_cell): the hypothesis hd of honI_item3 (Pnp1712), which the table fact of the
  node now carries.

  pd_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1813

namespace Found.Pnp1814

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)

theorem pd_cell (xs : List (List Bool)) (k W Q u : Nat) (psPd : List Bool)
    (hj : binV (fN xs k Q W 0) = u + 1)
    (hd : binV (fN xs k Q W 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) + 1) :
    rdL xs k (binV (rA psPd (bitsW W (u + 1)))) W [] = bitsW W u := by
  have eb : fN xs k Q W 0 = bitsW W (u + 1) :=
    Found.Pnp1813.cell_exact W _ _ (Found.Pnp1339.len_rdL xs k _ W) hj
  have ev : binV (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) = u :=
    Nat.succ.inj (hd.symm.trans hj)
  rw [<- eb]
  exact Found.Pnp1813.cell_exact W _ _ (Found.Pnp1339.len_rdL xs k _ W) ev

end Found.Pnp1814

#print axioms Found.Pnp1814.pd_cell
