/-
  T330 piece 1813. found/Pnp1813 -- the pc cell of a true node is the honest pc field (route (a)-2,
  PNP_MAP note 91 progress 470, completeness step H9d1e16): the table reads the pc of node u as the
  number binV of its pc cell (pcTab, Pnp1502). A cell of width W is fixed by its number (cell_exact,
  from bitsW_binV of Pnp1469), so when the table value of node u is the true value (tv_cells, Pnp1798)
  the pc cell of u is exactly bitsW W of the true pc after block u (pc_cell). With the honest start pc
  field of an item for block u + 1, bitsW W (pc of St (u + 1)), this is the hypothesis hpc of
  honI_item3 (Pnp1712).

  cell_exact, pc_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1798
import found.Pnp1502
import found.Pnp1469

namespace Found.Pnp1813

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1261 (v2)
open Found.Pnp1479 (tv)

theorem cell_exact (W v : Nat) (l : List Bool) (hl : l.length = W) (hv : binV l = v) : l = bitsW W v := by
  have t := Found.Pnp1469.bitsW_binV l
  rw [hl, hv] at t
  exact t.symm

theorem pc_cell (xs : List (List Bool)) (kk W K : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (sk : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (u : Nat) (h : tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) sk u = v2 mw xw p b sz c K u) :
    rdL xs kk (binV (rA ps (bitsW W u))) W [] = bitsW W (Found.Pnp1244.St mw xw p b c (u + 1)).pc :=
  cell_exact W _ _ (Found.Pnp1339.len_rdL xs kk _ W)
    (Found.Pnp1798.tv_cells xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) sk mw xw p b sz c u h).1

end Found.Pnp1813

#print axioms Found.Pnp1813.cell_exact
#print axioms Found.Pnp1813.pc_cell
