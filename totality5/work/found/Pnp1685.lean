/-
  T330 piece 1685. found/Pnp1685 -- the honest readout check from register cells (route (a)-2, PNP_MAP
  note 91 progress 334, completeness step H6q-1): a node value is the cells of the true register from
  lowS up (nodeV, Pnp1251, through cellsL, Pnp731), and cellsL is fL of the cell function
  (cellsL_fL). So when the honest own claim of a register is its cells R from lo' for n + |u| places,
  padded with none cells, the first n agree with the source list from k on and the last |u| are the
  final window register u, the readout check okCP accepts (okCP_cells, from chkP_comp, Pnp1347).

  cellsL_fL, okCP_cells.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1347

namespace Found.Pnp1685

set_option autoImplicit false

open Found.Pnp731 (cellsL nthC)
open Found.Pnp672 (cellB)
open Found.Pnp749 (fL)
open Found.Pnp1318 (dropC)
open Found.Pnp1346 (nN appO okCP)

theorem cellsL_fL (u : List Bool) : forall (lo n : Nat), cellsL u lo n = fL (fun i => cellB u i) lo n
  | _, 0 => rfl
  | lo, n + 1 => congrArg (List.cons (cellB u lo)) (cellsL_fL u (lo + 1) n)

/-- The honest readout check from the cells of the true register. -/
theorem okCP_cells (R : List Bool) (lo' n k k' : Nat) (L0 : List (Option Bool)) (u : List Bool)
    (h1 : forall e, e < n -> cellB R (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < u.length -> cellB R (lo' + n + e) = cellB u e) :
    okCP n (dropC k L0) (appO (cellsL R lo' (n + u.length)) (nN k')) u = true := by
  rw [cellsL_fL]
  exact Found.Pnp1347.chkP_comp (fun i => cellB R i) lo' n k k' L0 u h1 h2

end Found.Pnp1685

#print axioms Found.Pnp1685.cellsL_fL
#print axioms Found.Pnp1685.okCP_cells
