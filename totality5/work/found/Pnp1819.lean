/-
  T330 piece 1819. found/Pnp1819 -- the length cell of a node is the honest window length (route (a)-2,
  PNP_MAP note 91 progress 476, completeness step H9d1e22): the third cell of the table tbT (Pnp1415)
  of register r at node w, at cPos + s + W, holds the length of the top part top sz of the register
  (skT, Pnp1254). The register is top ++ bot (top_bot, Pnp671) and the window start beta is the length
  of bot (Pnp1249), so the top length is the register length minus beta (top_sub). With the table
  skeleton equal to the true skeleton at w and the cell of width W, the cell is exactly bitsW W of
  that difference (len_cell): the honest length cell hv3 of the node layout (Pnp1708), read by the P2
  slot of honI_item3 (Pnp1712).

  top_sub, len_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1815
import found.Pnp1713

namespace Found.Pnp1819

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1385 (bitsW)
open Found.Pnp671 (top bot)

theorem top_sub (sz : Nat) (u : List Bool) : u.length - (bot sz u).length = (top sz u).length := by
  apply Found.Pnp1713.sub_bit
  have e := congrArg List.length (Found.Pnp671.top_bot sz u)
  rw [Found.Pnp1703.len_bl] at e
  rw [Nat.add_comm]; exact e

theorem len_cell (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w r : Nat) (hr : r < K)
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w) :
    rdL xs k (Found.Pnp1415.cPos psK w r + s + W) W [] =
      bitsW W (((Found.Pnp1244.St mw xw p b c w).regs r).length - beta mw xw p b (pw 2 s) c r w) := by
  have t := (Found.Pnp1415.tbT_H xs k psK s W W K w r hr).2.1
  have e1 : (Found.Pnp740.nthP (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) w) r).2 =
      (top (pw 2 s) ((Found.Pnp1244.St mw xw p b c w).regs r)).length := by
    rw [hH, show Found.Pnp1254.skT mw xw p b (pw 2 s) c K w = Found.Pnp740.skL _ K from rfl,
      Found.Pnp740.nthP_skL _ K r hr]
  have e := t.symm.trans e1
  rw [show beta mw xw p b (pw 2 s) c r w = (bot (pw 2 s) ((Found.Pnp1244.St mw xw p b c w).regs r)).length from rfl,
    top_sub]
  exact Found.Pnp1813.cell_exact W _ _ (Found.Pnp1339.len_rdL xs k _ W) e

end Found.Pnp1819

#print axioms Found.Pnp1819.top_sub
#print axioms Found.Pnp1819.len_cell
