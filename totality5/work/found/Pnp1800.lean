/-
  T330 piece 1800. found/Pnp1800 -- the claimed source cells are the cells of the claimed node (route
  (a)-2, PNP_MAP note 91 progress 456, completeness step H9d1e9): the readout reads its source list
  lstC (Pnp1359) at the node named by the claim cell: with the flag on the claim cell is true :: l and
  lstC is the own cell list ownO at the node bits l (lst_src). When l is the bit form of a node u
  whose table value is the true value (tab_below, Pnp1796), the source cells decode to the true node
  value nodeV r u (lst_true, with tv_cells of Pnp1798); this is the source hypothesis of okOC_true
  (Pnp1799).

  lst_src, lst_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1799

namespace Found.Pnp1800

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1261 (v2)
open Found.Pnp1479 (tv)

theorem lst_src (xs : List (List Bool)) (k W : Nat) (psC ps jv l : List Bool)
    (h : rdL xs k (binV (rA psC jv)) W [] = true :: l) :
    lstC xs k W psC ps jv = ownO xs k W ps l := by
  show rdL xs k (binV (rA ps (Found.Pnp1357.fldC (Found.Pnp1357.fixC (rdL xs k (binV (rA psC jv)) W []))))) W [] = _
  rw [h]
  rfl

theorem lst_true (xs : List (List Bool)) (k W K : Nat) (psC Ps : Nat -> List Bool) (jv l : List Bool)
    (pcT : Nat -> Nat) (sk : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns)
    (b sz : Nat) (c : Cfg) (u r : Nat) (hr : r < K)
    (h : rdL xs k (binV (rA (psC r) jv)) W [] = true :: l) (hl : l = bitsW W u)
    (ht : tv xs k W K Ps pcT sk u = v2 mw xw p b sz c K u) :
    decC (lstC xs k W (psC r) (Ps r) jv) = Found.Pnp1251.nodeV mw xw p b sz c r u := by
  rw [lst_src xs k W (psC r) (Ps r) jv l h, hl]
  exact (Found.Pnp1798.tv_cells xs k W K Ps pcT sk mw xw p b sz c u ht).2 r hr

end Found.Pnp1800

#print axioms Found.Pnp1800.lst_src
#print axioms Found.Pnp1800.lst_true
