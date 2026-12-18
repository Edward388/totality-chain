/-
  T330 piece 1755. found/Pnp1755 -- the table values of the honest string read like the true values
  (route (a)-2, PNP_MAP note 91 progress 404, completeness step H6z-9): the table value of node u is
  tv u = ((pcT u, gLL (tvF u) nk), next skeleton) (Pnp1479). When its value cells are the padded true
  cell lists of the node (tvF_hon, Pnp1740) for the registers below K <= nk, it reads like the true value
  valT u (Pnp1255) (tv_rd, through node_rd of Pnp1753). Its pc is the true pc after block u when the pc
  table gives the capped pc PCt u (pc_tab_hon, Pnp1739; Pnp1718) and the true pc is within the program
  (tv_pc, through mn_eq of Pnp1516); a closed program keeps every pc within it.

  tv_rd, tv_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1753
import found.Pnp1718
import found.Pnp1516

namespace Found.Pnp1755

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp1244 (St)
open Found.Pnp1251 (nodeV)
open Found.Pnp1255 (valT)
open Found.Pnp1700 (padV)
open Found.Pnp1479 (tv tvF)

theorem tv_rd (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (xs : List (List Bool)) (k W nk K h : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (sk : Nat -> List (Prod Nat Nat)) (u : Nat) (hk : K <= nk)
    (hf : forall r, r < K -> tvF xs k W Ps u r = padV h (nodeV mw xw p b sz c r u)) :
    Found.Pnp1742.ValRd K (tv xs k W nk Ps pcT sk u).1 (valT mw xw p b sz c K u) :=
  Found.Pnp1753.node_rd K nk h (pcT u) (St mw xw p b c (u + 1)).pc (tvF xs k W Ps u)
    (fun r => nodeV mw xw p b sz c r u) hk hf

theorem tv_pc (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (xs : List (List Bool)) (k W nk K : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (sk : Nat -> List (Prod Nat Nat)) (j : Nat)
    (hpc : pcT j = Found.Pnp1718.PCt mw xw p b c j) (hin : (St mw xw p b c (j + 1)).pc <= p.length) :
    (tv xs k W nk Ps pcT sk j).1.1 = (valT mw xw p b sz c K j).1 := by
  show pcT j = (St mw xw p b c (j + 1)).pc
  rw [hpc]
  exact Found.Pnp1516.mn_eq _ _ hin

end Found.Pnp1755

#print axioms Found.Pnp1755.tv_rd
#print axioms Found.Pnp1755.tv_pc
