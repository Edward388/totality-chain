/-
  T330 piece 1709. found/Pnp1709 -- decoding honest claims (route (a)-2, PNP_MAP note 91 progress 358,
  completeness step H6s-7j): a claim o (Option Nat) decodes by fixC from its claim cell clmB V o
  (Pnp1702) to the node bits sdec V o (bitsW V w for some w, the empty list for none) (fixC_sdec), whose
  value is the claimed node cn o (w, or node 0 for none) when w < 2^V (binV_sdec). So the checks that
  read through the decoded claim read the cells of node cn o.

  sdec, cn, fixC_sdec, binV_sdec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1702

namespace Found.Pnp1709

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)

/-- The node bits a claim decodes to. -/
def sdec (V : Nat) : Option Nat -> List Bool
  | some w => bitsW V w
  | none => []

/-- The claimed node, 0 for no claim. -/
def cn : Option Nat -> Nat
  | some w => w
  | none => 0

theorem fixC_sdec (V : Nat) : forall o : Option Nat, fixC (clmB V o) = some (sdec V o)
  | some w => Found.Pnp1702.fixC_clm_some V w
  | none => Found.Pnp1702.fixC_clm_none V

theorem binV_sdec (V : Nat) : forall o : Option Nat, cn o < pw 2 V -> binV (sdec V o) = cn o
  | some w, h => Found.Pnp1702.clm_node V w h
  | none, _ => rfl

end Found.Pnp1709

#print axioms Found.Pnp1709.fixC_sdec
#print axioms Found.Pnp1709.binV_sdec
