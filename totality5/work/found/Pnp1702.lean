/-
  T330 piece 1702. found/Pnp1702 -- honest claim cells (route (a)-2, PNP_MAP note 91 progress 351,
  completeness step H6s-7c): the claim cell of a register segment names the last node that touched it,
  or says there is none. clmB V o writes some w as true followed by the node w in V bits, and none as
  false followed by V false bits; it has width V + 1 (len_clmB). fixC (Pnp1357) decodes it to the node
  bits bitsW V w, or to the empty list (node 0) (fixC_clm_some, fixC_clm_none), so with w < 2^V the
  decoded node number is w (clm_node), and 0 for none.

  clmB, allF_zsL, len_clmB, fixC_clm_some, fixC_clm_none, clm_node.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1357
import found.Pnp1385
import found.Pnp1349
import found.Pnp1690

namespace Found.Pnp1702

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW)
open Found.Pnp1349 (zsL)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)

/-- The claim cell: some node w, or none. -/
def clmB (V : Nat) : Option Nat -> List Bool
  | some w => true :: bitsW V w
  | none => false :: zsL V

theorem allF_zsL : forall e : Nat, allF (zsL e) = true
  | 0 => rfl
  | e + 1 => allF_zsL e

theorem len_zsL : forall e : Nat, (zsL e).length = e
  | 0 => rfl
  | e + 1 => congrArg Nat.succ (len_zsL e)

theorem len_clmB (V : Nat) : forall o : Option Nat, (clmB V o).length = V + 1
  | some w => congrArg Nat.succ (Found.Pnp1385.len_bitsW V w)
  | none => congrArg Nat.succ (len_zsL V)

theorem fixC_clm_some (V w : Nat) : fixC (clmB V (some w)) = some (bitsW V w) := rfl

theorem fixC_clm_none (V : Nat) : fixC (clmB V none) = some [] :=
  Found.Pnp1690.fixC_off (zsL V) (allF_zsL V)

theorem clm_node (V w : Nat) (h : w < pw 2 V) : binV (bitsW V w) = w := Found.Pnp1385.binV_bitsW V w h

end Found.Pnp1702

#print axioms Found.Pnp1702.allF_zsL
#print axioms Found.Pnp1702.len_zsL
#print axioms Found.Pnp1702.len_clmB
#print axioms Found.Pnp1702.fixC_clm_some
#print axioms Found.Pnp1702.fixC_clm_none
#print axioms Found.Pnp1702.clm_node
