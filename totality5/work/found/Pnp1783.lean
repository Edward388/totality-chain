/-
  T330 piece 1783. found/Pnp1783 -- node 0 in the checker's J (route (a)-2, PNP_MAP note 91 progress
  434, completeness step H9a): the certificate takes node 0 outside J (jOff, Pnp1777), but the
  checker must treat node 0 as in J, since no item can stand for node 0 (an item node is j + 1). The
  J test of the checker scans the first nJ entries of the J list (jAny, Pnp1466), with nJ a checker
  constant; one more zero node check slot (zall_run, Pnp1485) at the first entry of the J list makes
  that entry the number 0, so node 0 is in the checker's J whenever nJ >= 1 (jany0). Off node 0 the
  certificate set jOff (jAny ...) is the checker's set (jOff_pos, Pnp1781).

  jany0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1466
import found.Pnp1778

namespace Found.Pnp1783

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1354 (allF)
open Found.Pnp1289 (rdL)
open Found.Pnp1466 (jAny)

theorem jany0 (xs : List (List Bool)) (k P W n : Nat)
    (hz : allF (rdL xs k (P + 0 * W) W []) = true) : jAny xs k P W (n + 1) 0 = true := by
  have hb : Nat.beq (binV (Found.Pnp1446.jE xs k P W 0)) 0 = true := by
    show Nat.beq (binV (rdL xs k (P + 0 * W) W [])) 0 = true
    rw [Found.Pnp1778.binV_zero _ hz]
    rfl
  have h := Found.Pnp1466.jany_le xs k P W 0 0 hb n
  rw [Nat.zero_add, Nat.add_comm] at h
  exact h

end Found.Pnp1783

#print axioms Found.Pnp1783.jany0
