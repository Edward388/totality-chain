/-
  lib/Quat11Prin.lean — T46 shared library (G2182, for agent1 T51/G4 Brandt matrix B(2)): in Λ = ℤ[θ] ⊕ ℤ[θ]j
  (θ² = θ − 3, j² = −1) the left ideal Λ(1 + j) + 2Λ equals Λ(1 + j): 2 = (1 − j)(1 + j) and 2 is central.
    two_fact            (1 − j)(1 + j) = 2
    two_central         2z = z·2
    prin                y(1 + j) + 2z = (y + z(1 − j))(1 + j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11NonPrin
import lib.CDQuatTr

namespace LibQuat11Prin
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin LibCDQuatTr

def oneMJ : El := (((1 : Int), (0 : Int)), ((-1 : Int), (0 : Int)))

theorem two_fact : qm L11 cc oneMJ oneJ = two := by decide

theorem two_central (z : El) : qm L11 cc z two = qm L11 cc two z := by
  rw [show two = (((2 : Int), (0 : Int)), O11.zero) from rfl, qm_sc_r L11 cc rfl, qm_sc_l]

/-- **y(1 + j) + 2z = (y + z(1 − j))(1 + j).** -/
theorem prin (y z : El) :
    padd L11 (qm L11 cc y oneJ) (qm L11 cc two z) = qm L11 cc (padd L11 y (qm L11 cc z oneMJ)) oneJ := by
  rw [qm_add_l, qm_assoc L11 cc rfl, two_fact, two_central]

end LibQuat11Prin

#print axioms LibQuat11Prin.two_fact
#print axioms LibQuat11Prin.two_central
#print axioms LibQuat11Prin.prin
