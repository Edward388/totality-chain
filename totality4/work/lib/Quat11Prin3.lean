/-
  lib/Quat11Prin3.lean — T46 shared library (G2187, for agent1 T51/G4 Brandt matrix B(3)): in Λ = ℤ[θ] ⊕ ℤ[θ]j
  (θ² = θ − 3, j² = −1) the left ideals Λθ + 3Λ and Λ(θ − 1) + 3Λ are principal: 3 = (1 − θ)θ = (−θ)(θ − 1)
  and 3 is central.
    three_fact_a, three_fact_b     (1 − θ)θ = 3,  (−θ)(θ − 1) = 3
    three_central                  3z = z·3
    prin_a, prin_b                 yθ + 3z = (y + z(1 − θ))θ,  y(θ − 1) + 3z = (y − zθ)(θ − 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Quat11NonPrin3
import lib.CDQuatTr

namespace LibQuat11Prin3
open DetChain LibCDQuat LibQuadT LibQuatIdeal LibQuat11Assoc LibQuat11Enum LibQuat11NonPrin LibQuat11Orb3
  LibQuat11NonPrin3 LibCDQuatTr

def ca : El := (((1 : Int), (-1 : Int)), ((0 : Int), (0 : Int)))
def cb : El := (((0 : Int), (-1 : Int)), ((0 : Int), (0 : Int)))

theorem three_fact_a : qm L11 cc ca th = three := by decide
theorem three_fact_b : qm L11 cc cb th1 = three := by decide

theorem three_central (z : El) : qm L11 cc z three = qm L11 cc three z := by
  rw [show three = (((3 : Int), (0 : Int)), O11.zero) from rfl, qm_sc_r L11 cc rfl, qm_sc_l]

/-- **yθ + 3z = (y + z(1 − θ))θ.** -/
theorem prin_a (y z : El) :
    padd L11 (qm L11 cc y th) (qm L11 cc three z) = qm L11 cc (padd L11 y (qm L11 cc z ca)) th := by
  rw [qm_add_l, qm_assoc L11 cc rfl, three_fact_a, three_central]

/-- **y(θ − 1) + 3z = (y − zθ)(θ − 1).** -/
theorem prin_b (y z : El) :
    padd L11 (qm L11 cc y th1) (qm L11 cc three z) = qm L11 cc (padd L11 y (qm L11 cc z cb)) th1 := by
  rw [qm_add_l, qm_assoc L11 cc rfl, three_fact_b, three_central]

end LibQuat11Prin3

#print axioms LibQuat11Prin3.three_fact_a
#print axioms LibQuat11Prin3.three_fact_b
#print axioms LibQuat11Prin3.three_central
#print axioms LibQuat11Prin3.prin_a
#print axioms LibQuat11Prin3.prin_b
