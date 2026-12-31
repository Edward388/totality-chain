/-
  lang/SCBExtGraph2Act — SC_MAP step S11-B6 (Vandermonde route) on the exterior model of an elliptic curve (g = 1):
  the graph Γ_2 of [2] (lang/SCBExtGraph2.g2) acts as [2]^*, multiplication by 2^(deg a) on the digit a:
      corr[Γ_2](a, c) = corr[Δ](a, c) · 2^(deg c)                                             (graph2_acts)
      corr[Γ_2](a, a) = 1, 2, 2, 4 for a = 0, 1, 2, 3, and 0 off the diagonal                   (g2_ac, 16 entries)
  so the three graphs [Δ], [Γ_(−1)], [Γ_2] act on H^0, H^1, H^2 by (1, 1, 1), (1, −1, 1), (1, 2, 4): an invertible
  Vandermonde system (determinant 6), which is why the Künneth projectors of lang/SCBExtGraph2 have denominator 6.
  Exterior model only; B6 stays open.
    graph2_acts, g2_00, g2_01, g2_02, g2_03, g2_10, g2_11, g2_12, g2_13, g2_20, g2_21, g2_22, g2_23, g2_30, g2_31, g2_32, g2_33
  Lean 4 core plus lang/SCBExtGraph2; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtGraph2

namespace SCBExtGraph2Act

open DetChain LibRing SCBFourExp1 SCBExtGraphNeg1 SCBExtGraph2

section
variable {R : Type} (K : CRing R)

/-- **the graph of [2] acts as the diagonal followed by [2]^*.** -/
theorem graph2_acts (a c : Nat) : corr K (g2 K) a c = K.mul (corr K (SCBExtDiag1.dT K) a c) (w2 K c) :=
  corr_scale K (SCBExtDiag1.dT K) (w2 K) a c

theorem g2_00 : corr K (g2 K) 0 0 = K.one := by
  rw [graph2_acts K 0 0, SCBExtDiag1.diag_00 K]
  show K.mul K.one K.one = K.one
  lib_ring

theorem g2_01 : corr K (g2 K) 0 1 = K.zero := by
  rw [graph2_acts K 0 1, SCBExtDiag1.diag_01 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_02 : corr K (g2 K) 0 2 = K.zero := by
  rw [graph2_acts K 0 2, SCBExtDiag1.diag_02 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_03 : corr K (g2 K) 0 3 = K.zero := by
  rw [graph2_acts K 0 3, SCBExtDiag1.diag_03 K]
  show K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) = K.zero
  lib_ring

theorem g2_10 : corr K (g2 K) 1 0 = K.zero := by
  rw [graph2_acts K 1 0, SCBExtDiag1.diag_10 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem g2_11 : corr K (g2 K) 1 1 = (K.add K.one K.one) := by
  rw [graph2_acts K 1 1, SCBExtDiag1.diag_11 K]
  show K.mul K.one (K.add K.one K.one) = (K.add K.one K.one)
  lib_ring

theorem g2_12 : corr K (g2 K) 1 2 = K.zero := by
  rw [graph2_acts K 1 2, SCBExtDiag1.diag_12 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_13 : corr K (g2 K) 1 3 = K.zero := by
  rw [graph2_acts K 1 3, SCBExtDiag1.diag_13 K]
  show K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) = K.zero
  lib_ring

theorem g2_20 : corr K (g2 K) 2 0 = K.zero := by
  rw [graph2_acts K 2 0, SCBExtDiag1.diag_20 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem g2_21 : corr K (g2 K) 2 1 = K.zero := by
  rw [graph2_acts K 2 1, SCBExtDiag1.diag_21 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_22 : corr K (g2 K) 2 2 = (K.add K.one K.one) := by
  rw [graph2_acts K 2 2, SCBExtDiag1.diag_22 K]
  show K.mul K.one (K.add K.one K.one) = (K.add K.one K.one)
  lib_ring

theorem g2_23 : corr K (g2 K) 2 3 = K.zero := by
  rw [graph2_acts K 2 3, SCBExtDiag1.diag_23 K]
  show K.mul K.zero (K.add (K.add K.one K.one) (K.add K.one K.one)) = K.zero
  lib_ring

theorem g2_30 : corr K (g2 K) 3 0 = K.zero := by
  rw [graph2_acts K 3 0, SCBExtDiag1.diag_30 K]
  show K.mul K.zero K.one = K.zero
  lib_ring

theorem g2_31 : corr K (g2 K) 3 1 = K.zero := by
  rw [graph2_acts K 3 1, SCBExtDiag1.diag_31 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_32 : corr K (g2 K) 3 2 = K.zero := by
  rw [graph2_acts K 3 2, SCBExtDiag1.diag_32 K]
  show K.mul K.zero (K.add K.one K.one) = K.zero
  lib_ring

theorem g2_33 : corr K (g2 K) 3 3 = (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
  rw [graph2_acts K 3 3, SCBExtDiag1.diag_33 K]
  show K.mul K.one (K.add (K.add K.one K.one) (K.add K.one K.one)) = (K.add (K.add K.one K.one) (K.add K.one K.one))
  lib_ring

end

end SCBExtGraph2Act

#print axioms SCBExtGraph2Act.graph2_acts
#print axioms SCBExtGraph2Act.g2_00
#print axioms SCBExtGraph2Act.g2_01
#print axioms SCBExtGraph2Act.g2_02
#print axioms SCBExtGraph2Act.g2_03
#print axioms SCBExtGraph2Act.g2_10
#print axioms SCBExtGraph2Act.g2_11
#print axioms SCBExtGraph2Act.g2_12
#print axioms SCBExtGraph2Act.g2_13
#print axioms SCBExtGraph2Act.g2_20
#print axioms SCBExtGraph2Act.g2_21
#print axioms SCBExtGraph2Act.g2_22
#print axioms SCBExtGraph2Act.g2_23
#print axioms SCBExtGraph2Act.g2_30
#print axioms SCBExtGraph2Act.g2_31
#print axioms SCBExtGraph2Act.g2_32
#print axioms SCBExtGraph2Act.g2_33
