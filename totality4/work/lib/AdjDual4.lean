/-
  lib/AdjDual4.lean — T46 shared library, cycle 644 (G435 = G425): local factor coefficients of the 4×4 adjugate.

  Any commutative ring, M 4×4, d = det M, adj4 = transpose of the cofactor matrix:
    adj4_c1   c₁(adj M) = c₃(M)
    adj4_c2   c₂(adj M) = d·c₂(M)
    adj4_c3   c₃(adj M) = d²·c₁(M)
  (Local factor coefficients of the contragredient representation π̃, n = 4. c₄(adj M) = d³ deferred: the det expansion is too large.)
  Lean 4 core only, no axioms. (Large expansion, checked on Kamiak.)
-/
import lib.RS23Coef

namespace LibAdjDual4
open DetChain LibRing LibSum LibSemi LibMat LibCharPolyC

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

def adj4 : Nat → Nat → R := fun i j => (cond (Nat.beq i 0) (cond (Nat.beq j 0) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 3))))) (cond (Nat.beq j 1) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 0 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 0 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 1)) (M 3 3)))))) (cond (Nat.beq j 2) (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 1 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 3 1)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 1 1)) (M 3 3))))) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 2 1))) (K.mul (K.mul (M 0 3) (M 1 1)) (M 2 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 2 1)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 2 2))) (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 3))))))))) (cond (Nat.beq i 1) (cond (Nat.beq j 0) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 1 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 0)) (M 3 3)))))) (cond (Nat.beq j 1) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 3))))) (cond (Nat.beq j 2) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 2 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 2 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 2 2))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 3)))))))) (cond (Nat.beq i 2) (cond (Nat.beq j 0) (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 1)) (M 3 3)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 1 3) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 1) (M 2 0)) (M 3 3))))) (cond (Nat.beq j 1) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 2 0)) (M 3 3)))))) (cond (Nat.beq j 2) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 3))))) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 2 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 3))))))))) (cond (Nat.beq j 0) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 1)) (M 3 2)) (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 0))) (K.mul (K.mul (M 1 2) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 2)) (M 3 1))) (K.mul (K.mul (M 1 1) (M 2 0)) (M 3 2)))))) (cond (Nat.beq j 1) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 1)) (M 3 2)) (K.mul (K.mul (M 0 1) (M 2 2)) (M 3 0))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 2 0)) (M 3 2))))) (cond (Nat.beq j 2) (K.neg (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 3 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 2)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2)))))))))))

theorem adj4_c1 : c K 1 4 (adj4 K M) = c K 3 4 M := by
  rw [c1, LibE3Rec.c3_e3, LibE3Small.e3_four]
  show K.add (adj4 K M 0 0) (K.add (adj4 K M 1 1) (K.add (adj4 K M 2 2) (K.add (adj4 K M 3 3) K.zero))) = _
  dsimp only [adj4, Nat.beq, cond]
  lib_ring

set_option maxRecDepth 200000 in
theorem adj4_c2 : c K 2 4 (adj4 K M) = K.mul (LibDet.det K 4 M) (c K 2 4 M) := by
  rw [c2, c2, LibE2Small.e2_four, LibE2Small.e2_four, LibDet4.det_four]
  unfold LibDet4.det4f
  dsimp only [adj4, Nat.beq, cond]
  lib_ring

set_option maxRecDepth 200000 in
theorem adj4_c3 : c K 3 4 (adj4 K M) = K.mul (K.mul (LibDet.det K 4 M) (LibDet.det K 4 M)) (c K 1 4 M) := by
  rw [LibE3Rec.c3_e3, LibE3Small.e3_four, c1, LibDet4.det_four]
  unfold LibDet4.det4f
  dsimp only [adj4, Nat.beq, cond]
  show _ = K.mul _ (K.add (M 0 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) K.zero))))
  lib_ring

end LibAdjDual4

#print axioms LibAdjDual4.adj4_c1
#print axioms LibAdjDual4.adj4_c2
#print axioms LibAdjDual4.adj4_c3
