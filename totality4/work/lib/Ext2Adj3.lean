/-
  lib/Ext2Adj3.lean — T46 shared library, cycle 608 (G337, G338): agreement of the x coefficient for GL3 ⊗², ∧² and the adjugate (3×3).

  any commutative ring, M any 3×3:
    prod_lin3   ∃ Q, det(I − x∧²M)·det(I − x Sym²M) = 1 − x c₁² + x²Q      (= x coefficient of L(M⊗M); TensorSq3)
    ea_a_b      (∧²M)_{ab} = (−1)^{i+j} (adj M)_{j i},  i = 2 − a, j = 2 − b   (9 entries)
  Lean 4 core only, no axioms.
-/
import lib.FunctorTwist

namespace LibExt2Adj3
open DetChain LibRing LibSum LibSemi LibMat LibDet LibDet3 LibEulerSum

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem prod_lin3 (x : R) : ∃ Q, K.mul (det K 3 (imx K (LibExt2Three.ext2 K M) x)) (det K 6 (imx K (LibSym2Three.sym2 K M) x))
    = K.add (K.add K.one (K.neg (K.mul x (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)))))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q1, h1⟩ := LibFunctorLin.ext2_lin3 K M x
  obtain ⟨Q2, h2⟩ := LibFunctorLin.sym2_lin3 K M x
  rw [h1, h2]
  generalize (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) = a; generalize (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) = b
  exact ⟨K.add (K.add (K.add Q1 Q2) (K.mul b (K.add (K.mul a a) (K.neg b)))) (K.add (K.add (K.neg (K.mul x (K.mul b Q2))) (K.neg (K.mul x (K.mul (K.add (K.mul a a) (K.neg b)) Q1)))) (K.mul (K.mul x x) (K.mul Q1 Q2))), by lib_ring⟩

theorem ea_0_0 : LibExt2Three.ext2 K M 0 0 = K.mul (pw K (K.neg K.one) 4) (LibAdj.adj K 3 M 2 2) := by
  show _ = K.mul (pw K (K.neg K.one) 4) (det K 3 (LibDetDep.setRow M 2 (idM K 2)))
  rw [det_three]
  show (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) = K.mul (K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) K.one) (K.mul (K.mul (M 0 1) (M 1 2)) K.zero)) (K.mul (K.mul (M 0 2) (M 1 0)) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) K.zero) (K.mul (K.mul (M 0 0) (M 1 2)) K.zero)) (K.mul (K.mul (M 0 1) (M 1 0)) K.one))))
  lib_ring
theorem ea_0_1 : LibExt2Three.ext2 K M 0 1 = K.mul (pw K (K.neg K.one) 3) (LibAdj.adj K 3 M 1 2) := by
  show _ = K.mul (pw K (K.neg K.one) 3) (det K 3 (LibDetDep.setRow M 2 (idM K 1)))
  rw [det_three]
  show (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) K.zero) (K.mul (K.mul (M 0 1) (M 1 2)) K.zero)) (K.mul (K.mul (M 0 2) (M 1 0)) K.one)) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) K.zero) (K.mul (K.mul (M 0 0) (M 1 2)) K.one)) (K.mul (K.mul (M 0 1) (M 1 0)) K.zero))))
  lib_ring
theorem ea_0_2 : LibExt2Three.ext2 K M 0 2 = K.mul (pw K (K.neg K.one) 2) (LibAdj.adj K 3 M 0 2) := by
  show _ = K.mul (pw K (K.neg K.one) 2) (det K 3 (LibDetDep.setRow M 2 (idM K 0)))
  rw [det_three]
  show (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) K.zero) (K.mul (K.mul (M 0 1) (M 1 2)) K.one)) (K.mul (K.mul (M 0 2) (M 1 0)) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) K.one) (K.mul (K.mul (M 0 0) (M 1 2)) K.zero)) (K.mul (K.mul (M 0 1) (M 1 0)) K.zero))))
  lib_ring
theorem ea_1_0 : LibExt2Three.ext2 K M 1 0 = K.mul (pw K (K.neg K.one) 3) (LibAdj.adj K 3 M 2 1) := by
  show _ = K.mul (pw K (K.neg K.one) 3) (det K 3 (LibDetDep.setRow M 1 (idM K 2)))
  rw [det_three]
  show (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) = K.mul (K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) K.zero) (M 2 2)) (K.mul (K.mul (M 0 1) K.one) (M 2 0))) (K.mul (K.mul (M 0 2) K.zero) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) K.zero) (M 2 0)) (K.mul (K.mul (M 0 0) K.one) (M 2 1))) (K.mul (K.mul (M 0 1) K.zero) (M 2 2)))))
  lib_ring
theorem ea_1_1 : LibExt2Three.ext2 K M 1 1 = K.mul (pw K (K.neg K.one) 2) (LibAdj.adj K 3 M 1 1) := by
  show _ = K.mul (pw K (K.neg K.one) 2) (det K 3 (LibDetDep.setRow M 1 (idM K 1)))
  rw [det_three]
  show (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) K.one) (M 2 2)) (K.mul (K.mul (M 0 1) K.zero) (M 2 0))) (K.mul (K.mul (M 0 2) K.zero) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) K.one) (M 2 0)) (K.mul (K.mul (M 0 0) K.zero) (M 2 1))) (K.mul (K.mul (M 0 1) K.zero) (M 2 2)))))
  lib_ring
theorem ea_1_2 : LibExt2Three.ext2 K M 1 2 = K.mul (pw K (K.neg K.one) 1) (LibAdj.adj K 3 M 0 1) := by
  show _ = K.mul (pw K (K.neg K.one) 1) (det K 3 (LibDetDep.setRow M 1 (idM K 0)))
  rw [det_three]
  show (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))) = K.mul (K.mul K.one (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) K.zero) (M 2 2)) (K.mul (K.mul (M 0 1) K.zero) (M 2 0))) (K.mul (K.mul (M 0 2) K.one) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) K.zero) (M 2 0)) (K.mul (K.mul (M 0 0) K.zero) (M 2 1))) (K.mul (K.mul (M 0 1) K.one) (M 2 2)))))
  lib_ring
theorem ea_2_0 : LibExt2Three.ext2 K M 2 0 = K.mul (pw K (K.neg K.one) 2) (LibAdj.adj K 3 M 2 0) := by
  show _ = K.mul (pw K (K.neg K.one) 2) (det K 3 (LibDetDep.setRow M 0 (idM K 2)))
  rw [det_three]
  show (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) = K.mul (K.mul (K.mul K.one (K.neg K.one)) (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul K.zero (M 1 1)) (M 2 2)) (K.mul (K.mul K.zero (M 1 2)) (M 2 0))) (K.mul (K.mul K.one (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul K.one (M 1 1)) (M 2 0)) (K.mul (K.mul K.zero (M 1 2)) (M 2 1))) (K.mul (K.mul K.zero (M 1 0)) (M 2 2)))))
  lib_ring
theorem ea_2_1 : LibExt2Three.ext2 K M 2 1 = K.mul (pw K (K.neg K.one) 1) (LibAdj.adj K 3 M 1 0) := by
  show _ = K.mul (pw K (K.neg K.one) 1) (det K 3 (LibDetDep.setRow M 0 (idM K 1)))
  rw [det_three]
  show (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) = K.mul (K.mul K.one (K.neg K.one)) (K.add (K.add (K.add (K.mul (K.mul K.zero (M 1 1)) (M 2 2)) (K.mul (K.mul K.one (M 1 2)) (M 2 0))) (K.mul (K.mul K.zero (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul K.zero (M 1 1)) (M 2 0)) (K.mul (K.mul K.zero (M 1 2)) (M 2 1))) (K.mul (K.mul K.one (M 1 0)) (M 2 2)))))
  lib_ring
theorem ea_2_2 : LibExt2Three.ext2 K M 2 2 = K.mul (pw K (K.neg K.one) 0) (LibAdj.adj K 3 M 0 0) := by
  show _ = K.mul (pw K (K.neg K.one) 0) (det K 3 (LibDetDep.setRow M 0 (idM K 0)))
  rw [det_three]
  show (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) = K.mul K.one (K.add (K.add (K.add (K.mul (K.mul K.one (M 1 1)) (M 2 2)) (K.mul (K.mul K.zero (M 1 2)) (M 2 0))) (K.mul (K.mul K.zero (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul K.zero (M 1 1)) (M 2 0)) (K.mul (K.mul K.one (M 1 2)) (M 2 1))) (K.mul (K.mul K.zero (M 1 0)) (M 2 2)))))
  lib_ring

end LibExt2Adj3

#print axioms LibExt2Adj3.prod_lin3
#print axioms LibExt2Adj3.ea_1_2

#print axioms LibExt2Adj3.ea_0_0
#print axioms LibExt2Adj3.ea_0_1
#print axioms LibExt2Adj3.ea_0_2
#print axioms LibExt2Adj3.ea_1_0
#print axioms LibExt2Adj3.ea_1_1
#print axioms LibExt2Adj3.ea_2_0
#print axioms LibExt2Adj3.ea_2_1
#print axioms LibExt2Adj3.ea_2_2
