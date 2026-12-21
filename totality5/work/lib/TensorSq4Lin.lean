/-
  lib/TensorSq4Lin.lean — T46 shared library, cycle 605 (G332): agreement of the x coefficient for GL4 ⊗².

  any commutative ring, M any 4×4:
    sym2_lin4      ∃ Q, det(I − x Sym²M) = 1 − x(c₁² − c₂) + x²Q
    prod_lin4      ∃ Q, det(I − x∧²M)·det(I − x Sym²M) = 1 − x c₁² + x²Q    (same x coefficient as L(M⊗M) = 1 − x(tr M)² + …)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Four

namespace LibTensorSq4Lin
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum

variable {R : Type} (K : CRing R) (M : Nat → Nat → R) (x : R)

theorem sym2_lin4 : ∃ Q, det K 10 (imx K (LibSym2Four.sym2 K M) x) = K.add (K.add K.one (K.neg (K.mul x (K.add (K.mul (K.add (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (M 3 3)) (K.add (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (M 3 3))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2)))))))))) (K.mul (K.mul x x) Q) :=
  LibFunctorLin.gen_lin K x 10 (LibSym2Four.sym2 K M) _ (LibSym2Four.tr_sym2 K M)

theorem prod_lin4 : ∃ Q, K.mul (det K 6 (imx K (LibExt2Four.ext2 K M) x)) (det K 10 (imx K (LibSym2Four.sym2 K M) x))
    = K.add (K.add K.one (K.neg (K.mul x (K.mul (K.add (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (M 3 3)) (K.add (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (M 3 3)))))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q1, h1⟩ := LibFunctorLin.ext2_lin4 K M x
  obtain ⟨Q2, h2⟩ := sym2_lin4 K M x
  rw [h1, h2]
  generalize (K.add (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (M 3 3)) = a; generalize (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2))))) = b
  exact ⟨K.add (K.add (K.add Q1 Q2) (K.mul b (K.add (K.mul a a) (K.neg b)))) (K.add (K.add (K.neg (K.mul x (K.mul b Q2))) (K.neg (K.mul x (K.mul (K.add (K.mul a a) (K.neg b)) Q1)))) (K.mul (K.mul x x) (K.mul Q1 Q2))), by lib_ring⟩

end LibTensorSq4Lin

#print axioms LibTensorSq4Lin.sym2_lin4
#print axioms LibTensorSq4Lin.prod_lin4
