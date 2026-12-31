/-
  lib/FunctorLin.lean — T46 shared library, cycle 595 (paired with G317): x coefficients of local factors of functorial matrices.

  Any commutative ring (CharLin.lin_coeff and the respective traces):
    sym2_lin3   3×3: ∃ Q, det(I − x Sym²M) = 1 − x(c₁² − c₂) + x²Q
    ext2_lin3   3×3: ∃ Q, det(I − x ∧²M) = 1 − x c₂ + x²Q
    ext2_lin4   4×4: ∃ Q, det(I − x ∧²M) = 1 − x c₂ + x²Q
    S4_lin      2×2: ∃ Q, det(I − x Sym⁴A) = 1 − x χ₄ + x²Q
    S5_lin      2×2: ∃ Q, det(I − x Sym⁵A) = 1 − x χ₅ + x²Q
  Lean 4 core only, no axioms.
-/
import lib.CharLin

namespace LibFunctorLin
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum LibCharLin

variable {R : Type} (K : CRing R) (M : Nat → Nat → R) (x : R)

theorem gen_lin (n : Nat) (X : Nat → Nat → R) (τ : R) (h : trace (toSemi K) n X = τ) :
    ∃ Q, det K n (imx K X x) = K.add (K.add K.one (K.neg (K.mul x τ))) (K.mul (K.mul x x) Q) := by
  obtain ⟨Q, hQ⟩ := lin_coeff K x n X
  exact ⟨Q, by rw [hQ, h]⟩

theorem sym2_lin3 : ∃ Q, det K 6 (imx K (LibSym2Three.sym2 K M) x) = K.add (K.add K.one (K.neg (K.mul x (K.add (K.mul (K.add (K.add (M 0 0) (M 1 1)) (M 2 2)) (K.add (K.add (M 0 0) (M 1 1)) (M 2 2))) (K.neg (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))))) (K.mul (K.mul x x) Q) :=
  gen_lin K x 6 (LibSym2Three.sym2 K M) _ (LibSym2Three.tr_sym2 K M)
theorem ext2_lin3 : ∃ Q, det K 3 (imx K (LibExt2Three.ext2 K M) x) = K.add (K.add K.one (K.neg (K.mul x (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))))))) (K.mul (K.mul x x) Q) :=
  gen_lin K x 3 (LibExt2Three.ext2 K M) _ (LibExt2Three.tr_ext2 K M)
theorem ext2_lin4 : ∃ Q, det K 6 (imx K (LibExt2Four.ext2 K M) x) = K.add (K.add K.one (K.neg (K.mul x (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1))))) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2)))))))) (K.mul (K.mul x x) Q) :=
  gen_lin K x 6 (LibExt2Four.ext2 K M) _ (LibExt2Four.tr_ext2 K M)
theorem S4_lin : ∃ Q, det K 5 (imx K (LibSym22.S4 K M) x) = K.add (K.add K.one (K.neg (K.mul x (LibSU2Char.chi K (K.add (M 0 0) (M 1 1)) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) 4)))) (K.mul (K.mul x x) Q) :=
  gen_lin K x 5 (LibSym22.S4 K M) _ (LibSU2Char.tr_S4_chi K M)
theorem S5_lin : ∃ Q, det K 6 (imx K (LibSym32.S5 K M) x) = K.add (K.add K.one (K.neg (K.mul x (LibSU2Char.chi K (K.add (M 0 0) (M 1 1)) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) 5)))) (K.mul (K.mul x x) Q) :=
  gen_lin K x 6 (LibSym32.S5 K M) _ (LibSatakeSym.tr_S5_chi K M)

end LibFunctorLin

#print axioms LibFunctorLin.sym2_lin3
#print axioms LibFunctorLin.ext2_lin4
#print axioms LibFunctorLin.S4_lin
#print axioms LibFunctorLin.S5_lin

#print axioms LibFunctorLin.gen_lin
#print axioms LibFunctorLin.ext2_lin3
