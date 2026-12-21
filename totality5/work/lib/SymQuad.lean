/-
  lib/SymQuad.lean — T46 shared library, cycle 615 (G362): quadratic expansion of L(Sym^k A) (k = 2, 3, 4).

  Any commutative ring, A 2×2, t = tr A, d = det A, ∃ Q:
    quad_sym2   det(I − x Sym²A) = 1 − x(t² − d) + x²(dt² − d²) + x³Q
    quad_sym3   det(I − x Sym³A) = 1 − x(t³ − 2td) + x²(dt⁴ − 3d²t² + 2d³) + x³Q
    quad_sym4   det(I − x Sym⁴A) = 1 − x(t⁴ − 3t²d + d²) + x²(dt⁶ − 5d²t⁴ + 7d³t² − 2d⁴) + x³Q
  (CharQuad.quad_coeff + traces + E2Lifts/E2Sym4.)
  Lean 4 core only, no axioms.
-/
import lib.E2Sym2Three

namespace LibSymQuad
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum LibCharQuad

variable {R : Type} (K : CRing R) (A : Nat → Nat → R) (x : R)

theorem quad_sym2 : ∃ Q, det K 3 (imx K (LibSym2.s2 K A) x) = K.add (K.add (K.add K.one (K.neg (K.mul x (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.mul x x) (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.mul (K.mul x x) x) Q) := by
  obtain ⟨Q, h⟩ := quad_coeff K x 3 (LibSym2.s2 K A)
  exact ⟨Q, by
    rw [h, LibSym2.tr_s2 K A, LibE2Lifts.e2_sym2 K A, det_two]
    unfold det2
    lib_ring⟩

theorem quad_sym3 : ∃ Q, det K 4 (imx K (LibSym3.s3 K A) x) = K.add (K.add (K.add K.one (K.neg (K.mul x (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))))) (K.mul (K.mul x x) (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.mul (K.mul x x) x) Q) := by
  obtain ⟨Q, h⟩ := quad_coeff K x 4 (LibSym3.s3 K A)
  exact ⟨Q, by
    rw [h, LibSym3.tr_s3 K A, LibE2Lifts.e2_sym3 K A]
    lib_ring⟩

theorem quad_sym4 : ∃ Q, det K 5 (imx K (LibSym22.S4 K A) x) = K.add (K.add (K.add K.one (K.neg (K.mul x (K.add (K.add (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.mul x x) (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.neg (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))))) (K.mul (K.mul (K.mul x x) x) Q) := by
  obtain ⟨Q, h⟩ := quad_coeff K x 5 (LibSym22.S4 K A)
  exact ⟨Q, by
    rw [h, LibSym4Inv.tr_S4 K A, LibE2Sym4.e2_sym4 K A]
    lib_ring⟩

end LibSymQuad

#print axioms LibSymQuad.quad_sym2
#print axioms LibSymQuad.quad_sym3
#print axioms LibSymQuad.quad_sym4
