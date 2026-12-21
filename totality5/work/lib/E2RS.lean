/-
  lib/E2RS.lean — T46 shared library, cycle 619 (G355, G356): e₂ of Rankin–Selberg-type tensor products.

  Any commutative ring, A 2×2, t = tr A, d = det A:
    e2_cg13    2e₂(A⊗Sym³A) = 2(2dt⁶ − 9d²t⁴ + 12d³t² − 4d⁴)
    e2_cg22    2e₂(Sym²A⊗Sym²A) = 2(2a²e − 2e²),  a = t² − d, e = dt² − d²
  (E2Kron.e2_kron2 + E2Lifts + Sym2/Sym3 traces.)
  Lean 4 core only, no axioms.
-/
import lib.E2Sym4

namespace LibE2RS
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibKron LibKronDetGen LibCharQuad

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem e2_cg13 : K.mul (K.add K.one K.one) (e2 K (4 * 2) (fl 4 (kron K A (LibSym3.s3 K A)))) = K.mul (K.add K.one K.one) (K.add (K.add (K.add (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))))) (K.neg (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))))))) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))))) := by
  refine Eq.trans (LibE2Kron.e2_kron2 K 1 3 A (LibSym3.s3 K A)) ?_
  rw [LibE2Lifts.e2_sym3, LibE2Small.e2_two, LibSym3.tr_s3, LibGL2Inv.tr2]
  lib_ring

theorem e2_cg22 : K.mul (K.add K.one K.one) (e2 K (3 * 3) (fl 3 (kron K (LibSym2.s2 K A) (LibSym2.s2 K A)))) = K.mul (K.add K.one K.one) (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.add (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.neg (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))) (K.add (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1)))) (K.neg (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))))))))) := by
  refine Eq.trans (LibE2Kron.e2_kron2 K 2 2 (LibSym2.s2 K A) (LibSym2.s2 K A)) ?_
  rw [LibE2Lifts.e2_sym2, LibSym2.tr_s2, det_two]
  unfold det2
  lib_ring

end LibE2RS

#print axioms LibE2RS.e2_cg13
#print axioms LibE2RS.e2_cg22
