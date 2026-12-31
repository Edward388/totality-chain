/-
  lib/SymDual.lean — T46 shared library, cycle 636 (G423): self-duality of symmetric-power local factors.

  Any commutative ring, A 2×2 (d = det A), c = CharPolyC.c:
    dual_sym2    c₂(Sym²A) = d·c₁(Sym²A)
    dual_sym3    c₃(Sym³A) = d³·c₁(Sym³A)
    e3_five      5×5: e3 = sum of principal 3×3 minors
    dual_sym4    c₄(Sym⁴A) = d⁶·c₁(Sym⁴A),  c₃(Sym⁴A) = d²·c₂(Sym⁴A)
  (On SL₂, d = 1 makes the coefficients symmetric — functional-equation form L(x) = x^n L(1/x).)
  Lean 4 core only, no axioms.
-/
import lib.RS22Coef

namespace LibSymDual
open DetChain LibRing LibSum LibSemi LibMat LibCharQuad LibE3Rec LibCharPolyC

variable {R : Type} (K : CRing R) (A : Nat → Nat → R)

theorem dual_sym2 : c K 2 3 (LibSym2.s2 K A) = K.mul (LibDet.det K 2 A) (c K 1 3 (LibSym2.s2 K A)) := by
  rw [c2, c1, LibE2Lifts.e2_sym2, LibSym2.tr_s2, LibDet.det_two]; unfold DetChain.det2; lib_ring

theorem dual_sym3 : c K 3 4 (LibSym3.s3 K A) = K.mul (K.mul (K.mul (LibDet.det K 2 A) (LibDet.det K 2 A)) (LibDet.det K 2 A)) (c K 1 4 (LibSym3.s3 K A)) := by
  rw [LibE3Small.c3_sym3, c1, LibSym3.tr_s3, LibDet.det_two]; unfold DetChain.det2; lib_ring

theorem e3_five (M : Nat → Nat → R) : e3 K 5 M = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 4 4)) (K.mul (K.mul (M 0 1) (M 1 4)) (M 4 0))) (K.mul (K.mul (M 0 4) (M 1 0)) (M 4 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 4) (M 1 1)) (M 4 0)) (K.mul (K.mul (M 0 0) (M 1 4)) (M 4 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 4 4)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 4 4)) (K.mul (K.mul (M 0 2) (M 2 4)) (M 4 0))) (K.mul (K.mul (M 0 4) (M 2 0)) (M 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 4) (M 2 2)) (M 4 0)) (K.mul (K.mul (M 0 0) (M 2 4)) (M 4 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 4 4)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 3 3)) (M 4 4)) (K.mul (K.mul (M 0 3) (M 3 4)) (M 4 0))) (K.mul (K.mul (M 0 4) (M 3 0)) (M 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 4) (M 3 3)) (M 4 0)) (K.mul (K.mul (M 0 0) (M 3 4)) (M 4 3))) (K.mul (K.mul (M 0 3) (M 3 0)) (M 4 4)))))) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 4 4)) (K.mul (K.mul (M 1 2) (M 2 4)) (M 4 1))) (K.mul (K.mul (M 1 4) (M 2 1)) (M 4 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 4) (M 2 2)) (M 4 1)) (K.mul (K.mul (M 1 1) (M 2 4)) (M 4 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 4 4)))))) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 3 3)) (M 4 4)) (K.mul (K.mul (M 1 3) (M 3 4)) (M 4 1))) (K.mul (K.mul (M 1 4) (M 3 1)) (M 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 4) (M 3 3)) (M 4 1)) (K.mul (K.mul (M 1 1) (M 3 4)) (M 4 3))) (K.mul (K.mul (M 1 3) (M 3 1)) (M 4 4)))))) (K.add (K.add (K.add (K.mul (K.mul (M 2 2) (M 3 3)) (M 4 4)) (K.mul (K.mul (M 2 3) (M 3 4)) (M 4 2))) (K.mul (K.mul (M 2 4) (M 3 2)) (M 4 3))) (K.neg (K.add (K.add (K.mul (K.mul (M 2 4) (M 3 3)) (M 4 2)) (K.mul (K.mul (M 2 2) (M 3 4)) (M 4 3))) (K.mul (K.mul (M 2 3) (M 3 2)) (M 4 4)))))) := by
  show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)) (K.mul (M 3 3) (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)))) (K.neg (K.add (K.mul (M 3 4) (K.add (K.mul (M 4 3) (K.add (M 4 4) K.zero)) (K.neg (K.add (K.mul (M 4 4) (M 4 3)) K.zero)))) K.zero))) (K.mul (M 2 2) (K.add (K.add (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)) (K.mul (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 3 4) (M 4 3)) K.zero))))) (K.neg (K.add (K.mul (M 2 3) (K.add (K.mul (M 3 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 3 3) (M 3 2)) (K.add (K.mul (M 3 4) (M 4 2)) K.zero))))) (K.add (K.mul (M 2 4) (K.add (K.mul (M 4 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 4 3) (M 3 2)) (K.add (K.mul (M 4 4) (M 4 2)) K.zero))))) K.zero)))) (K.mul (M 1 1) (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)) (K.mul (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 3 4) (M 4 3)) K.zero))) (K.mul (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) (K.add (K.mul (M 2 4) (M 4 2)) K.zero)))))) (K.neg (K.add (K.mul (M 1 2) (K.add (K.mul (M 2 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 2 2) (M 2 1)) (K.add (K.mul (M 2 3) (M 3 1)) (K.add (K.mul (M 2 4) (M 4 1)) K.zero)))))) (K.add (K.mul (M 1 3) (K.add (K.mul (M 3 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 3 2) (M 2 1)) (K.add (K.mul (M 3 3) (M 3 1)) (K.add (K.mul (M 3 4) (M 4 1)) K.zero)))))) (K.add (K.mul (M 1 4) (K.add (K.mul (M 4 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 4 2) (M 2 1)) (K.add (K.mul (M 4 3) (M 3 1)) (K.add (K.mul (M 4 4) (M 4 1)) K.zero)))))) K.zero))))) (K.mul (M 0 0) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (M 4 4) K.zero)) (K.neg K.zero)) (K.mul (M 3 3) (K.add (M 4 4) K.zero))) (K.neg (K.add (K.mul (M 3 4) (M 4 3)) K.zero))) (K.mul (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero)))) (K.neg (K.add (K.mul (M 2 3) (M 3 2)) (K.add (K.mul (M 2 4) (M 4 2)) K.zero)))) (K.mul (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 1 2) (M 2 1)) (K.add (K.mul (M 1 3) (M 3 1)) (K.add (K.mul (M 1 4) (M 4 1)) K.zero))))))) (K.neg (K.add (K.mul (M 0 1) (K.add (K.mul (M 1 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 1 1) (M 1 0)) (K.add (K.mul (M 1 2) (M 2 0)) (K.add (K.mul (M 1 3) (M 3 0)) (K.add (K.mul (M 1 4) (M 4 0)) K.zero))))))) (K.add (K.mul (M 0 2) (K.add (K.mul (M 2 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 2 1) (M 1 0)) (K.add (K.mul (M 2 2) (M 2 0)) (K.add (K.mul (M 2 3) (M 3 0)) (K.add (K.mul (M 2 4) (M 4 0)) K.zero))))))) (K.add (K.mul (M 0 3) (K.add (K.mul (M 3 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 3 1) (M 1 0)) (K.add (K.mul (M 3 2) (M 2 0)) (K.add (K.mul (M 3 3) (M 3 0)) (K.add (K.mul (M 3 4) (M 4 0)) K.zero))))))) (K.add (K.mul (M 0 4) (K.add (K.mul (M 4 0) (K.add (M 1 1) (K.add (M 2 2) (K.add (M 3 3) (K.add (M 4 4) K.zero))))) (K.neg (K.add (K.mul (M 4 1) (M 1 0)) (K.add (K.mul (M 4 2) (M 2 0)) (K.add (K.mul (M 4 3) (M 3 0)) (K.add (K.mul (M 4 4) (M 4 0)) K.zero))))))) K.zero)))))) = _
  lib_ring

theorem dual_sym4a : c K 4 5 (LibSym22.S4 K A) = K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (c K 1 5 (LibSym22.S4 K A)) := by
  rw [LibE4Five.c4_sym4, c1, LibSym4Inv.tr_S4]; lib_ring

set_option maxRecDepth 200000 in
theorem dual_sym4b : c K 3 5 (LibSym22.S4 K A) = K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (c K 2 5 (LibSym22.S4 K A)) := by
  rw [c3_e3, e3_five, c2, LibE2Sym4.e2_sym4]
  dsimp only [LibSym22.S4, Nat.beq, cond]
  lib_ring

end LibSymDual

#print axioms LibSymDual.dual_sym2
#print axioms LibSymDual.dual_sym3
#print axioms LibSymDual.dual_sym4a
#print axioms LibSymDual.dual_sym4b

#print axioms LibSymDual.e3_five
