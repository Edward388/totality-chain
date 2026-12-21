/-
  lib/Sym2Coef.lean — T46 shared library, cycle 462 (G131): coefficients and invariants of the symmetric-square local factor.

  Any commutative ring, A 2×2, S = Sym²A:
    euler_tr_det   det(I − xS) = 1 − (tr S) x + d (tr S) x² − (det S) x³
  (x¹ coefficient = −tr S, x³ coefficient = −det S = −d³ (Sym2Det); Sym2Euler + Sym2.tr_s2 + Sym2Det.det_s2.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Vieta

namespace LibSym2Coef
open DetChain LibRing LibSum LibDet LibSym2

variable {R : Type} (K : CRing R)

/-- **det(I − x Sym²A) = 1 − tr(S)x + d tr(S) x² − det(S) x³.** -/
theorem euler_tr_det (A : Nat → Nat → R) (x : R) :
    det K 3 (LibSym2Euler.im3 K A x)
      = K.add (K.add (K.add K.one (K.neg (K.mul (LibMat.trace (toSemi K) 3 (s2 K A)) x)))
          (K.mul (K.mul (det K 2 A) (LibMat.trace (toSemi K) 3 (s2 K A))) (K.mul x x)))
          (K.neg (K.mul (det K 3 (s2 K A)) (K.mul (K.mul x x) x))) := by
  rw [LibSym2Euler.det_sym2_euler, tr_s2, LibSym2Det.det_s2, det_two]; unfold det2; lib_ring

end LibSym2Coef

#print axioms LibSym2Coef.euler_tr_det
