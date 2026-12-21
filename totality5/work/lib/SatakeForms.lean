/-
  lib/SatakeForms.lean — T46 shared library, cycle 494 (G155, G156, G157): Satake form of local factors (diagonalizable case).

  Any commutative ring, P, Q, A 2×2, PQ = I, D = PAQ, D₀₁ = D₁₀ = 0, α₀ = D₀₀, α₁ = D₁₁:
    gl2_satake    det(I − xA) = (1 − α₀x)(1 − α₁x)
    sym2_satake   det(I − x Sym²A) = (1 − α₀²x)(1 − α₀α₁x)(1 − α₁²x)
    sym3_satake   det(I − x Sym³A) = (1 − α₀³x)(1 − α₀²α₁x)(1 − α₀α₁²x)(1 − α₁³x)
  (move to D via SimInv.det_sim / SymConj, then lib_ring on the formulas of GL2Euler.det_IxA, Sym2Euler, Sym3Euler.)
  Lean 4 core only, no axioms.
-/
import lib.CGGen

namespace LibSatakeForms
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibEulerSum

variable {R : Type} (K : CRing R) (P Q A : Nat → Nat → R) (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
  (h01 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 1 = K.zero)
  (h10 : mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 0 = K.zero)

def lin (a x : R) : R := K.add K.one (K.neg (K.mul a x))

def cD (P A Q : Nat → Nat → R) : Nat → Nat → R := mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q

include hPQ h01 h10 in
/-- **det(I − xA) = (1 − α₀x)(1 − α₁x).** -/
theorem gl2_satake (x : R) :
    det K 2 (imx K A x) = K.mul (lin K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) x)
      (lin K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1) x) := by
  rw [← LibSimInv.det_sim K 2 P A Q x hPQ]
  refine Eq.trans (LibGL2Euler.det_IxA K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) x) ?_
  rw [h01, h10]
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0 = a
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1 = e
  unfold LibEulerFactor2.F lin; lib_ring

include hPQ h01 h10 in
/-- **det(I − x Sym²A) = (1 − α₀²x)(1 − α₀α₁x)(1 − α₁²x).** -/
theorem sym2_satake (x : R) :
    det K 3 (imx K (LibSym2.s2 K A) x)
      = K.mul (K.mul (lin K (K.mul (cD K P A Q 0 0) (cD K P A Q 0 0)) x) (lin K (K.mul (cD K P A Q 0 0) (cD K P A Q 1 1)) x))
          (lin K (K.mul (cD K P A Q 1 1) (cD K P A Q 1 1)) x) := by
  rw [← LibSymConj.s2_conj_det K P Q A hPQ x]
  show det K 3 (LibSym2Euler.im3 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) x) = _
  refine Eq.trans (LibSym2Euler.det_sym2_euler K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) x) ?_
  rw [h01, h10]
  show _ = K.mul (K.mul (lin K (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0)) x)
    (lin K (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) x))
    (lin K (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) x)
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0 = a
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1 = e
  unfold lin; lib_ring

include hPQ h01 h10 in
/-- **det(I − x Sym³A) = Π_{k≤3}(1 − α₀^{3−k}α₁^k x).** -/
theorem sym3_satake (x : R) :
    det K 4 (imx K (LibSym3.s3 K A) x)
      = K.mul (K.mul (K.mul (lin K (K.mul (K.mul (cD K P A Q 0 0) (cD K P A Q 0 0)) (cD K P A Q 0 0)) x)
            (lin K (K.mul (K.mul (cD K P A Q 0 0) (cD K P A Q 0 0)) (cD K P A Q 1 1)) x))
          (lin K (K.mul (K.mul (cD K P A Q 0 0) (cD K P A Q 1 1)) (cD K P A Q 1 1)) x))
          (lin K (K.mul (K.mul (cD K P A Q 1 1) (cD K P A Q 1 1)) (cD K P A Q 1 1)) x) := by
  rw [← LibSymConj.s3_conj_det K P Q A hPQ x]
  show det K 4 (LibSym3Euler.im4 K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) x) = _
  refine Eq.trans (LibSym3Euler.det_sym3_euler K (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q) x) ?_
  rw [h01, h10]
  show _ = K.mul (K.mul (K.mul (lin K (K.mul (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0)) x)
      (lin K (K.mul (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) x))
    (lin K (K.mul (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) x))
    (lin K (K.mul (K.mul (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) (mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1)) x)
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 0 0 = a
  generalize mmul (toSemi K) 2 (mmul (toSemi K) 2 P A) Q 1 1 = e
  unfold lin; lib_ring

end LibSatakeForms

#print axioms LibSatakeForms.gl2_satake
#print axioms LibSatakeForms.sym2_satake
#print axioms LibSatakeForms.sym3_satake
