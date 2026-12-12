/-
  lib/GL2SymSeries.lean — T46 shared library, cycle 489 (G150): inverse of the GL2 local factor = Σ tr Sym^k (truncated at k ≤ 3).

  Any commutative ring, A 2×2 (t, d), u_k = (Pow2.uw t d k):
    sym_series   det(I − xA) · (1 + tr(A)x + tr(Sym²A)x² + tr(Sym³A)x³) = 1 − u_4 x⁴ + d u_3 x⁵
  (u_k of GL2Euler.gl2_euler (N = 4) turned into tr Sym^k A via SymTraceU: the first four terms of L(s, π) = Σ_k tr Sym^k(A_p) p^{−ks}.)
  Lean 4 core only, no axioms.
-/
import lib.KronEuler

namespace LibGL2SymSeries
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibPow2 LibEulerSum

variable {R : Type} (K : CRing R)

/-- **det(I − xA)(1 + tr A x + tr Sym²A x² + tr Sym³A x³) = 1 − u_4 x⁴ + d u_3 x⁵.** -/
theorem sym_series (A : Nat → Nat → R) (x : R) :
    let t := K.add (A 0 0) (A 1 1)
    let d := K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))
    K.mul (det K 2 (imx K A x))
      (K.add (K.add (K.add K.one (K.mul (trace (toSemi K) 2 A) x)) (K.mul (trace (toSemi K) 3 (LibSym2.s2 K A)) (K.mul x x)))
        (K.mul (trace (toSemi K) 4 (LibSym3.s3 K A)) (K.mul (K.mul x x) x)))
      = K.add (K.add K.one (K.neg (K.mul (uw K t d 4).1 (pw K x 4)))) (K.mul d (K.mul (uw K t d 4).2 (pw K x (4 + 1)))) := by
  intro t d
  rw [← LibGL2Euler.gl2_euler K A x 4]
  apply congrArg (K.mul (det K 2 (imx K A x)))
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ, sum_rng_succ,
    LibSymTraceU.tr_sym1, LibSymTraceU.tr_sym2, LibSymTraceU.tr_sym3]
  show _ = K.add (K.add (K.add (K.add K.zero (K.mul K.one K.one)) (K.mul (uw K t d 1).1 (K.mul K.one x)))
      (K.mul (uw K t d 2).1 (K.mul (K.mul K.one x) x))) (K.mul (uw K t d 3).1 (K.mul (K.mul (K.mul K.one x) x) x))
  generalize (uw K t d 1).1 = U1
  generalize (uw K t d 2).1 = U2
  generalize (uw K t d 3).1 = U3
  lib_ring

end LibGL2SymSeries

#print axioms LibGL2SymSeries.sym_series
