/-
  lib/SConvPowSmall.lean — T46 shared library: powers of a small element tend to 0
  (Archimedean ordered field, 1 ≠ 0).
    pow_bound               |x| ≤ 1/2 ⇒ |x^n| ≤ (1/2)^n
    sconv_pow_small         |x| ≤ 1/2 ⇒ x^n → 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvGeom
import lib.SConvDom

namespace LibSConvPowSmall
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibIVTRoot LibSConvGeom LibSConvDom

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
theorem pow_bound {x : R} (hx : Close K P (hv K P F) x K.zero) : ∀ n,
    Close K P (K.mul K.one (LibGeomCauchy.pw K (hv K P F) n)) (LibGeomCauchy.pw K x n) K.zero
  | 0 => by
    show Close K P (K.mul K.one K.one) K.one K.zero
    constructor
    · show P.nn (sub K (K.mul K.one K.one) (sub K K.one K.zero))
      rw [show sub K (K.mul K.one K.one) (sub K K.one K.zero) = K.zero by unfold sub; lib_ring]
      exact P.nn_zero
    · show P.nn (sub K (K.mul K.one K.one) (sub K K.zero K.one))
      rw [show sub K (K.mul K.one K.one) (sub K K.zero K.one) = K.add K.one K.one by unfold sub; lib_ring]
      exact P.nn_add _ _ (LibOF.nn_one K P) (LibOF.nn_one K P)
  | n + 1 => by
    have c := close_mul K P F h10 (pow_bound hx n) hx
    show Close K P (K.mul K.one (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F)))
      (K.mul (LibGeomCauchy.pw K x n) x) K.zero
    rw [show K.mul K.one (K.mul (LibGeomCauchy.pw K (hv K P F) n) (hv K P F))
      = K.mul (K.mul K.one (LibGeomCauchy.pw K (hv K P F) n)) (hv K P F) by lib_ring]
    exact c

include h10 in
/-- **x^n → 0 for |x| ≤ 1/2.** -/
theorem sconv_pow_small (arch : ∀ x, ∃ n, le K P x (castN K n)) {x : R} (hx : Close K P (hv K P F) x K.zero) :
    SConv K P (kSp K P) (fun n => LibGeomCauchy.pw K x n) K.zero :=
  sconv_dom K P (pow_bound K P F h10 hx) (sconv_geom K P F h10 arch K.one (LibOF.nn_one K P))

end LibSConvPowSmall

#print axioms LibSConvPowSmall.pow_bound
#print axioms LibSConvPowSmall.sconv_pow_small
