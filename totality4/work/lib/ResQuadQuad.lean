/-
  lib/ResQuadQuad.lean — T46 shared library: the resultant of two monic quadratics in closed form,
  Res(x² + a x + b, x² + c x + d) = (b − d)² + (a − c)(a d − b c)   (any commutative ring),
  with an Int check against the product over roots.
    rqq            the closed form (b − d)² + (a − c)(ad − bc)
    res_quad_quad  det of the 4×4 Sylvester matrix (lib/Det4.det_four)
    demo_rqq       Res(x² − 1, x² + x) = 0 (common root −1), by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvRes
import lib.Det4

namespace LibResQuadQuad
open DetChain LibRing LibDet LibPoly LibSylvRes LibDetPolyList

variable {R : Type} (K : CRing R)

def rqq (a b c d : R) : R :=
  K.add (K.mul (K.add b (K.neg d)) (K.add b (K.neg d)))
    (K.mul (K.add a (K.neg c)) (K.add (K.mul a d) (K.neg (K.mul b c))))

/-- **Res(x² + a x + b, x² + c x + d) = (b − d)² + (a − c)(ad − bc).** -/
theorem res_quad_quad (a b c d : R) : det K (2 + 2) (sylv K 2 [b, a, K.one] [d, c, K.one]) = rqq K a b c d := by
  rw [show 2 + 2 = 4 from rfl, LibDet4.det_four]
  unfold LibDet4.det4f rqq
  have e00 : sylv K 2 [b, a, K.one] [d, c, K.one] 0 0 = b := rfl
  have e01 : sylv K 2 [b, a, K.one] [d, c, K.one] 0 1 = a := rfl
  have e02 : sylv K 2 [b, a, K.one] [d, c, K.one] 0 2 = K.one := rfl
  have e03 : sylv K 2 [b, a, K.one] [d, c, K.one] 0 3 = K.zero := rfl
  have e10 : sylv K 2 [b, a, K.one] [d, c, K.one] 1 0 = K.zero := rfl
  have e11 : sylv K 2 [b, a, K.one] [d, c, K.one] 1 1 = b := rfl
  have e12 : sylv K 2 [b, a, K.one] [d, c, K.one] 1 2 = a := rfl
  have e13 : sylv K 2 [b, a, K.one] [d, c, K.one] 1 3 = K.one := rfl
  have e20 : sylv K 2 [b, a, K.one] [d, c, K.one] 2 0 = d := rfl
  have e21 : sylv K 2 [b, a, K.one] [d, c, K.one] 2 1 = c := rfl
  have e22 : sylv K 2 [b, a, K.one] [d, c, K.one] 2 2 = K.one := rfl
  have e23 : sylv K 2 [b, a, K.one] [d, c, K.one] 2 3 = K.zero := rfl
  have e30 : sylv K 2 [b, a, K.one] [d, c, K.one] 3 0 = K.zero := rfl
  have e31 : sylv K 2 [b, a, K.one] [d, c, K.one] 3 1 = d := rfl
  have e32 : sylv K 2 [b, a, K.one] [d, c, K.one] 3 2 = c := rfl
  have e33 : sylv K 2 [b, a, K.one] [d, c, K.one] 3 3 = K.one := rfl
  rw [e00, e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  lib_ring

theorem demo_rqq : det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [-1, 0, 1] [0, 1, 1]) = 0 := by decide

theorem demo_rqq2 : det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [2, 3, 1] [5, 7, 1]) = rqq LibInt.intR 3 2 7 5 := by decide

end LibResQuadQuad

#print axioms LibResQuadQuad.res_quad_quad
#print axioms LibResQuadQuad.demo_rqq
#print axioms LibResQuadQuad.demo_rqq2
