/-
  lib/TlatSymL.lean — T46 shared library: the Euler factors of the symmetric powers and of the tensor product
  (Rankin–Selberg) of two degree-2 parameters, as polynomial identities over any commutative ring.
  For roots α, β of x² − a x + d (a = α + β, d = α β; lib/TlatSymFun):
    sym2_factor   (1 − α²y)(1 − αβy)(1 − β²y) = 1 − (a² − d)y + d(a² − d)y² − d³y³
    sym3_factor   (1 − α³y)(1 − α²βy)(1 − αβ²y)(1 − β³y)
                    = 1 − a(a² − 2d)y + d(a² − d)(a² − 2d)y² − d³a(a² − 2d)y³ + d⁶y⁴
    rs4_factor    (1 − α₁α₂y)(1 − α₁β₂y)(1 − β₁α₂y)(1 − β₁β₂y)
                    = 1 − a₁a₂y + (d₁a₂² + d₂a₁² − 2d₁d₂)y² − a₁a₂d₁d₂y³ + d₁²d₂²y⁴
    sym2_trace    α² + αβ + β² = a² − d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymFun

namespace LibTlatSymL
open DetChain LibRing

section
variable {V : Type} (K : CRing V)

/-- **Euler factor of the second symmetric power.** -/
theorem sym2_factor (al be a d y : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul al al) y))) (K.add K.one (K.neg (K.mul (K.mul al be) y))))
        (K.add K.one (K.neg (K.mul (K.mul be be) y)))
      = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.mul a a) (K.neg d)) y)))
          (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (K.mul y y)))
        (K.neg (K.mul (K.mul d (K.mul d d)) (K.mul y (K.mul y y)))) := by
  rw [ha, hd]; lib_ring

/-- **Trace of the second symmetric power.** -/
theorem sym2_trace (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.add (K.add (K.mul al al) (K.mul al be)) (K.mul be be) = K.add (K.mul a a) (K.neg d) := by
  rw [ha, hd]; lib_ring

/-- **Euler factor of the third symmetric power.** -/
theorem sym3_factor (al be a d y : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul (K.mul al al) al) y)))
          (K.add K.one (K.neg (K.mul (K.mul (K.mul al al) be) y))))
        (K.add K.one (K.neg (K.mul (K.mul (K.mul al be) be) y))))
      (K.add K.one (K.neg (K.mul (K.mul (K.mul be be) be) y)))
      = K.add (K.add (K.add (K.add K.one
          (K.neg (K.mul (K.mul a (K.add (K.mul a a) (K.neg (K.add d d)))) y)))
          (K.mul (K.mul (K.mul d (K.add (K.mul a a) (K.neg d))) (K.add (K.mul a a) (K.neg (K.add d d)))) (K.mul y y)))
          (K.neg (K.mul (K.mul (K.mul (K.mul d (K.mul d d)) a) (K.add (K.mul a a) (K.neg (K.add d d))))
            (K.mul y (K.mul y y)))))
        (K.mul (K.mul (K.mul d (K.mul d d)) (K.mul d (K.mul d d))) (K.mul (K.mul y y) (K.mul y y))) := by
  rw [ha, hd]; lib_ring

/-- **Euler factor of the tensor product of two degree-2 parameters (Rankin–Selberg).** -/
theorem rs4_factor (al1 be1 al2 be2 a1 d1 a2 d2 y : V)
    (ha1 : a1 = K.add al1 be1) (hd1 : d1 = K.mul al1 be1)
    (ha2 : a2 = K.add al2 be2) (hd2 : d2 = K.mul al2 be2) :
    K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (K.mul al1 al2) y)))
          (K.add K.one (K.neg (K.mul (K.mul al1 be2) y))))
        (K.add K.one (K.neg (K.mul (K.mul be1 al2) y))))
      (K.add K.one (K.neg (K.mul (K.mul be1 be2) y)))
      = K.add (K.add (K.add (K.add K.one (K.neg (K.mul (K.mul a1 a2) y)))
          (K.mul (K.add (K.add (K.mul d1 (K.mul a2 a2)) (K.mul d2 (K.mul a1 a1)))
            (K.neg (K.add (K.mul d1 d2) (K.mul d1 d2)))) (K.mul y y)))
          (K.neg (K.mul (K.mul (K.mul a1 a2) (K.mul d1 d2)) (K.mul y (K.mul y y)))))
        (K.mul (K.mul (K.mul d1 d1) (K.mul d2 d2)) (K.mul (K.mul y y) (K.mul y y))) := by
  rw [ha1, hd1, ha2, hd2]; lib_ring
end

end LibTlatSymL

#print axioms LibTlatSymL.sym2_factor
#print axioms LibTlatSymL.sym2_trace
#print axioms LibTlatSymL.sym3_factor
#print axioms LibTlatSymL.rs4_factor
