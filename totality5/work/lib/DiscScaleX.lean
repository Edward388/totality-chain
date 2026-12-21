/-
  lib/DiscScaleX.lean — T46 shared library: the discriminant under x ↦ c x and the reflection x ↦ −x
  (any commutative ring; no monic assumption):
    der_scaleX     der (f(cx)) ≡ c · (der f)(cx)
    disc_scaleX    c u = 1 ⇒ Res_m'(f(cx), (f(cx))') = c^(m'+1) c^(m'(m'+1)) Res_m'(f, f')
    res_negX       Res_n(f(−x), g(−x)) = (−1)^(n m) Res_n(f, g)
    demo_negX, demo_disc_negX   integer instances
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResShiftUnit

namespace LibDiscScaleX
open DetChain LibRing LibDet LibPoly LibSylvRes LibSylvScal LibPolyDer LibDerMul LibResCoprime LibResScaleX LibResScaleUnit

variable {R : Type} (K : CRing R)

theorem der_scaleX (c : R) (f : List R) : CEq K (der K (scaleX K c f)) (mulC K c (scaleX K c (der K f))) := fun j => by
  rw [cf_der, cf_scaleX, cf_mulC, cf_scaleX, cf_der]
  show K.mul (castN K (j + 1)) (K.mul (K.mul (pw K c j) c) (cf K f (j + 1))) = _
  lib_ring

/-- **Disc(f(cx)) = c^(m'+1) c^(m'(m'+1)) Disc(f)** (as Res_m'(f, f')) for a unit c. -/
theorem disc_scaleX (m' : Nat) (f : List R) (c u : R) (hu : K.mul c u = K.one) :
    det K (m' + (m' + 1)) (sylv K m' (scaleX K c f) (der K (scaleX K c f)))
      = K.mul (pw K c (m' + 1)) (K.mul (pw K c (m' * (m' + 1))) (det K (m' + (m' + 1)) (sylv K m' f (der K f)))) := by
  rw [det_ext K _ _ _ (fun i k _ _ => LibResRepeated.sylv_ceq K m' _ _ _ (der_scaleX K c f) i k), res_scal_g,
    res_scaleX_unit K m' (m' + 1) c u hu]

/-- **Res_n(f(−x), g(−x)) = (−1)^(n m) Res_n(f, g).** -/
theorem res_negX (n m : Nat) (f g : List R) :
    det K (n + m) (sylv K n (scaleX K (K.neg K.one) f) (scaleX K (K.neg K.one) g))
      = K.mul (pw K (K.neg K.one) (n * m)) (det K (n + m) (sylv K n f g)) :=
  res_scaleX_unit K n m (K.neg K.one) (K.neg K.one) (by lib_ring) f g

theorem demo_negX : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 (scaleX LibInt.intR (-1) [2, -3, 1]) (scaleX LibInt.intR (-1) [5, 1]))
    = det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [2, -3, 1] [5, 1]) := by rfl

theorem demo_disc_negX :
    det LibInt.intR (1 + (1 + 1)) (sylv LibInt.intR 1 (scaleX LibInt.intR (-1) [2, -3, 1]) (der LibInt.intR (scaleX LibInt.intR (-1) [2, -3, 1])))
      = -1 := by rfl

end LibDiscScaleX

#print axioms LibDiscScaleX.der_scaleX
#print axioms LibDiscScaleX.disc_scaleX
#print axioms LibDiscScaleX.res_negX
#print axioms LibDiscScaleX.demo_negX
#print axioms LibDiscScaleX.demo_disc_negX
