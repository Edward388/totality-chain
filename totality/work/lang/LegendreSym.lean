/-
  lang/LegendreSym — LGL Shimura step E10 (the S_3-action on the Legendre parameter, on the curve). With
  f_λ(x) = x(x − 1)(x − λ):
      λ μ = 1   ⇒   f_λ(λ X) = λ^3 f_μ(X)                     (λ ↦ 1/λ, x = λX)                     (leg_inv)
      f_λ(1 − X) = −f_(1−λ)(X)                                 (λ ↦ 1 − λ, x = 1 − X)                (leg_flip)
  so E_λ ≅ E_(1/λ) over F(√λ) and E_λ is the −1 twist of E_(1−λ): the generators of the S_3-orbit
  {λ, 1/λ, 1 − λ, …} of lang/LegendreJOrbit act on the curves themselves, which is why the Hasse invariants of
  lang/LegendreHasse, lang/LegendreHasse7 vanish on whole orbits.
    leg_inv, leg_flip
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreSym

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **λ μ = 1: f_λ(λX) = λ^3 f_μ(X).** -/
theorem leg_inv (l m X : R) (h : K.mul l m = K.one) :
    (K.mul (K.mul l X) (K.mul (K.add (K.mul l X) (K.neg K.one)) (K.add (K.mul l X) (K.neg l)))) = K.mul (K.mul l (K.mul l l)) (K.mul X (K.mul (K.add X (K.neg K.one)) (K.add X (K.neg m)))) := by
  have e : (K.mul (K.mul l X) (K.mul (K.add (K.mul l X) (K.neg K.one)) (K.add (K.mul l X) (K.neg l))))
      = K.add (K.mul (K.mul l (K.mul l l)) (K.mul X (K.mul (K.add X (K.neg K.one)) (K.add X (K.neg m)))))
        (K.mul (K.mul (K.mul l l) (K.mul X (K.add X (K.neg K.one)))) (K.add (K.mul l m) (K.neg K.one))) := by
    lib_ring
  rw [e, h]
  lib_ring

/-- **f_λ(1 − X) = −f_(1−λ)(X).** -/
theorem leg_flip (l X : R) :
    (K.mul (K.add K.one (K.neg X)) (K.mul (K.add (K.add K.one (K.neg X)) (K.neg K.one)) (K.add (K.add K.one (K.neg X)) (K.neg l)))) = K.neg (K.mul X (K.mul (K.add X (K.neg K.one)) (K.add X (K.neg (K.add K.one (K.neg l)))))) := by
  lib_ring

end

end LegendreSym

#print axioms LegendreSym.leg_inv
#print axioms LegendreSym.leg_flip
