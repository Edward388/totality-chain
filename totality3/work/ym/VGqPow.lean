/-
  ym/VGqPow — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, first piece): the terms of the Boole-8 head
  as single powers of Z, so that the head is a polynomial in (Z-powers with exponents linear in a):
      gq_pow     G_r = P3(p₀, p₁, p₂)(r) · Z^{2a·r + r²}          (G = VPairBoole.Gq: w^r Z^{r²} with w = Z^{2a})
      gq_shift   G_{n+r} = P3(r + n) · Z^{2a·(n+r) + (n+r)²}
  Lean 4 core only, no axioms.
-/
import ym.VPairBoole

namespace VGqPow

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- **G_r as one power of Z** -/
theorem gq_pow (Z A B : R) (a r : Nat) :
    VPairBoole.Gq K Z A B a r
      = K.mul (VPairRem.P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
          (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B) r) (pwR K Z (2 * a * r + r * r)) := by
  unfold VPairBoole.Gq R2aDiff.gq
  rw [GKS.pwR_add K Z (2 * a * r) (r * r), VPairG.pwR_mulN K Z (2 * a) r]

/-- **the shifted terms** -/
theorem gq_shift (Z A B : R) (a n r : Nat) :
    VPairBoole.Gq K Z A B a (n + r)
      = K.mul (VPairRem.P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
          (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B) (n + r))
          (pwR K Z (2 * a * (n + r) + (n + r) * (n + r))) :=
  gq_pow K Z A B a (n + r)

end VGqPow

#print axioms VGqPow.gq_pow
#print axioms VGqPow.gq_shift
