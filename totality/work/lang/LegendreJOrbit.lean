/-
  lang/LegendreJOrbit — LGL Shimura step E10 (the j-invariant of the Legendre family separates S_3-orbits). With
  N(λ) = (λ² − λ + 1)³ and D(λ) = λ²(λ − 1)² (j(λ) = 256 N(λ)/D(λ), lang/LegendreJ), the cross difference factors
  over the six elements of the S_3-orbit of λ:
      N(λ) D(μ) − N(μ) D(λ) = (μ − λ)(λ + μ − 1)(λμ − 1)(μ − λμ − 1)(λμ − μ − λ)(λμ − λ + 1)       (jorb)
  i.e. j(λ) = j(μ) (with D(λ), D(μ) invertible) exactly when μ ∈ {λ, 1 − λ, 1/λ, 1/(1 − λ), λ/(λ − 1), (λ − 1)/λ}
  up to the vanishing of one factor: the j-line is the quotient of the λ-line by S_3. The factorisation was found by
  exact polynomial arithmetic in Python before the proof.
    nJ, dJ, jorb
  Lean 4 core plus lib/RingTac; proof by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreJOrbit

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- N(λ) = (λ² − λ + 1)³. -/
def nJ (l : R) : R :=
  let q := K.add (K.add (K.mul l l) (K.neg l)) K.one
  K.mul q (K.mul q q)

/-- D(λ) = λ² (λ − 1)². -/
def dJ (l : R) : R :=
  let r := K.add l (K.neg K.one)
  K.mul (K.mul l l) (K.mul r r)

/-- **N(λ) D(μ) − N(μ) D(λ) is the product over the S_3-orbit.** -/
theorem jorb (l m : R) :
    K.add (K.mul (nJ K l) (dJ K m)) (K.neg (K.mul (nJ K m) (dJ K l)))
      = K.mul (K.mul (K.mul (K.add m (K.neg l)) (K.add (K.add l m) (K.neg K.one)))
          (K.add (K.mul l m) (K.neg K.one)))
        (K.mul (K.mul (K.add (K.add m (K.neg (K.mul l m))) (K.neg K.one))
          (K.add (K.add (K.mul l m) (K.neg m)) (K.neg l)))
          (K.add (K.add (K.mul l m) (K.neg l)) K.one)) := by
  show K.add (K.mul (K.mul (K.add (K.add (K.mul l l) (K.neg l)) K.one) (K.mul (K.add (K.add (K.mul l l) (K.neg l)) K.one)
      (K.add (K.add (K.mul l l) (K.neg l)) K.one))) (K.mul (K.mul m m) (K.mul (K.add m (K.neg K.one)) (K.add m (K.neg K.one)))))
      (K.neg (K.mul (K.mul (K.add (K.add (K.mul m m) (K.neg m)) K.one) (K.mul (K.add (K.add (K.mul m m) (K.neg m)) K.one)
      (K.add (K.add (K.mul m m) (K.neg m)) K.one))) (K.mul (K.mul l l) (K.mul (K.add l (K.neg K.one)) (K.add l (K.neg K.one))))))
      = _
  lib_ring

end

end LegendreJOrbit

#print axioms LegendreJOrbit.nJ
#print axioms LegendreJOrbit.dJ
#print axioms LegendreJOrbit.jorb
