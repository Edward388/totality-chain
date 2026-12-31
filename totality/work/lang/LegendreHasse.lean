/-
  lang/LegendreHasse — LGL Shimura step E10 (the Hasse invariant of the Legendre family for small p). For
  f(x) = x(x − 1)(x − λ) = x^3 − (1 + λ) x^2 + λ x, the Hasse invariant at p is the coefficient of x^(p−1) in
  f(x)^((p−1)/2), and E_λ is supersingular exactly when it vanishes mod p. We record the expansions:
      p = 3:  coefficient of x^2 in f        = −(1 + λ)                                           (hasse3)
      p = 5:  f^2 = x^6 − 2(1+λ) x^5 + (λ^2 + 4λ + 1) x^4 − 2λ(1+λ) x^3 + λ^2 x^2,                (hasse5)
              so H_5(λ) = λ^2 + 4λ + 1 = Σ_i C(2,i)^2 λ^i
  (the first two Deuring polynomials Σ_i C(m,i)^2 λ^i, m = (p−1)/2).
    hasse3, hasse5
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreHasse

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **p = 3: f = x^3 + H_3 x^2 + λ x with H_3 = −(1 + λ).** -/
theorem hasse3 (l x : R) :
    K.mul x (K.mul (K.add x (K.neg K.one)) (K.add x (K.neg l)))
    = K.add (K.add (K.mul x (K.mul x x)) (K.mul (K.neg (K.add K.one l)) (K.mul x x))) (K.mul l x) := by
  lib_ring

/-- **p = 5: the expansion of f^2, with x^4-coefficient λ^2 + 4λ + 1.** -/
theorem hasse5 (l x : R) :
    K.mul (K.add (K.add (K.mul x (K.mul x x)) (K.neg (K.mul (K.add K.one l) (K.mul x x)))) (K.mul l x)) (K.add (K.add (K.mul x (K.mul x x)) (K.neg (K.mul (K.add K.one l) (K.mul x x)))) (K.mul l x))
    = K.add (K.add (K.add (K.add (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x))))) (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one l)) (K.mul x (K.mul x (K.mul x (K.mul x x)))))))
        (K.mul (K.add (K.add (K.mul l l) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) l)) K.one) (K.mul x (K.mul x (K.mul x x)))))
        (K.neg (K.mul (K.mul (K.add K.one K.one) (K.mul l (K.add K.one l))) (K.mul x (K.mul x x)))))
      (K.mul (K.mul l l) (K.mul x x)) := by
  lib_ring

end

end LegendreHasse

#print axioms LegendreHasse.hasse3
#print axioms LegendreHasse.hasse5
