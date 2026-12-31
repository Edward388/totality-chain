/-
  lang/LegendreHasse7 — LGL Shimura step E10 (the Hasse invariant of the Legendre family at p = 7). For
  f(x) = x^3 + a x^2 + b x the cube expands as
      f^3 = x^9 + 3a x^8 + (3a^2 + 3b) x^7 + (a^3 + 6ab) x^6 + (3a^2 b + 3b^2) x^5 + 3ab^2 x^4 + b^3 x^3   (cube_exp)
  and on the Legendre family (a = −(1 + λ), b = λ) the x^6-coefficient is
      a^3 + 6ab = −(1 + 9λ + 9λ^2 + λ^3) = −Σ_i C(3,i)^2 λ^i                                     (hasse7)
  the third Deuring polynomial, continuing lang/LegendreHasse (p = 3, 5).
    cube_exp, hasse7
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace LegendreHasse7

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **the expansion of (x^3 + a x^2 + b x)^3.** -/
theorem cube_exp (a b x : R) : K.mul (K.add (K.add (K.mul x (K.mul x x)) (K.mul a (K.mul x x))) (K.mul b x)) (K.mul (K.add (K.add (K.mul x (K.mul x x)) (K.mul a (K.mul x x))) (K.mul b x)) (K.add (K.add (K.mul x (K.mul x x)) (K.mul a (K.mul x x))) (K.mul b x))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x)))))))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) a) (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x))))))))) (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a a)) (K.mul (K.add (K.add K.one K.one) K.one) b)) (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x)))))))) (K.mul (K.add (K.mul a (K.mul a a)) (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul a b))) (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x))))))) (K.mul (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul a a) b)) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul b b))) (K.mul x (K.mul x (K.mul x (K.mul x x)))))) (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a (K.mul b b))) (K.mul x (K.mul x (K.mul x x))))) (K.mul (K.mul b (K.mul b b)) (K.mul x (K.mul x x)))) := by
  lib_ring

/-- **on the Legendre family the x^6-coefficient is −(1 + 9λ + 9λ^2 + λ^3).** -/
theorem hasse7 (l : R) :
    K.add (K.mul (K.neg (K.add K.one l)) (K.mul (K.neg (K.add K.one l)) (K.neg (K.add K.one l))))
      (K.mul (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) (K.mul (K.neg (K.add K.one l)) l))
    = K.neg (K.add (K.add (K.add K.one (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) l)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) K.one) K.one) (K.mul l l))) (K.mul l (K.mul l l))) := by
  lib_ring

end

end LegendreHasse7

#print axioms LegendreHasse7.cube_exp
#print axioms LegendreHasse7.hasse7
