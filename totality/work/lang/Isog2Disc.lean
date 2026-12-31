/-
  lang/Isog2Disc — LGL Shimura step E10 (discriminants under the 2-isogeny of lang/Isog2Map). For the cubic
  x (x^2 + a x + b), whose discriminant is D(a, b) = b^2 (a^2 − 4b), and the 2-isogenous (a', b') = (−2a, a^2 − 4b):
      D(a', b') = 16 b (a^2 − 4b)^2                                                                 (disc_isog)
      D(a, b) · D(a', b') = 16 (b (a^2 − 4b))^3                                                     (disc_prod)
  so E is smooth exactly when E' is (D and D' have the same prime factors b, a^2 − 4b), the bad primes of the two
  curves agree, and the product of the two discriminants is 16 times a cube.
    disc_isog, cube, disc_prod
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace Isog2Disc

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **D(a', b') = 16 b (a^2 − 4b)^2.** -/
theorem disc_isog (a b : R) : (K.mul (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))) (K.add (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.neg (K.mul (K.add K.one K.one) a))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))))))) = K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.add (K.add K.one K.one) K.one) K.one)) (K.mul b (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))))) := by
  lib_ring

/-- the cube regrouping on atoms. -/
theorem cube (s b d : R) :
    K.mul (K.mul (K.mul b b) d) (K.mul s (K.mul b (K.mul d d))) = K.mul s (K.mul (K.mul b d) (K.mul (K.mul b d) (K.mul b d))) := by
  lib_ring

/-- **D(a, b) D(a', b') = 16 (b (a^2 − 4b))^3.** -/
theorem disc_prod (a b : R) :
    K.mul (K.mul (K.mul b b) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))) (K.mul (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))) (K.add (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.neg (K.mul (K.add K.one K.one) a))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))))))) = K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.add (K.add K.one K.one) K.one) K.one)) (K.mul (K.mul b (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))) (K.mul (K.mul b (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))) (K.mul b (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))))) := by
  rw [disc_isog K a b]
  exact cube K _ b _

end

end Isog2Disc

#print axioms Isog2Disc.disc_isog
#print axioms Isog2Disc.cube
#print axioms Isog2Disc.disc_prod
