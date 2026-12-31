/-
  lang/Isog2Map — LGL Shimura step E10 (the 2-isogeny with kernel (0, 0)). For E: y^2 = x (x^2 + a x + b) and
  E': Y^2 = X (X^2 + a' X + b') with a' = −2a, b' = a^2 − 4b, the map (x, y) ↦ (X, Y) = (y^2/x^2, y (b − x^2)/x^2),
  written in weighted coordinates (X0 : Y0 : Z) = (y^2 : x y (b − x^2) : x) (X = X0/Z^2, Y = Y0/Z^3), satisfies
      Y0^2 = X0 (X0^2 + a' X0 Z^2 + b' Z^4)                                                       (isog2_on)
  in every commutative ring, given the equation of E; and applying the construction twice gives (a'', b'') = (4a, 16b),
  the curve 2^2-scaled back to E (u = 2 in lang/ChordScale), as for the dual isogeny            (isog2_twice_a, isog2_twice_b)
  The point counts of E and E' agree (lang/Isog2); this is the map behind it.
    isog2_on, isog2_twice_a, isog2_twice_b
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace Isog2Map

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **the 2-isogeny lands on E'.** -/
theorem isog2_on (a b x y : R) (hy : K.mul y y = K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) :
    K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) = (K.mul (K.mul y y) (K.add (K.add (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.mul (K.mul y y) (K.mul x x)))) (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.mul (K.mul x x) (K.mul x x))))) := by
  have e1 : K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) = K.mul (K.mul y y) (K.mul (K.mul x x) (K.mul (K.add b (K.neg (K.mul x x))) (K.add b (K.neg (K.mul x x))))) := by lib_ring
  have e2 : (K.mul (K.mul y y) (K.add (K.add (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.mul (K.mul y y) (K.mul x x)))) (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.mul (K.mul x x) (K.mul x x))))) = K.mul (K.mul y y) (K.add (K.add (K.mul (K.mul y y) (K.mul y y)) (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.mul (K.mul y y) (K.mul x x)))) (K.mul (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b))) (K.mul (K.mul x x) (K.mul x x)))) := by
    lib_ring
  rw [e1, e2, hy]
  lib_ring

/-- **a'' = 4a.** -/
theorem isog2_twice_a (a : R) : K.neg (K.mul (K.add K.one K.one) (K.neg (K.mul (K.add K.one K.one) a))) = K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) a := by
  lib_ring

/-- **b'' = 16b.** -/
theorem isog2_twice_b (a b : R) :
    K.add (K.mul (K.neg (K.mul (K.add K.one K.one) a)) (K.neg (K.mul (K.add K.one K.one) a))) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.mul a a) (K.neg (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) b)))))
    = K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.add (K.add K.one K.one) K.one) K.one)) b := by
  lib_ring

end

end Isog2Map

#print axioms Isog2Map.isog2_on
#print axioms Isog2Map.isog2_twice_a
#print axioms Isog2Map.isog2_twice_b
