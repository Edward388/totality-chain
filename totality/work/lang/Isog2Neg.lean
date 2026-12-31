/-
  lang/Isog2Neg — LGL Shimura step E10 (the 2-isogeny commutes with negation and sends E[2] to the kernel of the
  dual). In the weighted coordinates (X0 : Y0 : Z) = (y^2 : x y (b − x^2) : x) of lang/Isog2Map:
      X0(x, −y) = X0(x, y),   Y0(x, −y) = −Y0(x, y)                                                (neg_X, neg_Y)
  so φ(−P) = −φ(P); and a 2-torsion point (e, 0), e ≠ 0, goes to X0 = Y0 = 0, i.e. to (0, 0) on E', which by
  lang/Isog2Ker (applied to E') is the kernel of the dual isogeny                                   (tors_X, tors_Y)
    neg_X, neg_Y, tors_X, tors_Y
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace Isog2Neg

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **X0(−P) = X0(P).** -/
theorem neg_X (y : R) : (K.mul (K.neg y) (K.neg y)) = (K.mul y y) := by
  lib_ring

/-- **Y0(−P) = −Y0(P).** -/
theorem neg_Y (b x y : R) : (K.mul x (K.mul (K.neg y) (K.add b (K.neg (K.mul x x))))) = K.neg (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) := by
  lib_ring

/-- **y = 0 ⇒ X0 = 0.** -/
theorem tors_X (y : R) (h : y = K.zero) : (K.mul y y) = K.zero := by
  rw [h]
  lib_ring

/-- **y = 0 ⇒ Y0 = 0.** -/
theorem tors_Y (b x y : R) (h : y = K.zero) : (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) = K.zero := by
  rw [h]
  lib_ring

end

end Isog2Neg

#print axioms Isog2Neg.neg_X
#print axioms Isog2Neg.neg_Y
#print axioms Isog2Neg.tors_X
#print axioms Isog2Neg.tors_Y
