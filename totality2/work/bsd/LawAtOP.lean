/-
  bsd/LawAtOP.lean — BSD goal T39F-E1c-4 -3b (the addition law of LawTup9 at (O, P2)): with P1 = O = [0 : 1 : 0]
  and any P2 = [x2 : y2 : z2], over any commutative ring,
    law(O, P2) = y^2 (3 y2 + c z2) (x2, y2, z2),   c = a1 a2 + 3 a3,
  so the law at (O, P2) is P2 up to the scalar y^2 (3 y2 + c z2); it vanishes only where 3 y2 + c z2 = 0 (the
  exceptional line, handled by the second law L6).
    X3_OP, Y3_OP, Z3_OP
  Lean 4 core plus bsd/LawAtO. Proofs by hand (evaluation through the surviving monomials and lib_ring).
-/
import bsd.LawAtO

namespace LawAtOP
open Open.BSDF DetChain LibRing KIExpr LawTup9 EvalZero

/-- **The X entry at (O, P2) is Y1^2 (3 Y2 + c Z2) times the X coordinate of P2.** -/
theorem X3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (tupX3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) x2 := by
  rw [LawAtO.evalO, LawAtO.dropO_X3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul (K.mul K.one x2) (K.mul K.one (K.mul (K.mul K.one z2) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul (K.mul K.one x2) (K.mul (K.mul K.one y2) (K.mul K.one K.one)))))))) = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) x2
  lib_ring

/-- **The Y entry at (O, P2) is Y1^2 (3 Y2 + c Z2) times the Y coordinate of P2.** -/
theorem Y3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (tupY3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) y2 := by
  rw [LawAtO.evalO, LawAtO.dropO_Y3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul (K.mul K.one y2) (K.mul (K.mul K.one z2) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one y2) y2) (K.mul K.one K.one)))))))) = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) y2
  lib_ring

/-- **The Z entry at (O, P2) is Y1^2 (3 Y2 + c Z2) times the Z coordinate of P2.** -/
theorem Z3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (tupZ3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) z2 := by
  rw [LawAtO.evalO, LawAtO.dropO_Z3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one z2) z2) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul (K.mul K.one y2) (K.mul (K.mul K.one z2) K.one)))))))) = K.mul (K.mul (K.mul y y) (K.add (K.mul (ofInt (evI (aρ E) (.c (3)))) y2) (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) z2))) z2
  lib_ring

end LawAtOP

#print axioms LawAtOP.X3_OP
#print axioms LawAtOP.Y3_OP
#print axioms LawAtOP.Z3_OP
