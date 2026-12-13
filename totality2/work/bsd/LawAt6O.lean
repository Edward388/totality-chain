/-
  bsd/LawAt6O.lean — BSD goal T39F-E1c-4 -3b (the second addition law L6 = bsd/LawTup6 at (O, P2)): at
  P1 = O = [0 : 1 : 0] each entry of L6 keeps a single monomial (bsd/EvalZero), and over any commutative ring
    L6(O, P2) = −y^2 z2 (x2, y2, z2).
  For an affine P2 (z2 = 1) and O = [0 : 1 : 0] (y = 1) this is −P2, which is not zero: the (O, affine) branch of
  the common-zero step needs L6 alone, and the (O, O) branch is LawAtO.Y3_OO.
    drop_X3, drop_Y3, drop_Z3     the surviving monomial (by evaluation)
    X3_OP, Y3_OP, Z3_OP           the values
  Lean 4 core plus bsd/LawAtO (zO, evalO), bsd/LawTup6/T. Proofs by hand.
-/
import bsd.LawAtO
import bsd.LawTup6.T

namespace LawAt6O
open Open.BSDF DetChain LibRing KIExpr EvalZero

/-- The X3 entry of L6 at P1 = O keeps one monomial. -/
theorem drop_X3 (E : WCurve) : dropZ LawAtO.zO (LawTup6.tupX3 E) = [(evI (LawTup6.aρ E) (.c (-1)), [0,2,0,1,0,1])] := rfl

/-- **The X entry of L6 at (O, P2) is −y^2 z2 times the X coordinate of P2.** -/
theorem X3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupX3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) x2 := by
  rw [LawAtO.evalO, drop_X3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul (K.mul K.one x2) (K.mul K.one (K.mul (K.mul K.one z2) K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) x2
  lib_ring

/-- The Y3 entry of L6 at P1 = O keeps one monomial. -/
theorem drop_Y3 (E : WCurve) : dropZ LawAtO.zO (LawTup6.tupY3 E) = [(evI (LawTup6.aρ E) (.c (-1)), [0,2,0,0,1,1])] := rfl

/-- **The Y entry of L6 at (O, P2) is −y^2 z2 times the Y coordinate of P2.** -/
theorem Y3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupY3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) y2 := by
  rw [LawAtO.evalO, drop_Y3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul (K.mul K.one y2) (K.mul (K.mul K.one z2) K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) y2
  lib_ring

/-- The Z3 entry of L6 at P1 = O keeps one monomial. -/
theorem drop_Z3 (E : WCurve) : dropZ LawAtO.zO (LawTup6.tupZ3 E) = [(evI (LawTup6.aρ E) (.c (-1)), [0,2,0,0,0,2])] := rfl

/-- **The Z entry of L6 at (O, P2) is −y^2 z2 times the Z coordinate of P2.** -/
theorem Z3_OP {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (y x2 y2 z2 : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupZ3 E) [K.zero, y, K.zero, x2, y2, z2]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) z2 := by
  rw [LawAtO.evalO, drop_Z3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one z2) z2) K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (-1)))) (K.mul y y)) z2) z2
  lib_ring

end LawAt6O

#print axioms LawAt6O.drop_X3
#print axioms LawAt6O.X3_OP
#print axioms LawAt6O.drop_Y3
#print axioms LawAt6O.Y3_OP
#print axioms LawAt6O.drop_Z3
#print axioms LawAt6O.Z3_OP
