/-
  bsd/Law6AtO2.lean — BSD goal T39F-E1c-4 -3b (the second addition law L6 = bsd/LawTup6 at (P1, O)): at
  P2 = O = [0 : 1 : 0] each entry of L6 keeps a single monomial (bsd/EvalZero), and over any commutative ring
    L6(P1, O) = y^2 z1 (x1, y1, z1).
  For an affine P1 (z1 = 1) and O = [0 : 1 : 0] (y = 1) this is P1, not zero: the (affine, O) branch of the
  common-zero step needs L6 alone (with bsd/LawAt6O for (O, affine) and bsd/LawAtO for (O, O)).
    zO2, za_O2, evalO2            the zero pattern of O in the second point and evaluation through it
    drop_X3, drop_Y3, drop_Z3     the surviving monomial (by evaluation)
    X3_PO, Y3_PO, Z3_PO           the values
  Lean 4 core plus bsd/EvalZero, bsd/LawTup6/T. Proofs by hand.
-/
import bsd.EvalZero
import bsd.LawTup6.T

namespace Law6AtO2
open Open.BSDF DetChain LibRing KIExpr EvalZero

/-- The zero pattern of O = [0 : 1 : 0] in the second point. -/
def zO2 : List Bool := [false, false, false, true, false, true]

theorem za_O2 {R : Type} (K : CRing R) (x1 y1 z1 y : R) : ZeroAt K zO2 [x1, y1, z1, K.zero, y, K.zero] :=
  And.intro (fun h => Bool.noConfusion h) (And.intro (fun h => Bool.noConfusion h)
    (And.intro (fun h => Bool.noConfusion h) (And.intro (fun _ => rfl)
      (And.intro (fun h => Bool.noConfusion h) (And.intro (fun _ => rfl) True.intro)))))

/-- **Evaluation at P2 = O sees only the monomials free of X2 and Z2.** -/
theorem evalO2 {R : Type} (K : CRing R) (ofInt : Int → R) (p : IPoly) (x1 y1 z1 y : R) :
    evalG K.add K.mul K.zero K.one ofInt p [x1, y1, z1, K.zero, y, K.zero]
      = evalG K.add K.mul K.zero K.one ofInt (dropZ zO2 p) [x1, y1, z1, K.zero, y, K.zero] :=
  eval_drop K ofInt zO2 _ (za_O2 K x1 y1 z1 y) p

/-- The X3 entry of L6 at P2 = O keeps one monomial. -/
theorem drop_X3 (E : WCurve) : dropZ zO2 (LawTup6.tupX3 E) = [(evI (LawTup6.aρ E) (.c (1)), [1,0,1,0,2,0])] := rfl

/-- **The X entry of L6 at (P1, O) is y^2 z1 times the X coordinate of P1.** -/
theorem X3_PO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (x1 y1 z1 y : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupX3 E) [x1, y1, z1, K.zero, y, K.zero]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) x1 := by
  rw [evalO2, drop_X3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul (K.mul K.one x1) (K.mul K.one (K.mul (K.mul K.one z1) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) x1
  lib_ring

/-- The Y3 entry of L6 at P2 = O keeps one monomial. -/
theorem drop_Y3 (E : WCurve) : dropZ zO2 (LawTup6.tupY3 E) = [(evI (LawTup6.aρ E) (.c (1)), [0,1,1,0,2,0])] := rfl

/-- **The Y entry of L6 at (P1, O) is y^2 z1 times the Y coordinate of P1.** -/
theorem Y3_PO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (x1 y1 z1 y : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupY3 E) [x1, y1, z1, K.zero, y, K.zero]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) y1 := by
  rw [evalO2, drop_Y3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul K.one (K.mul (K.mul K.one y1) (K.mul (K.mul K.one z1) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) y1
  lib_ring

/-- The Z3 entry of L6 at P2 = O keeps one monomial. -/
theorem drop_Z3 (E : WCurve) : dropZ zO2 (LawTup6.tupZ3 E) = [(evI (LawTup6.aρ E) (.c (1)), [0,0,2,0,2,0])] := rfl

/-- **The Z entry of L6 at (P1, O) is y^2 z1 times the Z coordinate of P1.** -/
theorem Z3_PO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) (x1 y1 z1 y : R) :
    evalG K.add K.mul K.zero K.one ofInt (LawTup6.tupZ3 E) [x1, y1, z1, K.zero, y, K.zero]
      = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) z1 := by
  rw [evalO2, drop_Z3]
  show (K.add K.zero (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one z1) z1) (K.mul K.one (K.mul (K.mul (K.mul K.one y) y) (K.mul K.one K.one)))))))) = K.mul (K.mul (K.mul (ofInt (evI (LawTup6.aρ E) (.c (1)))) (K.mul y y)) z1) z1
  lib_ring

end Law6AtO2

#print axioms Law6AtO2.zO2
#print axioms Law6AtO2.za_O2
#print axioms Law6AtO2.evalO2
#print axioms Law6AtO2.drop_X3
#print axioms Law6AtO2.X3_PO
#print axioms Law6AtO2.drop_Y3
#print axioms Law6AtO2.Y3_PO
#print axioms Law6AtO2.drop_Z3
#print axioms Law6AtO2.Z3_PO
