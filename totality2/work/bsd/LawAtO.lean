/-
  bsd/LawAtO.lean — BSD goal T39F-E1c-4 -3b (the addition law of LawTup9 at O): at P1 = O = [0 : 1 : 0] only the
  monomials of the tuple in Y1 alone survive (bsd/EvalZero), so
    law(O, P2) = Y1^2 (3 Y2 + (a1 a2 + 3 a3) Z2) (X2, Y2, Z2),
  and at (O, O) the value is (0, 3, 0) times ofInt-units: the Y entry is the integer 3, so the law does not vanish
  at (O, O) over any ring where 3 is not zero. This closes the (O, O) branch of the common-zero step -3.
    zO                 the zero pattern of O in the first point
    dropO_X3, …        the surviving monomials (by evaluation)
    za_O               O's coordinates X1 = Z1 = 0
    evalO              evaluation at P1 = O through the surviving monomials (any commutative ring)
    X3_OO, Y3_OO, Z3_OO    the values at (O, O)
  Lean 4 core plus bsd/LawTup9/T, bsd/EvalZero. Proofs by hand.
-/
import bsd.LawTup9.T
import bsd.EvalZero

namespace LawAtO
open Open.BSDF DetChain LibRing KIExpr LawTup9 EvalZero

/-- The zero pattern of O = [0 : 1 : 0] in the first point. -/
def zO : List Bool := [true, false, true]

/-- The X3 entry at P1 = O keeps only the monomials in Y1 alone. -/
theorem dropO_X3 (E : WCurve) : dropZ zO (tupX3 E) = [(evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))), [0,2,0,1,0,1]), (evI (aρ E) (.c (3)), [0,2,0,1,1,0])] := rfl

/-- The Y3 entry at P1 = O keeps only the monomials in Y1 alone. -/
theorem dropO_Y3 (E : WCurve) : dropZ zO (tupY3 E) = [(evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))), [0,2,0,0,1,1]), (evI (aρ E) (.c (3)), [0,2,0,0,2,0])] := rfl

/-- The Z3 entry at P1 = O keeps only the monomials in Y1 alone. -/
theorem dropO_Z3 (E : WCurve) : dropZ zO (tupZ3 E) = [(evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))), [0,2,0,0,0,2]), (evI (aρ E) (.c (3)), [0,2,0,0,1,1])] := rfl

theorem za_O {R : Type} (K : CRing R) (y : R) (xs : List R) : ZeroAt K zO (K.zero :: y :: K.zero :: xs) :=
  And.intro (fun _ => rfl) (And.intro (fun h => Bool.noConfusion h) (And.intro (fun _ => rfl) True.intro))

/-- **Evaluation at P1 = O sees only the monomials in Y1 alone.** -/
theorem evalO {R : Type} (K : CRing R) (ofInt : Int → R) (p : IPoly) (y : R) (xs : List R) :
    evalG K.add K.mul K.zero K.one ofInt p (K.zero :: y :: K.zero :: xs)
      = evalG K.add K.mul K.zero K.one ofInt (dropZ zO p) (K.zero :: y :: K.zero :: xs) :=
  eval_drop K ofInt zO _ (za_O K y xs) p

/-- **The X entry at (O, O) is zero.** -/
theorem X3_OO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) :
    evalG K.add K.mul K.zero K.one ofInt (tupX3 E) [K.zero, K.one, K.zero, K.zero, K.one, K.zero] = K.zero := by
  rw [evalO, dropO_X3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul (K.mul K.one K.zero) (K.mul K.one (K.mul (K.mul K.one K.zero) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul (K.mul K.one K.zero) (K.mul (K.mul K.one K.one) (K.mul K.one K.one)))))))) = K.zero
  lib_ring

/-- **The Y entry at (O, O) is the integer 3.** -/
theorem Y3_OO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) :
    evalG K.add K.mul K.zero K.one ofInt (tupY3 E) [K.zero, K.one, K.zero, K.zero, K.one, K.zero]
      = ofInt (evI (aρ E) (.c (3))) := by
  rw [evalO, dropO_Y3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.zero) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one K.one)))))))) = _
  lib_ring

/-- **The Z entry at (O, O) is zero.** -/
theorem Z3_OO {R : Type} (K : CRing R) (ofInt : Int → R) (E : WCurve) :
    evalG K.add K.mul K.zero K.one ofInt (tupZ3 E) [K.zero, K.one, K.zero, K.zero, K.one, K.zero] = K.zero := by
  rw [evalO, dropO_Z3]
  show (K.add (K.add K.zero (K.mul (ofInt (evI (aρ E) (.add (.mul (.mul (.c (1)) (.v 0)) (.v 1)) (.mul (.c (3)) (.v 2))))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul K.one (K.mul K.one (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.one)))))))) (K.mul (ofInt (evI (aρ E) (.c (3)))) (K.mul K.one (K.mul (K.mul (K.mul K.one K.one) K.one) (K.mul K.one (K.mul K.one (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.zero) K.one)))))))) = K.zero
  lib_ring

end LawAtO

#print axioms LawAtO.zO
#print axioms LawAtO.dropO_X3
#print axioms LawAtO.dropO_Y3
#print axioms LawAtO.dropO_Z3
#print axioms LawAtO.za_O
#print axioms LawAtO.evalO
#print axioms LawAtO.X3_OO
#print axioms LawAtO.Y3_OO
#print axioms LawAtO.Z3_OO
