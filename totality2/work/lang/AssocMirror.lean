/-
  lang/AssocMirror — LGL Shimura step, piece E10 (associativity certificate, support). The chord-sum polynomials of
  lang/ChordHom (hsq, hcube, hU, hV, hW, addX, addY) and the cubic gc of lang/ChordThird written as functions on the
  expressions PL of lang/PolyRefl4, with evaluation equal to the original functions by definition:
      evalL (plAddX a_2 X_1 Y_1 w_1 X_2 Y_2 w_2) = addX (evalL a_2) ...                          (eval_addX, ...)
  so that identities checked on PL by lang/PolyRefl4.refl_lit (generated modules Assoc*, data/assoc/assoc_gen.py) are
  identities between the chord-sum polynomials.
    plSq, plCube, plU, plV, plW, plAddX, plAddY, plF, eval_sq, eval_cube, eval_U, eval_V, eval_W, eval_addX, eval_addY,
    eval_F, env9
  Lean 4 core plus lang/PolyRefl4 and lang/ChordHom; proofs by rfl (definitional unfolding), no axioms.
-/
import lang.PolyRefl4
import lang.ChordHom

namespace AssocMirror

open DetChain LibRing ChordThird ChordPoint ChordHom PolyRefl1 PolyRefl2 PolyRefl3 PolyRefl4

def plSq (a : PL) : PL := PL.mul a a
def plCube (a : PL) : PL := PL.mul a (PL.mul a a)
def plU (Y1 w1 Y2 w2 : PL) : PL := PL.add (PL.mul Y1 (plCube w2)) (PL.neg (PL.mul Y2 (plCube w1)))
def plV (X1 w1 X2 w2 : PL) : PL := PL.add (PL.mul X1 (plSq w2)) (PL.neg (PL.mul X2 (plSq w1)))
def plW (w1 w2 V : PL) : PL := PL.mul (PL.mul w1 w2) V

def plAddX (a2 X1 Y1 w1 X2 Y2 w2 : PL) : PL :=
  PL.add (PL.add (PL.add (plSq (plU Y1 w1 Y2 w2)) (PL.neg (PL.mul a2 (plSq (plW w1 w2 (plV X1 w1 X2 w2))))))
    (PL.neg (PL.mul (PL.mul X1 (plSq w2)) (plSq (plV X1 w1 X2 w2)))))
    (PL.neg (PL.mul (PL.mul X2 (plSq w1)) (plSq (plV X1 w1 X2 w2))))

def plAddY (a2 X1 Y1 w1 X2 Y2 w2 : PL) : PL :=
  PL.add (PL.mul (plU Y1 w1 Y2 w2)
      (PL.add (PL.mul (PL.mul X1 (plSq w2)) (plSq (plV X1 w1 X2 w2))) (PL.neg (plAddX a2 X1 Y1 w1 X2 Y2 w2))))
    (PL.neg (PL.mul (PL.mul Y1 (plCube w2)) (plCube (plV X1 w1 X2 w2))))

/-- the cubic x^3 + p x^2 + q x + r. -/
def plF (p q r x : PL) : PL := PL.add (PL.add (PL.add (PL.mul x (PL.mul x x)) (PL.mul p (PL.mul x x))) (PL.mul q x)) r

section
variable {R : Type} (K : CRing R) (env : Nat → R)

theorem eval_sq (a : PL) : evalL K env (plSq a) = hsq K (evalL K env a) := rfl
theorem eval_cube (a : PL) : evalL K env (plCube a) = hcube K (evalL K env a) := rfl
theorem eval_U (Y1 w1 Y2 w2 : PL) :
    evalL K env (plU Y1 w1 Y2 w2) = hU K (evalL K env Y1) (evalL K env w1) (evalL K env Y2) (evalL K env w2) := rfl
theorem eval_V (X1 w1 X2 w2 : PL) :
    evalL K env (plV X1 w1 X2 w2) = hV K (evalL K env X1) (evalL K env w1) (evalL K env X2) (evalL K env w2) := rfl
theorem eval_W (w1 w2 V : PL) : evalL K env (plW w1 w2 V) = hW K (evalL K env w1) (evalL K env w2) (evalL K env V) := rfl
theorem eval_addX (a2 X1 Y1 w1 X2 Y2 w2 : PL) :
    evalL K env (plAddX a2 X1 Y1 w1 X2 Y2 w2) = addX K (evalL K env a2) (evalL K env X1) (evalL K env Y1)
      (evalL K env w1) (evalL K env X2) (evalL K env Y2) (evalL K env w2) := rfl
theorem eval_addY (a2 X1 Y1 w1 X2 Y2 w2 : PL) :
    evalL K env (plAddY a2 X1 Y1 w1 X2 Y2 w2) = addY K (evalL K env a2) (evalL K env X1) (evalL K env Y1)
      (evalL K env w1) (evalL K env X2) (evalL K env Y2) (evalL K env w2) := rfl
theorem eval_F (p q r x : PL) :
    evalL K env (plF p q r x) = gc K (evalL K env p) (evalL K env q) (evalL K env r) (evalL K env x) := rfl

end

/-- the environment x1 x2 x3 y1 y2 y3 a2 a4 a6. -/
def env9 {R : Type} (K : CRing R) (x1 x2 x3 y1 y2 y3 a2 a4 a6 : R) : Nat → R
  | 0 => x1
  | 1 => x2
  | 2 => x3
  | 3 => y1
  | 4 => y2
  | 5 => y3
  | 6 => a2
  | 7 => a4
  | 8 => a6
  | _ + 9 => K.zero

end AssocMirror

#print axioms AssocMirror.plSq
#print axioms AssocMirror.plCube
#print axioms AssocMirror.plU
#print axioms AssocMirror.plV
#print axioms AssocMirror.plW
#print axioms AssocMirror.plAddX
#print axioms AssocMirror.plAddY
#print axioms AssocMirror.plF
#print axioms AssocMirror.eval_sq
#print axioms AssocMirror.eval_cube
#print axioms AssocMirror.eval_U
#print axioms AssocMirror.eval_V
#print axioms AssocMirror.eval_W
#print axioms AssocMirror.eval_addX
#print axioms AssocMirror.eval_addY
#print axioms AssocMirror.eval_F
#print axioms AssocMirror.env9
