/-
  lang/AssocTMirror — LGL Shimura step, piece E10 (associativity certificate, tangent case, support). The doubling
  polynomials of lang/TangentHom (tU, tW, dblX, dblY) written as functions on the expressions PL of lang/PolyRefl4,
  with constants PL.cst 1, and their evaluations:
      evalL (plDblX a_2 a_4 X Y w) = dblX (evalL a_2) ...                                     (eval_DblX, ...)
  for the generated modules AssocT* (data/assoc/assoct_gen.py).
    plOne, plTwo, plThree, plFour, plEight, plTU, plTW, plDblX, plDblY, eval_one, eval_two, eval_three, eval_four,
    eval_eight, eval_TU, eval_TW, eval_DblX, eval_DblY
  Lean 4 core plus lang/AssocMirror and lang/TangentHom; proofs by rewriting and rfl, no axioms.
-/
import lang.AssocMirror
import lang.TangentHom

namespace AssocTMirror

open DetChain LibRing ChordHom TangentHom PolyRefl1 PolyRefl2 PolyRefl3 PolyRefl4 AssocMirror

def plOne : PL := PL.cst 1
def plTwo : PL := PL.add (PL.cst 1) (PL.cst 1)
def plThree : PL := PL.add (PL.add (PL.cst 1) (PL.cst 1)) (PL.cst 1)
def plFour : PL := PL.add (PL.add (PL.cst 1) (PL.cst 1)) (PL.add (PL.cst 1) (PL.cst 1))
def plEight : PL := PL.add (PL.add (PL.add (PL.cst 1) (PL.cst 1)) (PL.add (PL.cst 1) (PL.cst 1)))
  (PL.add (PL.add (PL.cst 1) (PL.cst 1)) (PL.add (PL.cst 1) (PL.cst 1)))

def plTU (a2 a4 X w : PL) : PL :=
  PL.add (PL.add (PL.mul plThree (PL.mul X X)) (PL.mul plTwo (PL.mul a2 (PL.mul X (plSq w)))))
    (PL.mul a4 (plSq (plSq w)))

def plTW (Y w : PL) : PL := PL.mul plTwo (PL.mul Y w)

def plDblX (a2 a4 X Y w : PL) : PL :=
  PL.add (PL.add (plSq (plTU a2 a4 X w)) (PL.neg (PL.mul a2 (plSq (plTW Y w))))) (PL.neg (PL.mul plEight (PL.mul X (plSq Y))))

def plDblY (a2 a4 X Y w : PL) : PL :=
  PL.add (PL.mul (plTU a2 a4 X w) (PL.add (PL.mul plFour (PL.mul X (plSq Y))) (PL.neg (plDblX a2 a4 X Y w))))
    (PL.neg (PL.mul plEight (plSq (plSq Y))))

section
variable {R : Type} (K : CRing R) (env : Nat → R)

theorem eval_one : evalL K env plOne = K.one := by
  show K.add K.zero K.one = K.one
  lib_ring

theorem eval_two : evalL K env plTwo = K.add K.one K.one := by
  show K.add (evalL K env plOne) (evalL K env plOne) = K.add K.one K.one
  rw [eval_one K env]

theorem eval_three : evalL K env plThree = K.add (K.add K.one K.one) K.one := by
  show K.add (evalL K env plTwo) (evalL K env plOne) = K.add (K.add K.one K.one) K.one
  rw [eval_two K env, eval_one K env]

theorem eval_four : evalL K env plFour = K.add (K.add K.one K.one) (K.add K.one K.one) := by
  show K.add (evalL K env plTwo) (evalL K env plTwo) = K.add (K.add K.one K.one) (K.add K.one K.one)
  rw [eval_two K env]

theorem eval_eight : evalL K env plEight
    = K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)) := by
  show K.add (evalL K env plFour) (evalL K env plFour)
    = K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one))
  rw [eval_four K env]

theorem eval_TU (a2 a4 X w : PL) :
    evalL K env (plTU a2 a4 X w) = tU K (evalL K env a2) (evalL K env a4) (evalL K env X) (evalL K env w) := by
  show K.add (K.add (K.mul (evalL K env plThree) (K.mul (evalL K env X) (evalL K env X)))
      (K.mul (evalL K env plTwo) (K.mul (evalL K env a2) (K.mul (evalL K env X) (hsq K (evalL K env w))))))
      (K.mul (evalL K env a4) (hsq K (hsq K (evalL K env w)))) = _
  rw [eval_three K env, eval_two K env]
  rfl

theorem eval_TW (Y w : PL) : evalL K env (plTW Y w) = tW K (evalL K env Y) (evalL K env w) := by
  show K.mul (evalL K env plTwo) (K.mul (evalL K env Y) (evalL K env w)) = _
  rw [eval_two K env]
  rfl

theorem eval_DblX (a2 a4 X Y w : PL) :
    evalL K env (plDblX a2 a4 X Y w) = dblX K (evalL K env a2) (evalL K env a4) (evalL K env X) (evalL K env Y) (evalL K env w) := by
  show K.add (K.add (hsq K (evalL K env (plTU a2 a4 X w))) (K.neg (K.mul (evalL K env a2) (hsq K (evalL K env (plTW Y w))))))
      (K.neg (K.mul (evalL K env plEight) (K.mul (evalL K env X) (hsq K (evalL K env Y))))) = _
  rw [eval_TU K env, eval_TW K env, eval_eight K env]
  rfl

theorem eval_DblY (a2 a4 X Y w : PL) :
    evalL K env (plDblY a2 a4 X Y w) = dblY K (evalL K env a2) (evalL K env a4) (evalL K env X) (evalL K env Y) (evalL K env w) := by
  show K.add (K.mul (evalL K env (plTU a2 a4 X w))
      (K.add (K.mul (evalL K env plFour) (K.mul (evalL K env X) (hsq K (evalL K env Y)))) (K.neg (evalL K env (plDblX a2 a4 X Y w)))))
      (K.neg (K.mul (evalL K env plEight) (hsq K (hsq K (evalL K env Y))))) = _
  rw [eval_TU K env, eval_four K env, eval_DblX K env, eval_eight K env]
  rfl

end

end AssocTMirror

#print axioms AssocTMirror.plOne
#print axioms AssocTMirror.plTwo
#print axioms AssocTMirror.plThree
#print axioms AssocTMirror.plFour
#print axioms AssocTMirror.plEight
#print axioms AssocTMirror.plTU
#print axioms AssocTMirror.plTW
#print axioms AssocTMirror.plDblX
#print axioms AssocTMirror.plDblY
#print axioms AssocTMirror.eval_one
#print axioms AssocTMirror.eval_two
#print axioms AssocTMirror.eval_three
#print axioms AssocTMirror.eval_four
#print axioms AssocTMirror.eval_eight
#print axioms AssocTMirror.eval_TU
#print axioms AssocTMirror.eval_TW
#print axioms AssocTMirror.eval_DblX
#print axioms AssocTMirror.eval_DblY
