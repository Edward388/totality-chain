/-
  lang/AddXCongr — LGL Shimura step, piece E10 (a splitting tool for the generated associativity certificates). The
  weighted chord sum plAddX of lang/AssocMirror depends on its chord numerator U and denominator V only through their
  values: if U and V evaluate like u and v then plAddX evaluates like addXUV with u, v in their places (addX_congr). This
  lets a generator replace U, V by literal polynomials before expanding, so the expansion stays small.
    addXUV, addX_congr
  Lean 4 core plus lang/AssocMirror; proofs by rfl and rw, no axioms.
-/
import lang.AssocMirror

namespace AddXCongr

open DetChain PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror

/-- plAddX with the chord numerator u and denominator v given. -/
def addXUV (a2 X1 w1 X2 w2 u v : PL) : PL :=
  PL.add (PL.add (PL.add (plSq u) (PL.neg (PL.mul a2 (plSq (plW w1 w2 v)))))
    (PL.neg (PL.mul (PL.mul X1 (plSq w2)) (plSq v))))
    (PL.neg (PL.mul (PL.mul X2 (plSq w1)) (plSq v)))

/-- **plAddX depends on U, V only through their values.** -/
theorem addX_congr {R : Type} (K : CRing R) (env : Nat → R) (a2 X1 Y1 w1 X2 Y2 w2 u v : PL)
    (hu : evalL K env (plU Y1 w1 Y2 w2) = evalL K env u) (hv : evalL K env (plV X1 w1 X2 w2) = evalL K env v) :
    evalL K env (plAddX a2 X1 Y1 w1 X2 Y2 w2) = evalL K env (addXUV a2 X1 w1 X2 w2 u v) := by
  show K.add (K.add (K.add (K.mul (evalL K env (plU Y1 w1 Y2 w2)) (evalL K env (plU Y1 w1 Y2 w2)))
      (K.neg (K.mul (evalL K env a2) (K.mul (K.mul (K.mul (evalL K env w1) (evalL K env w2)) (evalL K env (plV X1 w1 X2 w2)))
        (K.mul (K.mul (evalL K env w1) (evalL K env w2)) (evalL K env (plV X1 w1 X2 w2)))))))
      (K.neg (K.mul (K.mul (evalL K env X1) (K.mul (evalL K env w2) (evalL K env w2)))
        (K.mul (evalL K env (plV X1 w1 X2 w2)) (evalL K env (plV X1 w1 X2 w2))))))
      (K.neg (K.mul (K.mul (evalL K env X2) (K.mul (evalL K env w1) (evalL K env w1)))
        (K.mul (evalL K env (plV X1 w1 X2 w2)) (evalL K env (plV X1 w1 X2 w2)))))
    = evalL K env (addXUV a2 X1 w1 X2 w2 u v)
  rw [hu, hv]
  rfl

end AddXCongr

#print axioms AddXCongr.addXUV
#print axioms AddXCongr.addX_congr
