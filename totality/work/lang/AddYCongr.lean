/-
  lang/AddYCongr — LGL Shimura step, piece E10 (splitting tools for the y-coordinates of generated associativity
  certificates). Squares and cubes, the weighted doubling plDblY and the weighted chord sum plAddY of
  lang/AssocMirror and lang/AssocTMirror depend on their pieces only through the values of those pieces:
      sq_congr, cube_congr                     (a ~ b ⇒ a^2 ~ b^2, a^3 ~ b^3)
      dblY_congr                               (plDblY through T_U, X_D and Y^2)
      addY_congr                               (plAddY through U, V^2, V^3, w_2^2, w_2^3 and X of the sum)
  where a ~ b means evalL a = evalL b. A generator may then replace these pieces by literal polynomials before
  expanding (lang/AddXCongr does the same for plAddX).
    dblYL, addYL, sq_congr, cube_congr, dblY_congr, addY_congr
  Lean 4 core plus lang/AssocTMirror; proofs by rfl and rw, no axioms.
-/
import lang.AssocTMirror

namespace AddYCongr

open DetChain PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror AssocTMirror

/-- plDblY with T_U, X_D and Y^2 given. -/
def dblYL (tu xd ysq X : PL) : PL :=
  PL.add (PL.mul tu (PL.add (PL.mul plFour (PL.mul X ysq)) (PL.neg xd))) (PL.neg (PL.mul plEight (plSq ysq)))

/-- plAddY with U, V^2, V^3, w_2^2, w_2^3 and the X of the sum given. -/
def addYL (u v2 v3 t2 t3 xr X1 Y1 : PL) : PL :=
  PL.add (PL.mul u (PL.add (PL.mul (PL.mul X1 t2) v2) (PL.neg xr))) (PL.neg (PL.mul (PL.mul Y1 t3) v3))

section
variable {R : Type} (K : CRing R) (env : Nat → R)

theorem sq_congr (a b : PL) (h : evalL K env a = evalL K env b) : evalL K env (plSq a) = evalL K env (plSq b) := by
  show K.mul (evalL K env a) (evalL K env a) = K.mul (evalL K env b) (evalL K env b)
  rw [h]

theorem cube_congr (a b : PL) (h : evalL K env a = evalL K env b) :
    evalL K env (plCube a) = evalL K env (plCube b) := by
  show K.mul (evalL K env a) (K.mul (evalL K env a) (evalL K env a))
    = K.mul (evalL K env b) (K.mul (evalL K env b) (evalL K env b))
  rw [h]

/-- **plDblY depends on T_U, X_D, Y^2 only through their values.** -/
theorem dblY_congr (a2 a4 X Y w tu xd ysq : PL) (htu : evalL K env (plTU a2 a4 X w) = evalL K env tu)
    (hxd : evalL K env (plDblX a2 a4 X Y w) = evalL K env xd) (hy : evalL K env (plSq Y) = evalL K env ysq) :
    evalL K env (plDblY a2 a4 X Y w) = evalL K env (dblYL tu xd ysq X) := by
  show K.add (K.mul (evalL K env (plTU a2 a4 X w))
      (K.add (K.mul (evalL K env plFour) (K.mul (evalL K env X) (evalL K env (plSq Y))))
        (K.neg (evalL K env (plDblX a2 a4 X Y w)))))
      (K.neg (K.mul (evalL K env plEight) (K.mul (evalL K env (plSq Y)) (evalL K env (plSq Y)))))
    = evalL K env (dblYL tu xd ysq X)
  rw [htu, hxd, hy]
  rfl

/-- **plAddY depends on U, V^2, V^3, w_2^2, w_2^3 and X of the sum only through their values.** -/
theorem addY_congr (a2 X1 Y1 w1 X2 Y2 w2 u v2 v3 t2 t3 xr : PL)
    (hu : evalL K env (plU Y1 w1 Y2 w2) = evalL K env u)
    (hv2 : evalL K env (plSq (plV X1 w1 X2 w2)) = evalL K env v2)
    (hv3 : evalL K env (plCube (plV X1 w1 X2 w2)) = evalL K env v3)
    (ht2 : evalL K env (plSq w2) = evalL K env t2) (ht3 : evalL K env (plCube w2) = evalL K env t3)
    (hx : evalL K env (plAddX a2 X1 Y1 w1 X2 Y2 w2) = evalL K env xr) :
    evalL K env (plAddY a2 X1 Y1 w1 X2 Y2 w2) = evalL K env (addYL u v2 v3 t2 t3 xr X1 Y1) := by
  show K.add (K.mul (evalL K env (plU Y1 w1 Y2 w2))
      (K.add (K.mul (K.mul (evalL K env X1) (evalL K env (plSq w2))) (evalL K env (plSq (plV X1 w1 X2 w2))))
        (K.neg (evalL K env (plAddX a2 X1 Y1 w1 X2 Y2 w2)))))
      (K.neg (K.mul (K.mul (evalL K env Y1) (evalL K env (plCube w2))) (evalL K env (plCube (plV X1 w1 X2 w2)))))
    = evalL K env (addYL u v2 v3 t2 t3 xr X1 Y1)
  rw [hu, hv2, hv3, hx, ht2, ht3]
  rfl

end

end AddYCongr

#print axioms AddYCongr.dblYL
#print axioms AddYCongr.addYL
#print axioms AddYCongr.sq_congr
#print axioms AddYCongr.cube_congr
#print axioms AddYCongr.dblY_congr
#print axioms AddYCongr.addY_congr
