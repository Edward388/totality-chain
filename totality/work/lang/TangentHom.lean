/-
  lang/TangentHom — LGL Shimura step, piece E10 (doubling in weighted coordinates). For a point (X, Y, w) standing for
  (X v^2, Y v^3) with v w = 1, the doubled point of lang/TangentPoint is given by polynomials without division:
      dU = 3 X^2 + 2 a_2 X w^2 + a_4 w^4,   dW = 2 Y w,
      X_D = dU^2 − a_2 dW^2 − 8 X Y^2,   Y_D = dU (4 X Y^2 − X_D) − 8 Y^4                         (dblX, dblY)
  and if e (2 y) = 1 then v^4 e is the inverse of dW and the doubled point is (X_D (v^4 e)^2, Y_D (v^4 e)^3)
                                                                                           (thom_w, thom_x, thom_y)
  The weighted chord sums of lang/ChordHom then cover (2P) + R and P + (P + R) (the tangent case of associativity).
    tU, tW, dblX, dblY, kT, thom_w, thom_x, thom_y
  Lean 4 core plus lang/ChordHom and lang/TangentPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordHom
import lang.TangentPoint

namespace TangentHom

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom TangentThird TangentPoint

section
variable {R : Type} (K : CRing R)

def tU (a2 a4 X w : R) : R :=
  K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul X X)) (K.mul (K.add K.one K.one) (K.mul a2 (K.mul X (hsq K w)))))
    (K.mul a4 (hsq K (hsq K w)))

def tW (Y w : R) : R := K.mul (K.add K.one K.one) (K.mul Y w)

/-- X of the doubled point. -/
def dblX (a2 a4 X Y w : R) : R :=
  K.add (K.add (hsq K (tU K a2 a4 X w)) (K.neg (K.mul a2 (hsq K (tW K Y w)))))
    (K.neg (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)))
      (K.mul X (hsq K Y))))

/-- Y of the doubled point. -/
def dblY (a2 a4 X Y w : R) : R :=
  K.add (K.mul (tU K a2 a4 X w)
      (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul X (hsq K Y))) (K.neg (dblX K a2 a4 X Y w))))
    (K.neg (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add (K.add K.one K.one) (K.add K.one K.one)))
      (hsq K (hsq K Y))))

theorem kT (a2 a4 X w v : R) (h : K.mul v w = K.one) :
    K.mul (tU K a2 a4 X w) (hsq K (hsq K v)) = dg K a2 a4 (K.mul X (hsq K v)) := by
  have e : K.mul (tU K a2 a4 X w) (hsq K (hsq K v))
      = K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul X (hsq K v)) (K.mul X (hsq K v))))
          (K.mul (K.add K.one K.one) (K.mul a2 (K.mul (K.mul X (hsq K v)) (hsq K (K.mul v w))))))
          (K.mul a4 (hsq K (hsq K (K.mul v w)))) := by
    unfold tU hsq
    lib_ring
  rw [e, h]
  unfold dg hsq
  lib_ring

/-- **v^4 e is the inverse of dW.** -/
theorem thom_w (Y w v e : R) (h : K.mul v w = K.one)
    (he : K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))) = K.one) :
    K.mul (tW K Y w) (K.mul (hsq K (hsq K v)) e) = K.one := by
  have e1 : K.mul (tW K Y w) (K.mul (hsq K (hsq K v)) e)
      = K.mul (K.mul v w) (K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v)))) := by
    unfold tW hsq hcube
    lib_ring
  rw [e1, h, he]
  lib_ring

/-- **x of the doubled point is X_D (v^4 e)^2.** -/
theorem thom_x (a2 a4 X Y w v e : R) (h : K.mul v w = K.one)
    (he : K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))) = K.one) :
    x3t K (pp K a2 (tslope K a2 a4 (K.mul X (hsq K v)) e)) (K.mul X (hsq K v))
      = K.mul (dblX K a2 a4 X Y w) (hsq K (K.mul (hsq K (hsq K v)) e)) := by
  have e1 : K.mul (dblX K a2 a4 X Y w) (hsq K (K.mul (hsq K (hsq K v)) e))
      = K.add (K.add (hsq K (K.mul (K.mul (tU K a2 a4 X w) (hsq K (hsq K v))) e))
          (K.neg (K.mul a2 (hsq K (K.mul (tW K Y w) (K.mul (hsq K (hsq K v)) e))))))
          (K.neg (K.mul (K.add (K.mul X (hsq K v)) (K.mul X (hsq K v)))
            (hsq K (K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))))))) := by
    unfold dblX hsq hcube
    lib_ring
  rw [e1, kT K a2 a4 X w v h, thom_w K Y w v e h he, he]
  unfold x3t pp tslope hsq
  lib_ring

/-- **y of the doubled point is Y_D (v^4 e)^3.** -/
theorem thom_y (a2 a4 X Y w v e : R) (h : K.mul v w = K.one)
    (he : K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))) = K.one) :
    K.neg (K.add (K.mul (tslope K a2 a4 (K.mul X (hsq K v)) e)
        (x3t K (pp K a2 (tslope K a2 a4 (K.mul X (hsq K v)) e)) (K.mul X (hsq K v))))
      (cs K (K.mul X (hsq K v)) (K.mul Y (hcube K v)) (tslope K a2 a4 (K.mul X (hsq K v)) e)))
      = K.mul (dblY K a2 a4 X Y w) (hcube K (K.mul (hsq K (hsq K v)) e)) := by
  have e1 : K.mul (dblY K a2 a4 X Y w) (hcube K (K.mul (hsq K (hsq K v)) e))
      = K.add (K.mul (K.mul (K.mul (tU K a2 a4 X w) (hsq K (hsq K v))) e)
          (K.add (K.mul (K.mul X (hsq K v)) (hsq K (K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))))))
            (K.neg (K.mul (dblX K a2 a4 X Y w) (hsq K (K.mul (hsq K (hsq K v)) e))))))
        (K.neg (K.mul (K.mul Y (hcube K v)) (hcube K (K.mul e (K.add (K.mul Y (hcube K v)) (K.mul Y (hcube K v))))))) := by
    unfold dblY hsq hcube
    lib_ring
  rw [e1, ← thom_x K a2 a4 X Y w v e h he, kT K a2 a4 X w v h, he]
  unfold cs tslope hsq hcube
  lib_ring

end

end TangentHom

#print axioms TangentHom.tU
#print axioms TangentHom.tW
#print axioms TangentHom.dblX
#print axioms TangentHom.dblY
#print axioms TangentHom.kT
#print axioms TangentHom.thom_w
#print axioms TangentHom.thom_x
#print axioms TangentHom.thom_y
