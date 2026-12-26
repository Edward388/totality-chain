/-
  lang/ChordHom — LGL Shimura step, piece E10 (associativity, weighted projective coordinates). A point (X, Y, w) stands
  for the affine point (X v^2, Y v^3) when v w = 1. The chord sum of (X_1, Y_1, w_1) and (X_2, Y_2, w_2) is given by
  polynomials without division:
      U = Y_1 w_2^3 − Y_2 w_1^3,  V = X_1 w_2^2 − X_2 w_1^2,  W = w_1 w_2 V,
      X = U^2 − a_2 W^2 − X_1 w_2^2 V^2 − X_2 w_1^2 V^2,   Y = U (X_1 w_2^2 V^2 − X) − Y_1 w_2^3 V^3          (addX, addY)
  and if v_1 w_1 = 1, v_2 w_2 = 1 and d (x_1 − x_2) = 1, the chord sum of lang/ChordPoint and lang/ChordRat is
  (X v^2, Y v^3) with v = v_1^3 v_2^3 d, the inverse of W                                     (hom_x, hom_y, hom_w)
  These are the coordinates in which the associativity cross identity has 5,752 terms (data/assoc/assoc_cert.py).
    hsq, hcube, hU, hV, hW, addX, addY, kU, kV, kVd, hom_w, hom_x, hom_y
  Lean 4 core plus lang/ChordRat; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordRat

namespace ChordHom

open DetChain LibRing ChordThird ChordPoint ChordRat

section
variable {R : Type} (K : CRing R)

def hsq (a : R) : R := K.mul a a
def hcube (a : R) : R := K.mul a (K.mul a a)

def hU (Y1 w1 Y2 w2 : R) : R := K.add (K.mul Y1 (hcube K w2)) (K.neg (K.mul Y2 (hcube K w1)))
def hV (X1 w1 X2 w2 : R) : R := K.add (K.mul X1 (hsq K w2)) (K.neg (K.mul X2 (hsq K w1)))
def hW (w1 w2 V : R) : R := K.mul (K.mul w1 w2) V

/-- X of the sum. -/
def addX (a2 X1 Y1 w1 X2 Y2 w2 : R) : R :=
  K.add (K.add (K.add (hsq K (hU K Y1 w1 Y2 w2)) (K.neg (K.mul a2 (hsq K (hW K w1 w2 (hV K X1 w1 X2 w2))))))
    (K.neg (K.mul (K.mul X1 (hsq K w2)) (hsq K (hV K X1 w1 X2 w2)))))
    (K.neg (K.mul (K.mul X2 (hsq K w1)) (hsq K (hV K X1 w1 X2 w2))))

/-- Y of the sum. -/
def addY (a2 X1 Y1 w1 X2 Y2 w2 : R) : R :=
  K.add (K.mul (hU K Y1 w1 Y2 w2)
      (K.add (K.mul (K.mul X1 (hsq K w2)) (hsq K (hV K X1 w1 X2 w2))) (K.neg (addX K a2 X1 Y1 w1 X2 Y2 w2))))
    (K.neg (K.mul (K.mul Y1 (hcube K w2)) (hcube K (hV K X1 w1 X2 w2))))

theorem kU (Y1 w1 v1 Y2 w2 v2 : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one) :
    K.mul (hU K Y1 w1 Y2 w2) (K.mul (hcube K v1) (hcube K v2))
      = K.add (K.mul Y1 (hcube K v1)) (K.neg (K.mul Y2 (hcube K v2))) := by
  have e : K.mul (hU K Y1 w1 Y2 w2) (K.mul (hcube K v1) (hcube K v2))
      = K.add (K.mul (K.mul Y1 (hcube K v1)) (hcube K (K.mul v2 w2)))
          (K.neg (K.mul (K.mul Y2 (hcube K v2)) (hcube K (K.mul v1 w1)))) := by
    unfold hU hcube
    lib_ring
  rw [e, h1, h2]
  unfold hcube
  lib_ring

theorem kV (X1 w1 v1 X2 w2 v2 : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one) :
    K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))
      = K.add (K.mul X1 (hsq K v1)) (K.neg (K.mul X2 (hsq K v2))) := by
  have e : K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))
      = K.add (K.mul (K.mul X1 (hsq K v1)) (hsq K (K.mul v2 w2)))
          (K.neg (K.mul (K.mul X2 (hsq K v2)) (hsq K (K.mul v1 w1)))) := by
    unfold hV hsq
    lib_ring
  rw [e, h1, h2]
  unfold hsq
  lib_ring

theorem kVd (X1 w1 v1 X2 w2 v2 d : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one)
    (hd : K.mul d (K.add (K.mul X1 (hsq K v1)) (K.neg (K.mul X2 (hsq K v2)))) = K.one) :
    K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d = K.one := by
  rw [kV K X1 w1 v1 X2 w2 v2 h1 h2, ← hd]
  lib_ring

/-- **v = v_1^3 v_2^3 d is the inverse of W.** -/
theorem hom_w (X1 w1 v1 X2 w2 v2 d : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one)
    (hd : K.mul d (K.add (K.mul X1 (hsq K v1)) (K.neg (K.mul X2 (hsq K v2)))) = K.one) :
    K.mul (hW K w1 w2 (hV K X1 w1 X2 w2)) (K.mul (K.mul (hcube K v1) (hcube K v2)) d) = K.one := by
  have e : K.mul (hW K w1 w2 (hV K X1 w1 X2 w2)) (K.mul (K.mul (hcube K v1) (hcube K v2)) d)
      = K.mul (K.mul (K.mul v1 w1) (K.mul v2 w2)) (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d) := by
    unfold hW hsq hcube
    lib_ring
  rw [e, kVd K X1 w1 v1 X2 w2 v2 d h1 h2 hd, h1, h2]
  lib_ring

/-- **x of the chord sum is X v^2.** -/
theorem hom_x (a2 X1 Y1 w1 v1 X2 Y2 w2 v2 d : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one)
    (hd : K.mul d (K.add (K.mul X1 (hsq K v1)) (K.neg (K.mul X2 (hsq K v2)))) = K.one) :
    x3 K (pp K a2 (slope K (K.mul Y1 (hcube K v1)) (K.mul Y2 (hcube K v2)) d)) (K.mul X1 (hsq K v1)) (K.mul X2 (hsq K v2))
      = K.mul (addX K a2 X1 Y1 w1 X2 Y2 w2) (hsq K (K.mul (K.mul (hcube K v1) (hcube K v2)) d)) := by
  have e : K.mul (addX K a2 X1 Y1 w1 X2 Y2 w2) (hsq K (K.mul (K.mul (hcube K v1) (hcube K v2)) d))
      = K.add (K.add (K.add (hsq K (K.mul (K.mul (hU K Y1 w1 Y2 w2) (K.mul (hcube K v1) (hcube K v2))) d))
          (K.neg (K.mul a2 (hsq K (K.mul (K.mul (K.mul v1 w1) (K.mul v2 w2))
            (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d))))))
          (K.neg (K.mul (K.mul (K.mul X1 (hsq K v1)) (hsq K (K.mul v2 w2)))
            (hsq K (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d)))))
          (K.neg (K.mul (K.mul (K.mul X2 (hsq K v2)) (hsq K (K.mul v1 w1)))
            (hsq K (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d)))) := by
    unfold addX hW hsq hcube
    lib_ring
  rw [e, kU K Y1 w1 v1 Y2 w2 v2 h1 h2, kVd K X1 w1 v1 X2 w2 v2 d h1 h2 hd, h1, h2]
  unfold x3 pp slope hsq hcube
  lib_ring

/-- **y of the chord sum is Y v^3.** -/
theorem hom_y (a2 X1 Y1 w1 v1 X2 Y2 w2 v2 d : R) (h1 : K.mul v1 w1 = K.one) (h2 : K.mul v2 w2 = K.one)
    (hd : K.mul d (K.add (K.mul X1 (hsq K v1)) (K.neg (K.mul X2 (hsq K v2)))) = K.one) :
    ySum K a2 (K.mul X1 (hsq K v1)) (K.mul Y1 (hcube K v1)) (K.mul X2 (hsq K v2)) (K.mul Y2 (hcube K v2)) d
      = K.mul (addY K a2 X1 Y1 w1 X2 Y2 w2) (hcube K (K.mul (K.mul (hcube K v1) (hcube K v2)) d)) := by
  have e : K.mul (addY K a2 X1 Y1 w1 X2 Y2 w2) (hcube K (K.mul (K.mul (hcube K v1) (hcube K v2)) d))
      = K.add (K.mul (K.mul (K.mul (hU K Y1 w1 Y2 w2) (K.mul (hcube K v1) (hcube K v2))) d)
          (K.add (K.mul (K.mul (K.mul X1 (hsq K v1)) (hsq K (K.mul v2 w2)))
              (hsq K (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d)))
            (K.neg (K.mul (addX K a2 X1 Y1 w1 X2 Y2 w2) (hsq K (K.mul (K.mul (hcube K v1) (hcube K v2)) d))))))
        (K.neg (K.mul (K.mul (K.mul Y1 (hcube K v1)) (hcube K (K.mul v2 w2)))
          (hcube K (K.mul (K.mul (hV K X1 w1 X2 w2) (K.mul (hsq K v1) (hsq K v2))) d)))) := by
    unfold addY hsq hcube
    lib_ring
  rw [e, ← hom_x K a2 X1 Y1 w1 v1 X2 Y2 w2 v2 d h1 h2 hd, kU K Y1 w1 v1 Y2 w2 v2 h1 h2,
    kVd K X1 w1 v1 X2 w2 v2 d h1 h2 hd, h2]
  unfold ySum cs slope hsq hcube
  lib_ring

end

end ChordHom

#print axioms ChordHom.hsq
#print axioms ChordHom.hcube
#print axioms ChordHom.hU
#print axioms ChordHom.hV
#print axioms ChordHom.hW
#print axioms ChordHom.addX
#print axioms ChordHom.addY
#print axioms ChordHom.kU
#print axioms ChordHom.kV
#print axioms ChordHom.kVd
#print axioms ChordHom.hom_w
#print axioms ChordHom.hom_x
#print axioms ChordHom.hom_y
