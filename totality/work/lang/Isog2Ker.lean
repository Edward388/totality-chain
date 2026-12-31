/-
  lang/Isog2Ker — LGL Shimura step E10 (the kernel of the 2-isogeny). On E: y^2 = x (x^2 + a x + b) with T = (0, 0),
  x xi = 1 and b bi = 1, the chord through T and P = (x, y) has slope m = y/x and
      P + T = (x', y') = (b/x, −b y/x^2) lies on E                                                 (tr_on)
      x' = m^2 − a − x,   y' = −m x'                                                               (tr_x, tr_y)
  and the 2-isogeny (X, Y) = (y^2/x^2, y (b − x^2)/x^2) of lang/Isog2Map is invariant under P ↦ P + T:
      X(P + T) = X(P),   Y(P + T) = Y(P)                                                           (inv_X, inv_Y)
  so T = (0, 0) lies in the kernel: φ factors through the quotient by {O, T}.
    tr_on, tr_x, tr_y, inv_X, inv_Y
  Lean 4 core plus lib/RingTac; proofs by hand (lib_ring), no axioms.
-/
import DetChain
import lib.RingTac

namespace Isog2Ker

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **P + T lies on E.** -/
theorem tr_on (a b x y xi : R) (hy : K.mul y y = K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (hx : (K.mul x xi) = K.one) :
    K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.neg (K.mul b (K.mul y (K.mul xi xi)))) = K.mul (K.mul b xi) (K.add (K.add (K.mul (K.mul b xi) (K.mul b xi)) (K.mul a (K.mul b xi))) b) := by
  have e1 : K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.neg (K.mul b (K.mul y (K.mul xi xi)))) = K.mul (K.mul y y) (K.mul (K.mul b b) (K.mul (K.mul xi xi) (K.mul xi xi))) := by lib_ring
  rw [e1, hy]
  have e2 : K.mul (K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (K.mul (K.mul b b) (K.mul (K.mul xi xi) (K.mul xi xi)))
      = K.mul (K.mul b b) (K.add (K.add (K.mul (K.mul (K.mul x xi) (K.mul (K.mul x xi) (K.mul x xi))) xi) (K.mul a (K.mul (K.mul (K.mul x xi) (K.mul x xi)) (K.mul xi xi))))
          (K.mul b (K.mul (K.mul x xi) (K.mul xi (K.mul xi xi))))) := by lib_ring
  rw [e2, hx]
  lib_ring

/-- **x' = m^2 − a − x with m = y/x.** -/
theorem tr_x (a b x y xi : R) (hy : K.mul y y = K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (hx : (K.mul x xi) = K.one) :
    K.add (K.add (K.mul (K.mul y xi) (K.mul y xi)) (K.neg a)) (K.neg x) = (K.mul b xi) := by
  have e1 : K.mul (K.mul y xi) (K.mul y xi) = K.mul (K.mul y y) (K.mul xi xi) := by lib_ring
  rw [e1, hy]
  have e2 : K.add (K.add (K.mul (K.mul x (K.add (K.add (K.mul x x) (K.mul a x)) b)) (K.mul xi xi)) (K.neg a)) (K.neg x)
      = K.add (K.add (K.add (K.add (K.mul x (K.mul (K.mul x xi) (K.mul x xi))) (K.mul a (K.mul (K.mul x xi) (K.mul x xi)))) (K.mul (K.mul b xi) (K.mul x xi))) (K.neg a)) (K.neg x) := by
    lib_ring
  rw [e2, hx]
  lib_ring

/-- **y' = −m x'.** -/
theorem tr_y (b y xi : R) : (K.neg (K.mul b (K.mul y (K.mul xi xi)))) = K.neg (K.mul (K.mul y xi) (K.mul b xi)) := by
  lib_ring

/-- **X(P + T) = X(P).** -/
theorem inv_X (b x y xi bi : R) (hx : (K.mul x xi) = K.one) (hb : (K.mul b bi) = K.one) :
    (K.mul (K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.neg (K.mul b (K.mul y (K.mul xi xi))))) (K.mul (K.mul x bi) (K.mul x bi))) = (K.mul (K.mul y y) (K.mul xi xi)) := by
  have e : (K.mul (K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.neg (K.mul b (K.mul y (K.mul xi xi))))) (K.mul (K.mul x bi) (K.mul x bi))) = K.mul (K.mul (K.mul y y) (K.mul xi xi)) (K.mul (K.mul (K.mul b bi) (K.mul b bi)) (K.mul (K.mul x xi) (K.mul x xi))) := by lib_ring
  rw [e, hx, hb]
  lib_ring

/-- **Y(P + T) = Y(P).** -/
theorem inv_Y (b x y xi bi : R) (hx : (K.mul x xi) = K.one) (hb : (K.mul b bi) = K.one) :
    (K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.mul (K.add b (K.neg (K.mul (K.mul b xi) (K.mul b xi)))) (K.mul (K.mul x bi) (K.mul x bi)))) = (K.mul y (K.mul (K.add b (K.neg (K.mul x x))) (K.mul xi xi))) := by
  have e1 : (K.mul (K.neg (K.mul b (K.mul y (K.mul xi xi)))) (K.mul (K.add b (K.neg (K.mul (K.mul b xi) (K.mul b xi)))) (K.mul (K.mul x bi) (K.mul x bi))))
      = K.mul (K.mul (K.mul b bi) (K.mul b bi)) (K.add (K.mul (K.mul (K.mul x xi) (K.mul x xi)) (K.neg y)) (K.mul (K.mul (K.mul x xi) (K.mul x xi)) (K.mul b (K.mul y (K.mul xi xi))))) := by
    lib_ring
  have e2 : (K.mul y (K.mul (K.add b (K.neg (K.mul x x))) (K.mul xi xi))) = K.add (K.mul (K.mul (K.mul x xi) (K.mul x xi)) (K.neg y)) (K.mul b (K.mul y (K.mul xi xi))) := by
    lib_ring
  rw [e1, e2, hx, hb]
  lib_ring

end

end Isog2Ker

#print axioms Isog2Ker.tr_on
#print axioms Isog2Ker.tr_x
#print axioms Isog2Ker.tr_y
#print axioms Isog2Ker.inv_X
#print axioms Isog2Ker.inv_Y
