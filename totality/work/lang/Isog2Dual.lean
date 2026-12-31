/-
  lang/Isog2Dual — LGL Shimura step E10 (the dual 2-isogeny composes to doubling). On E: y^2 = x^3 + a x^2 + b x with
  the 2-isogeny φ of lang/Isog2Map, (X0 : Y0 : Z) = (y^2 : x y (b − x^2) : x), applying the same construction on E'
  gives X'' = Y^2/X^2 = Y0^2/(X0 Z)^2 on E'' (coefficients (4a, 16b), lang/Isog2Map), and
      x(2P) = m^2 − a − 2x = d^2 (x^2 − b)^2,   m = (3x^2 + 2ax + b) d,  (2y) d = 1                (xdbl_eq)
      Y0^2 w^2 = 4 x(2P),   (X0 Z) w = 1                                                           (dual_x)
  so x(φ̂(φ(P))) = 4 x(2P): the composite of φ and its dual is multiplication by 2, read through the scaling
  E'' ≅ E, x'' = 2^2 x (lang/ChordScale with u = 2).
    xdbl_eq, dual_x
  Lean 4 core plus lang/LegendreHalf; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreHalf

namespace Isog2Dual

open DetChain LibRing ChordThird LegendreHalf

section
variable {R : Type} (K : CRing R)

/-- **x(2P) = d^2 (x^2 − b)^2.** -/
theorem xdbl_eq (a b x y d : R) (hy : K.mul y y = gc K a b K.zero x) (hd : K.mul (K.add y y) d = K.one) :
    (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d)) (K.neg a)) (K.neg (K.add x x))) = K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg b)) (K.add (K.mul x x) (K.neg b))) := by
  have e : (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d)) (K.neg a)) (K.neg (K.add x x)))
      = K.add (K.mul (K.mul d d) (K.add (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b)) (K.neg (K.mul (K.add a (K.add x x)) (K.mul (K.add y y) (K.add y y))))))
        (K.mul (K.add a (K.add x x)) (K.add (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) (K.neg K.one))) := by
    lib_ring
  rw [e, dbl_num K a b x y hy, hd]
  lib_ring

/-- **x(φ̂ φ P) = 4 x(2P).** -/
theorem dual_x (a b x y d w : R) (hy : K.mul y y = gc K a b K.zero x) (hd : K.mul (K.add y y) d = K.one)
    (hw : K.mul (K.mul (K.mul y y) x) w = K.one) :
    K.mul (K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x)))))) (K.mul w w) = K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.add (K.add (K.mul (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d) (K.mul (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a a) x)) b) d)) (K.neg a)) (K.neg (K.add x x))) := by
  have h1 : K.mul (K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x)))))) (K.mul w w) = K.mul (K.mul (K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x)))))) (K.mul w w)) (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) := by
    rw [hd]
    lib_ring
  have h2 : K.mul (K.mul (K.mul (K.mul x (K.mul y (K.add b (K.neg (K.mul x x))))) (K.mul x (K.mul y (K.add b (K.neg (K.mul x x)))))) (K.mul w w)) (K.mul (K.mul (K.add y y) d) (K.mul (K.add y y) d)) = K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg b)) (K.add (K.mul x x) (K.neg b))))) (K.mul (K.mul (K.mul (K.mul y y) x) w) (K.mul (K.mul (K.mul y y) x) w)) := by
    lib_ring
  have h3 : K.mul (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg b)) (K.add (K.mul x x) (K.neg b))))) (K.mul (K.mul (K.mul (K.mul y y) x) w) (K.mul (K.mul (K.mul y y) x) w)) = (K.mul (K.add (K.add (K.add K.one K.one) K.one) K.one) (K.mul (K.mul d d) (K.mul (K.add (K.mul x x) (K.neg b)) (K.add (K.mul x x) (K.neg b))))) := by
    rw [hw]
    lib_ring
  rw [h1, h2, h3, xdbl_eq K a b x y d hy hd]

end

end Isog2Dual

#print axioms Isog2Dual.xdbl_eq
#print axioms Isog2Dual.dual_x
