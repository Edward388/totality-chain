/-
  bsd/SubTwoG.lean — BSD goal T39F-E1e-8 (the chord through P and Q meets the curve again at Q only when it is
  tangent at Q), the ring identity behind it over any commutative ring. For the line y = L x + nu through
  P = (x1, y1) (nu = y1 - L x1) put g(x) = F(x, L x + nu) with F the Weierstrass polynomial and
  s = L^2 + a1 L - a2 - x1 - x2. Then g(x) + (x - x1)(x - x2)(x - s) has degree at most one, so
      (x2 - x1) (g'(x2) + (x2 - x1)(x2 - s)) = g(x2) - g(x1),
  with g'(x2) = F_x(x2, Y) + L F_y(x2, Y), Y = L x2 + nu (tan_id_g, a polynomial identity). If P and Q lie on the
  curve, L (x2 - x1) = y2 - y1 and s = x2, then Y = y2 and
      (x2 - x1) (F_x(Q) + L F_y(Q)) = 0                                            (tan_of_two_g),
  which in a domain with x1 /= x2 is the tangent equation of Q (bsd/SubTan.TanEq) for the slope L.
    tan_id_g       the identity
    tan_of_two_g   the consequence on the curve
  Lean 4 core plus DetChain, lib/RingTac (lib_ring over a commutative ring). Proofs by hand.
-/
import DetChain
import lib.RingTac

namespace SubTwoG
open LibRing DetChain

/-- **(x2 - x1) (g'(x2) + (x2 - x1)(x2 - s)) = g(x2) - g(x1)** for g(x) = F(x, L x + y1 - L x1). -/
theorem tan_id_g {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 x1 x2 y1 L : R) :
    (K.add (K.mul (K.add x2 (K.neg x1)) (K.add (K.add (K.add (K.add (K.mul a1 (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1)))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x2 x2)))) (K.neg (K.mul (K.add K.one K.one) (K.mul a2 x2)))) (K.neg a4)) (K.mul L (K.add (K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1)))) (K.mul a1 x2)) a3)))) (K.mul (K.mul (K.add x2 (K.neg x1)) (K.add x2 (K.neg x1))) (K.add x2 (K.neg (K.add (K.add (K.add (K.add (K.mul L L) (K.mul a1 L)) (K.neg a2)) (K.neg x1)) (K.neg x2))))))
      = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1))) (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1)))) (K.mul a1 (K.mul x2 (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1)))))) (K.mul a3 (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1))))) (K.neg (K.mul x2 (K.mul x2 x2)))) (K.neg (K.mul a2 (K.mul x2 x2)))) (K.neg (K.mul a4 x2))) (K.neg a6)) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y1 y1) (K.mul a1 (K.mul x1 y1))) (K.mul a3 y1)) (K.neg (K.mul x1 (K.mul x1 x1)))) (K.neg (K.mul a2 (K.mul x1 x1)))) (K.neg (K.mul a4 x1))) (K.neg a6)))) := by
  lib_ring

/-- **(x2 - x1) (F_x(Q) + L F_y(Q)) = 0** when P, Q are on the curve, L (x2 - x1) = y2 - y1 and the third
    intersection s equals x2. -/
theorem tan_of_two_g {R : Type} (K : CRing R) (a1 a2 a3 a4 a6 x1 x2 y1 y2 L : R)
    (hP : (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y1 y1) (K.mul a1 (K.mul x1 y1))) (K.mul a3 y1)) (K.neg (K.mul x1 (K.mul x1 x1)))) (K.neg (K.mul a2 (K.mul x1 x1)))) (K.neg (K.mul a4 x1))) (K.neg a6)) = K.zero)
    (hQ : (K.add (K.add (K.add (K.add (K.add (K.add (K.mul y2 y2) (K.mul a1 (K.mul x2 y2))) (K.mul a3 y2)) (K.neg (K.mul x2 (K.mul x2 x2)))) (K.neg (K.mul a2 (K.mul x2 x2)))) (K.neg (K.mul a4 x2))) (K.neg a6)) = K.zero)
    (hl : (K.mul L (K.add x2 (K.neg x1))) = (K.add y2 (K.neg y1)))
    (hs : (K.add (K.add (K.add (K.add (K.mul L L) (K.mul a1 L)) (K.neg a2)) (K.neg x1)) (K.neg x2)) = x2) :
    (K.mul (K.add x2 (K.neg x1)) (K.add (K.add (K.add (K.add (K.mul a1 y2) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x2 x2)))) (K.neg (K.mul (K.add K.one K.one) (K.mul a2 x2)))) (K.neg a4)) (K.mul L (K.add (K.add (K.mul (K.add K.one K.one) y2) (K.mul a1 x2)) a3)))) = K.zero := by
  have hY : (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1))) = y2 := by
    calc (K.add (K.add (K.mul L x2) y1) (K.neg (K.mul L x1))) = (K.add y1 (K.mul L (K.add x2 (K.neg x1)))) := by lib_ring
      _ = (K.add y1 (K.add y2 (K.neg y1))) := by rw [hl]
      _ = y2 := by lib_ring
  have e := tan_id_g K a1 a2 a3 a4 a6 x1 x2 y1 L
  rw [hY, hs, hQ, hP] at e
  calc (K.mul (K.add x2 (K.neg x1)) (K.add (K.add (K.add (K.add (K.mul a1 y2) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x2 x2)))) (K.neg (K.mul (K.add K.one K.one) (K.mul a2 x2)))) (K.neg a4)) (K.mul L (K.add (K.add (K.mul (K.add K.one K.one) y2) (K.mul a1 x2)) a3)))) = (K.add (K.mul (K.add x2 (K.neg x1)) (K.add (K.add (K.add (K.add (K.mul a1 y2) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x2 x2)))) (K.neg (K.mul (K.add K.one K.one) (K.mul a2 x2)))) (K.neg a4)) (K.mul L (K.add (K.add (K.mul (K.add K.one K.one) y2) (K.mul a1 x2)) a3)))) (K.mul (K.mul (K.add x2 (K.neg x1)) (K.add x2 (K.neg x1))) (K.add x2 (K.neg x2)))) := by lib_ring
    _ = (K.add K.zero (K.neg K.zero)) := e
    _ = K.zero := by lib_ring

end SubTwoG

#print axioms SubTwoG.tan_id_g
#print axioms SubTwoG.tan_of_two_g
