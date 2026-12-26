/-
  lang/TangentPoint — LGL Shimura step, piece E10 (doubling a point of y^2 = f(x), f = x^3 + a_2 x^2 + a_4 x + a_6).
  For (x_1, y_1) on the curve with e (2 y_1) = 1 put m = f'(x_1) e (the tangent slope; f'(x) = 3 x^2 + 2 a_2 x + a_4)
  and c = y_1 − m x_1. For g(x) = f(x) − (m x + c)^2 (lang/ChordPoint.g_eq) the point x_1 is a double root:
      g(x_1) = 0,  g'(x_1) = f'(x_1) − 2 m y_1 = 0                                (root1, droot1)
  so by lang/TangentThird the point x_3 = m^2 − a_2 − 2 x_1, y_3 = m x_3 + c lies on the curve (tangent_point):
  −2P is given by polynomials in the coordinates and e.
    tslope, dg_eq, root1, droot1, tangent_point
  Lean 4 core plus lang/ChordPoint and lang/TangentThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordPoint
import lang.TangentThird

namespace TangentPoint

open DetChain LibRing ChordThird ChordPoint TangentThird

section
variable {R : Type} (K : CRing R)

/-- m = f'(x_1) e. -/
def tslope (a2 a4 x1 e : R) : R := K.mul (dg K a2 a4 x1) e

theorem dg_eq (a2 a4 m c x : R) :
    dg K (pp K a2 m) (qq K a4 m c) x
      = K.add (dg K a2 a4 x) (K.neg (K.mul (K.mul (K.add K.one K.one) m) (K.add (K.mul m x) c))) := by
  unfold dg pp qq
  lib_ring

theorem root1 (a2 a4 a6 x1 y1 e : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) :
    gc K (pp K a2 (tslope K a2 a4 x1 e)) (qq K a4 (tslope K a2 a4 x1 e) (cs K x1 y1 (tslope K a2 a4 x1 e)))
      (rr K a6 (cs K x1 y1 (tslope K a2 a4 x1 e))) x1 = K.zero :=
  root_on K a2 a4 a6 _ _ x1 y1 h1 (on_line1 K x1 y1 _)

theorem droot1 (a2 a4 x1 y1 e : R) (he : K.mul e (K.add y1 y1) = K.one) :
    dg K (pp K a2 (tslope K a2 a4 x1 e)) (qq K a4 (tslope K a2 a4 x1 e) (cs K x1 y1 (tslope K a2 a4 x1 e))) x1 = K.zero := by
  rw [dg_eq K a2 a4 (tslope K a2 a4 x1 e) (cs K x1 y1 (tslope K a2 a4 x1 e)) x1, on_line1 K x1 y1]
  have e1 : K.add (dg K a2 a4 x1) (K.neg (K.mul (K.mul (K.add K.one K.one) (tslope K a2 a4 x1 e)) y1))
      = K.mul (dg K a2 a4 x1) (K.add K.one (K.neg (K.mul e (K.add y1 y1)))) := by
    unfold tslope
    lib_ring
  rw [e1, he]
  lib_ring

/-- **the tangent point lies on the curve.** -/
theorem tangent_point (a2 a4 a6 x1 y1 e : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one) :
    K.mul (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))
        (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e)))
      = fW K a2 a4 a6 (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1) := by
  have t := tangent_root K _ _ _ x1 (root1 K a2 a4 a6 x1 y1 e h1) (droot1 K a2 a4 x1 y1 e he)
  rw [g_eq] at t
  have hz : ∀ a b : R, K.add a (K.neg b) = K.zero → b = a := fun a b h => by
    have e2 : b = K.add (K.add b (K.neg a)) a := by lib_ring
    rw [e2]
    have e3 : K.add b (K.neg a) = K.neg (K.add a (K.neg b)) := by lib_ring
    rw [e3, h]
    lib_ring
  exact hz _ _ t

end

end TangentPoint

#print axioms TangentPoint.tslope
#print axioms TangentPoint.dg_eq
#print axioms TangentPoint.root1
#print axioms TangentPoint.droot1
#print axioms TangentPoint.tangent_point
