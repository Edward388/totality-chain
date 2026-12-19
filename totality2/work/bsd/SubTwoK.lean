/-
  bsd/SubTwoK.lean — BSD goal T39F-E1e-8b (the chord through P and Q meets the curve again at Q only when it is
  tangent at Q, over Q[t]/(g)): for affine points P = (x1, y1), Q = (x2, y2) of E over K = Q[t]/(g) (NF g) with
  x1 /= x2, slope L (L (x2 - x1) = y2 - y1) and third intersection x3 = L^2 + a1 L - a2 - x1 - x2 equal to x2,
  the slope L satisfies the tangent equation of Q,
      L (2 y2 + a1 x2 + a3) = 3 x2^2 + 2 a2 x2 + a4 - a1 y2       (the form of bsd/SubTan.TanEq).
  From bsd/SubTwoG.tan_of_two_g over the ring K, the curve equations in ring form (bsd/Z3Aff6.on_curve) and the
  cancellation of x2 - x1 in the domain K (bsd/KDom.dom).
    tan_of_two   the statement
  Lean 4 core plus bsd/SubTwoG, bsd/Z3Aff6, bsd/KDom. Proofs by hand.
-/
import bsd.SubTwoG
import bsd.Z3Aff6
import bsd.KDom

namespace SubTwoK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

include hg hg1 in
/-- **x3 = x2 forces the tangent equation at Q for the chord slope L.** -/
theorem tan_of_two (hnf : NF g) (E : WCurve) (x1 y1 x2 y2 L : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x2.1, y2.1, kone g] = [])
    (hl : (CRing.mul KR L (CRing.add KR x2 (CRing.neg KR x1))) = (CRing.add KR y2 (CRing.neg KR y1)))
    (hs : (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR L L) (CRing.mul KR (kofIntK g n hg hg1 E.a1) L)) (CRing.neg KR (kofIntK g n hg hg1 E.a2))) (CRing.neg KR x1)) (CRing.neg KR x2)) = x2) (hx : x1 ≠ x2) :
    (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)) (kofIntK g n hg hg1 E.a3)))
      = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x2 x2)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2))) := by
  have t := SubTwoG.tan_of_two_g KR (kofIntK g n hg hg1 E.a1) (kofIntK g n hg hg1 E.a2) (kofIntK g n hg hg1 E.a3) (kofIntK g n hg hg1 E.a4) (kofIntK g n hg hg1 E.a6) x1 x2 y1 y2 L
    (Z3Aff6.on_curve g n hg hg1 E x1 y1 h1) (Z3Aff6.on_curve g n hg hg1 E x2 y2 h2) hl hs
  cases KDom.dom g n hg hg1 hnf _ _ t with
  | inl h0 =>
    have hz : (CRing.add KR x2 (CRing.neg KR x1)) = (CRing.zero KR) := Subtype.ext h0
    have e : x2 = x1 := by
      calc x2 = (CRing.add KR (CRing.add KR x2 (CRing.neg KR x1)) x1) := by lib_ring
        _ = (CRing.add KR (CRing.zero KR) x1) := by rw [hz]
        _ = x1 := by lib_ring
    exact absurd e.symm hx
  | inr hT =>
    have hT' : (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.one KR)) (CRing.mul KR x2 x2)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2)))) (CRing.neg KR (kofIntK g n hg hg1 E.a4))) (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)) (kofIntK g n hg hg1 E.a3)))) = (CRing.zero KR) := Subtype.ext hT
    calc (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)) (kofIntK g n hg hg1 E.a3)))
        = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.one KR)) (CRing.mul KR x2 x2)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2)))) (CRing.neg KR (kofIntK g n hg hg1 E.a4))) (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) y2) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x2)) (kofIntK g n hg hg1 E.a3)))) (CRing.neg KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.one KR)) (CRing.mul KR x2 x2)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2)))) (CRing.neg KR (kofIntK g n hg hg1 E.a4))))) := by lib_ring
      _ = (CRing.add KR (CRing.zero KR) (CRing.neg KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.one KR)) (CRing.mul KR x2 x2)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.one KR) (CRing.one KR)) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2)))) (CRing.neg KR (kofIntK g n hg hg1 E.a4))))) := by rw [hT']
      _ = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x2 x2)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x2))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y2))) := by lib_ring

end

end SubTwoK

#print axioms SubTwoK.tan_of_two
