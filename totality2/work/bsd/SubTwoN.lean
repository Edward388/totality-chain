/-
  bsd/SubTwoN.lean — BSD goal T39F-E1e-8c (the tangent equation moves to -Q): if the slope L satisfies the tangent
  equation of Q = (x, y),
      L (2 y + a1 x + a3) = 3 x^2 + 2 a2 x + a4 - a1 y,
  then the slope -L - a1 (bsd/SubChord.lam2) satisfies the tangent equation of -Q = (x, -y - a1 x - a3)
  (bsd/NegPt.negY with Z = 1): 2 y' + a1 x + a3 = -(2 y + a1 x + a3), so the left side is (L + a1)(2 y + a1 x + a3),
  and the equation of Q turns it into the right side at -Q. A ring identity over Q[t]/(g).
    tan_neg     the statement
  Lean 4 core plus bsd/NegPt. Proofs by hand.
-/
import bsd.NegPt

namespace SubTwoN
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The tangent equation of Q for L gives the tangent equation of -Q for -L - a1.** -/
theorem tan_neg (E : WCurve) (x y L : Kt g)
    (hT : (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))
      = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y)))) :
    (CRing.mul KR (CRing.neg KR (CRing.add KR L (kofIntK g n hg hg1 E.a1))) (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) (NegPt.negY g n hg hg1 E x y (CRing.one KR))) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))
      = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) (NegPt.negY g n hg hg1 E x y (CRing.one KR))))) := by
  show (CRing.mul KR (CRing.neg KR (CRing.add KR L (kofIntK g n hg hg1 E.a1))) (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) (CRing.add KR (CRing.add KR (CRing.neg KR y) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR))))) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))
      = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) (CRing.add KR (CRing.add KR (CRing.neg KR y) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR)))))))
  calc (CRing.mul KR (CRing.neg KR (CRing.add KR L (kofIntK g n hg hg1 E.a1))) (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) (CRing.add KR (CRing.add KR (CRing.neg KR y) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR))))) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))
      = (CRing.add KR (CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3))) (CRing.mul KR (kofIntK g n hg hg1 E.a1) (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))) := by lib_ring
    _ = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y))) (CRing.mul KR (kofIntK g n hg hg1 E.a1) (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 2) y) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)) (kofIntK g n hg hg1 E.a3)))) := by rw [hT]
    _ = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR 3) (CRing.mul KR x x)) (CRing.mul KR (castZ KR 2) (CRing.mul KR (kofIntK g n hg hg1 E.a2) x))) (kofIntK g n hg hg1 E.a4)) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) (CRing.add KR (CRing.add KR (CRing.neg KR y) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a3) (CRing.one KR))))))) := by lib_ring

end

end SubTwoN

#print axioms SubTwoN.tan_neg
