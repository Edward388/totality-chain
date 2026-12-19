/-
  bsd/TanPt.lean — T39F-E1c-4 (the value of the tangent branch is a point of E(K)): at an affine point (x1, y1) of
  E(K) with slope L, L (2 y1 + a1 x1 + a3) = 3 x1^2 + 2 a2 x1 + a4 - a1 y1 (the form of bsd/PropK9T.tan_prop), the
  tangent sum [x3 : y3 : 1], x3 = L^2 + a1 L - a2 - 2 x1, y3 = -(L + a1) x3 - (y1 - L x1) - a3, is a point of E(K):
  bsd/ChordOnK.tan_on_k after rewriting 2 y1 = y1 + y1, 3 x1^2 = x1^2 + x1^2 + x1^2 and y3 = ChordOn.y3c
  (bsd/ChordPt.y3_eq).
    tan_pt      the statement
  Lean 4 core plus bsd/ChordPt, bsd/LawTup9. Proofs by hand.
-/
import bsd.ChordPt
import bsd.LawTup9

namespace TanPt
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  KIExpr LawTup9

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The tangent sum is a point of E(K).** -/
theorem tan_pt (hone : kone g ≠ []) (E : WCurve) (x1 y1 L : Kt g)
    (h1 : evalK g (eqE E) [x1.1, y1.1, kone g] = [])
    (ht : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) = CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) :
    PtE g E [(CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x1))).1, (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (L) ((kofIntK g n hg hg1 (aρ E 0)))) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (L) (L)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (L))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 1))))) (CRing.neg KR (x1))) (CRing.neg KR (x1))))) (CRing.neg KR (CRing.add KR (y1) (CRing.neg KR (CRing.mul KR (L) (x1)))))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 2))))).1, kone g] := by
  have ht0 : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 E.a1)) (x1))) ((kofIntK g n hg hg1 E.a3))) = CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 E.a2)) (x1)))) ((kofIntK g n hg hg1 E.a4))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 E.a1)) (y1))) := ht
  have ht' : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3))
      = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR x1 x1) (CRing.mul KR x1 x1))
          (CRing.mul KR x1 x1)) (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 E.a2) x1)
          (CRing.mul KR (kofIntK g n hg hg1 E.a2) x1)))
          (CRing.add KR (kofIntK g n hg hg1 E.a4) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) y1))) := by
    have l : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.add KR y1 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x1))
        (kofIntK g n hg hg1 E.a3)) = CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 E.a1)) (x1))) ((kofIntK g n hg hg1 E.a3))) := by lib_ring
    rw [l, ht0]
    lib_ring
  have p := ChordPt.pt_aff g n hg hg1 hone E _ _ (ChordOnK.tan_on_k g n hg hg1 E x1 y1 L h1 ht')
  rw [ChordPt.y3_eq KR]
  exact p

end

end TanPt

#print axioms TanPt.tan_pt
