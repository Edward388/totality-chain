/-
  bsd/TanBridge.lean — BSD goal T39F-E1c-1d (tangent case, link to the statement): the slope equation of
  bsd/PropK9T, written in kRing with castZ numerals, is the tangent clause of AffAddK (stmt/bsdf/Sha), written with
  kofInt g 2, kofInt g 3, kofInt g (2·a2):
      λ·(2y1 + a1 x1 + a3) = 3x1² + (2a2) x1 + a4 − a1 y1   in Q[t]/(g).
  From KInt.kofIntK_castZ (kofIntK c = castZ c) and KInt.kofIntK_mul.
    tan_aff
  Lean 4 core plus bsd/KInt, bsd/LawTup9. Proofs by hand.
-/
import bsd.KInt
import bsd.LawTup9

namespace TanBridge
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup9

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **The tangent slope equation in the form of AffAddK.** -/
theorem tan_aff (E : WCurve) (x1 y1 L : Kt g)
    (hL : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))
      = CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) :
    kmul g L.1 (kadd g (kadd g (kmul g (kofInt g 2) y1.1) (kmul g (kofInt g E.a1) x1.1)) (kofInt g E.a3)) =
      kadd g (kadd g (kadd g (kmul g (kofInt g 3) (kmul g x1.1 x1.1)) (kmul g (kofInt g (2 * E.a2)) x1.1))
        (kofInt g E.a4)) (kneg g (kmul g (kofInt g E.a1) y1.1)) := by
  have e : CRing.mul KR L (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 2) y1)
        (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) x1)) (kofIntK g n hg hg1 (aρ E 2)))
      = CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (kofIntK g n hg hg1 3) (CRing.mul KR x1 x1))
          (CRing.mul KR (kofIntK g n hg hg1 (2 * aρ E 1)) x1)) (kofIntK g n hg hg1 (aρ E 3)))
        (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) y1)) := by
    rw [kofIntK_mul g n hg hg1 2 (aρ E 1), kofIntK_castZ g n hg hg1 2, kofIntK_castZ g n hg hg1 3, hL]
    lib_ring
  exact congrArg Subtype.val e

end
end TanBridge

#print axioms TanBridge.tan_aff
