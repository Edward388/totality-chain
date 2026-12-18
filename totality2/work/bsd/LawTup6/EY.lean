/-
  bsd/LawTup6/EY.lean - evalY3 (the entry of the tuple at the affine points over Q[t]/(g) is the certificate
  polynomial in kRing), from the pieces D1, D2, D3 and the generic identity evalY3_g.
  Lean 4 core plus bsd.LawTup6.EYG, bsd.LawTup6.EYD1-3. Proofs by hand.
-/
import bsd.LawTup6.EYG
import bsd.LawTup6.EYD1
import bsd.LawTup6.EYD2
import bsd.LawTup6.EYD3

namespace LawTup6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem evalY3 (E : WCurve) (x1 y1 x2 y2 : Kt g) :
    evalK g (tupY3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g] = (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (castZ KR (-3)) (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 4)))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR y2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 2)))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (-3)) (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 4)))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x2 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR x2 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x2 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 3))))))) (CRing.mul KR (castZ KR (3)) (CRing.mul KR y1 (kofIntK g n hg hg1 (aρ E 4))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR y1 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 2)))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR y1 (CRing.mul KR y2 y2)))) (CRing.mul KR (castZ KR (2)) (CRing.mul KR y1 (CRing.mul KR x2 (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (2)) (CRing.mul KR y1 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (2)) (CRing.mul KR y1 (CRing.mul KR x2 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 0))))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR y1 (CRing.mul KR x2 (CRing.mul KR x2 (kofIntK g n hg hg1 (aρ E 1))))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR y1 (CRing.mul KR x2 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 0)))))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR y1 (CRing.mul KR y1 y2)))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x1 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (3)) (CRing.mul KR x1 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 4)))))) (CRing.mul KR (castZ KR (-2)) (CRing.mul KR x1 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (-2)) (CRing.mul KR x1 (CRing.mul KR y2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (-2)) (CRing.mul KR x1 (CRing.mul KR x2 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 1))))))) (CRing.mul KR (castZ KR (3)) (CRing.mul KR x1 (CRing.mul KR x2 (CRing.mul KR x2 (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x1 (CRing.mul KR x2 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)))))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR x1 (CRing.mul KR y1 (kofIntK g n hg hg1 (aρ E 3)))))) (CRing.mul KR (castZ KR (-2)) (CRing.mul KR x1 (CRing.mul KR y1 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 0))))))) (CRing.mul KR (castZ KR (2)) (CRing.mul KR x1 (CRing.mul KR y1 (CRing.mul KR x2 (kofIntK g n hg hg1 (aρ E 1))))))) (CRing.mul KR (castZ KR (3)) (CRing.mul KR x1 (CRing.mul KR y1 (CRing.mul KR x2 x2))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 3))))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR y2 (kofIntK g n hg hg1 (aρ E 1))))))) (CRing.mul KR (castZ KR (-1)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR y2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 0)))))))) (CRing.mul KR (castZ KR (-3)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR x2 (kofIntK g n hg hg1 (aρ E 2))))))) (CRing.mul KR (castZ KR (1)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR x2 (CRing.mul KR (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)))))))) (CRing.mul KR (castZ KR (-3)) (CRing.mul KR x1 (CRing.mul KR x1 (CRing.mul KR x2 y2))))).1 :=
  (evalY3_d1 g n hg hg1 E x1 y1 x2 y2).trans (congrArg Subtype.val ((evalY3_d2 g n hg hg1 E x1 y1 x2 y2).trans (evalY3_d3 g n hg hg1 (fun K x1 y1 x2 y2 b0 b1 b2 b3 b4 => evalY3_g K x1 y1 x2 y2 b0 b1 b2 b3 b4) E x1 y1 x2 y2)))

end

end LawTup6

#print axioms LawTup6.evalY3
