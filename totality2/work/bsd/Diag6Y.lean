/-
  bsd/Diag6Y.lean — BSD goal T39F-E1c-4 -13 (the chord law L6 on the diagonal, Y-component): the components of L6 at the
  pair (P, P) vanish identically (tools/law_diag6.py from the evaluation theorems bsd/LawTup6/E?; the computation
  a2_quo 32142676 is a calculation tool only, the proofs are lib_ring over a generic ring and its instance).
  So the cover [L6, L9] sends the diagonal to the value of L9 (MapsOne.maps_9).
    y3_diag6_g, y3_diag6
  Lean 4 core plus bsd/LawTup6. Proofs by hand.
-/
import bsd.LawTup6.EY

namespace Diag6
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem y3_diag6_g {R : Type} (K : CRing R) (x y b0 b1 b2 b3 b4 : R) :
    CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.add K (CRing.mul K (castZ K (-3)) (CRing.mul K y (b4))) (CRing.mul K (castZ K (-1)) (CRing.mul K y (CRing.mul K (b2) (b2))))) (CRing.mul K (castZ K (1)) (CRing.mul K x (CRing.mul K (b2) (b3))))) (CRing.mul K (castZ K (-3)) (CRing.mul K x (CRing.mul K (b0) (b4))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K y (b3))))) (CRing.mul K (castZ K (1)) (CRing.mul K x (CRing.mul K x (CRing.mul K (b1) (b2)))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K x (CRing.mul K (b0) (b3)))))) (CRing.mul K (castZ K (3)) (CRing.mul K y (b4)))) (CRing.mul K (castZ K (1)) (CRing.mul K y (CRing.mul K (b2) (b2))))) (CRing.mul K (castZ K (1)) (CRing.mul K y (CRing.mul K y y)))) (CRing.mul K (castZ K (2)) (CRing.mul K y (CRing.mul K x (b3))))) (CRing.mul K (castZ K (2)) (CRing.mul K y (CRing.mul K x (CRing.mul K (b0) (b2)))))) (CRing.mul K (castZ K (2)) (CRing.mul K y (CRing.mul K x (CRing.mul K y (b0)))))) (CRing.mul K (castZ K (1)) (CRing.mul K y (CRing.mul K x (CRing.mul K x (b1)))))) (CRing.mul K (castZ K (1)) (CRing.mul K y (CRing.mul K x (CRing.mul K x (CRing.mul K (b0) (b0))))))) (CRing.mul K (castZ K (-1)) (CRing.mul K y (CRing.mul K y y)))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K (b2) (b3))))) (CRing.mul K (castZ K (3)) (CRing.mul K x (CRing.mul K (b0) (b4))))) (CRing.mul K (castZ K (-2)) (CRing.mul K x (CRing.mul K y (b3))))) (CRing.mul K (castZ K (-2)) (CRing.mul K x (CRing.mul K y (CRing.mul K (b0) (b2)))))) (CRing.mul K (castZ K (-2)) (CRing.mul K x (CRing.mul K x (CRing.mul K y (b1)))))) (CRing.mul K (castZ K (3)) (CRing.mul K x (CRing.mul K x (CRing.mul K x (b2)))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K x (CRing.mul K x (CRing.mul K (b0) (b1))))))) (CRing.mul K (castZ K (1)) (CRing.mul K x (CRing.mul K y (b3))))) (CRing.mul K (castZ K (-2)) (CRing.mul K x (CRing.mul K y (CRing.mul K y (b0)))))) (CRing.mul K (castZ K (2)) (CRing.mul K x (CRing.mul K y (CRing.mul K x (b1)))))) (CRing.mul K (castZ K (3)) (CRing.mul K x (CRing.mul K y (CRing.mul K x x))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K x (CRing.mul K (b1) (b2)))))) (CRing.mul K (castZ K (1)) (CRing.mul K x (CRing.mul K x (CRing.mul K (b0) (b3)))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K x (CRing.mul K y (b1)))))) (CRing.mul K (castZ K (-1)) (CRing.mul K x (CRing.mul K x (CRing.mul K y (CRing.mul K (b0) (b0))))))) (CRing.mul K (castZ K (-3)) (CRing.mul K x (CRing.mul K x (CRing.mul K x (b2)))))) (CRing.mul K (castZ K (1)) (CRing.mul K x (CRing.mul K x (CRing.mul K x (CRing.mul K (b0) (b1))))))) (CRing.mul K (castZ K (-3)) (CRing.mul K x (CRing.mul K x (CRing.mul K x y)))) = K.zero := by
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The Y-component of L6 vanishes on the diagonal.** -/
theorem y3_diag6 (E : WCurve) (x y : Kt g) :
    evalK g (tupY3 E) [x.1, y.1, kone g, x.1, y.1, kone g] = (CRing.zero KR).1 :=
  (evalY3 g n hg hg1 E x y x y).trans (congrArg Subtype.val (y3_diag6_g KR x y (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)) (kofIntK g n hg hg1 (aρ E 4))))

end

end Diag6

#print axioms Diag6.y3_diag6_g
#print axioms Diag6.y3_diag6
