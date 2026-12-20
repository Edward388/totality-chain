/-
  bsd/LawOn9.lean — BSD goal T39F-E1c-1d: on the curve (E1 = E2 = 0 in Q[t]/(g)), the addition law of LawTup9
  satisfies the chord relations X3 d^2 = Nx Z3 and Y3 d^3 = Ny Z3 (d = x2 - x1), from AddLaw9X.law_x,
  AddLaw9Y.law_y and the evaluations LawTup9.evalX3/Y3/Z3. Lean 4 core plus the chain. Proofs by hand.
-/
import bsd.LawTup9
import bsd.AddLaw9X
import bsd.AddLaw9Y

namespace LawOn9
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup9

/-- If a - b = A e1 + B e2 and e1 = e2 = 0 then a = b. -/
theorem onc {R : Type} (K : CRing R) (a b A B e1 e2 : R)
    (h : K.add a (K.neg b) = K.add (K.mul A e1) (K.mul B e2)) (h1 : e1 = K.zero) (h2 : e2 = K.zero) : a = b := by
  rw [h1, h2, mul_zero, mul_zero, K.zero_add] at h
  calc a = K.add (K.add a (K.neg b)) b := by
          rw [K.add_assoc, K.add_comm (K.neg b) b, K.add_neg, add_zero']
    _ = K.add K.zero b := by rw [h]
    _ = b := K.zero_add b

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The chord relations of the addition law of LawTup9 at affine points of the curve. -/
theorem chord9 (E : WCurve) (x1 y1 x2 y2 : Kt g)
    (h1 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y1) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x1) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y1))) (CRing.neg KR (CRing.mul KR (x1) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x1)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR)
    (h2 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y2) (y2)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x2) (y2)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y2))) (CRing.neg KR (CRing.mul KR (x2) (CRing.mul KR (x2) (x2))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x2) (x2))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x2)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR) :
    ∃ X Y Z : Kt g, X.1 = evalK g (tupX3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g] ∧
      Y.1 = evalK g (tupY3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g] ∧
      Z.1 = evalK g (tupZ3 E) [x1.1, y1.1, kone g, x2.1, y2.1, kone g] ∧
      CRing.mul KR X (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (y2) (CRing.neg KR (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)) (x2)) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1))))))) Z ∧
      CRing.mul KR Y (CRing.mul KR (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.add KR (x2) (CRing.neg KR (x1)))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.add KR (x2) (CRing.neg KR (x1))))) (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (y2) (CRing.neg KR (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (CRing.add KR (x2) (CRing.neg KR (x1)))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)) (x2)) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1))))))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.mul KR (y1) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.neg KR (CRing.mul KR (CRing.add KR (y2) (CRing.neg KR (y1))) (x1)))) (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1))))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (CRing.mul KR (CRing.mul KR (CRing.add KR (x2) (CRing.neg KR (x1))) (CRing.add KR (x2) (CRing.neg KR (x1)))) (CRing.add KR (x2) (CRing.neg KR (x1))))))) Z :=
  ⟨_, _, _, (evalX3 g n hg hg1 E x1 y1 x2 y2).symm, (evalY3 g n hg hg1 E x1 y1 x2 y2).symm,
    (evalZ3 g n hg hg1 E x1 y1 x2 y2).symm,
    onc KR _ _ _ _ _ _ (AddLaw9X.law_x KR x1 y1 x2 y2 (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)) (kofIntK g n hg hg1 (aρ E 4))) h1 h2,
    onc KR _ _ _ _ _ _ (AddLaw9Y.law_y KR x1 y1 x2 y2 (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)) (kofIntK g n hg hg1 (aρ E 4))) h1 h2⟩

end
end LawOn9

#print axioms LawOn9.onc
#print axioms LawOn9.chord9
