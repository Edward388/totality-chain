/-
  bsd/LawOn9T.lean — BSD goal T39F-E1c-1d (tangent case): at an affine point (x1, y1) of the curve
  (E1 = 0 in Q[t]/(g)), the addition law of LawTup9 at (P, P) satisfies the tangent relations X3 s^2 = Nx Z3 and
  Y3 s^3 = Ny Z3 (s = 2y1 + a1 x1 + a3), from AddLaw9TX.tan_x, AddLaw9TY.tan_y and the diagonal evaluations
  LawTup9D.evalX3d/Y3d/Z3d. Lean 4 core plus the chain. Proofs by hand.
-/
import bsd.LawTup9D
import bsd.AddLaw9TX
import bsd.AddLaw9TY

namespace LawOn9T
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr LawTup9

/-- If a - b = A e and e = 0 then a = b. -/
theorem onc1 {R : Type} (K : CRing R) (a b A e : R) (h : K.add a (K.neg b) = K.mul A e) (h1 : e = K.zero) : a = b := by
  rw [h1, mul_zero] at h
  calc a = K.add (K.add a (K.neg b)) b := by
          rw [K.add_assoc, K.add_comm (K.neg b) b, K.add_neg, add_zero']
    _ = K.add K.zero b := by rw [h]
    _ = b := K.zero_add b

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The tangent relations of the addition law of LawTup9 at an affine point of the curve. -/
theorem tan9 (E : WCurve) (x1 y1 : Kt g)
    (h1 : CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR (y1) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (x1) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (y1))) (CRing.neg KR (CRing.mul KR (x1) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR (x1) (x1))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 3))) (x1)))) (CRing.neg KR ((kofIntK g n hg hg1 (aρ E 4)))) = CRing.zero KR) :
    ∃ X Y Z : Kt g, X.1 = evalK g (tupX3 E) [x1.1, y1.1, kone g, x1.1, y1.1, kone g] ∧
      Y.1 = evalK g (tupY3 E) [x1.1, y1.1, kone g, x1.1, y1.1, kone g] ∧
      Z.1 = evalK g (tupZ3 E) [x1.1, y1.1, kone g, x1.1, y1.1, kone g] ∧
      CRing.mul KR X (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1))))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))))) (CRing.neg KR (CRing.mul KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR ((castZ KR (2))) (x1))) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))))))) Z ∧
      CRing.mul KR Y (CRing.mul KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))) = CRing.mul KR (CRing.add KR (CRing.add KR (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))))) (CRing.add KR (CRing.add KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1))))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))))) (CRing.neg KR (CRing.mul KR (CRing.add KR ((kofIntK g n hg hg1 (aρ E 1))) (CRing.mul KR ((castZ KR (2))) (x1))) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))))))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.mul KR (y1) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))) (CRing.neg KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (3))) (CRing.mul KR (x1) (x1))) (CRing.mul KR ((castZ KR (2))) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 1))) (x1)))) ((kofIntK g n hg hg1 (aρ E 3)))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (y1)))) (x1)))) (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))))))) (CRing.neg KR (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 2))) (CRing.mul KR (CRing.mul KR (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2))))) (CRing.add KR (CRing.add KR (CRing.mul KR ((castZ KR (2))) (y1)) (CRing.mul KR ((kofIntK g n hg hg1 (aρ E 0))) (x1))) ((kofIntK g n hg hg1 (aρ E 2)))))))) Z :=
  ⟨_, _, _, (LawTup9D.evalX3d g n hg hg1 E x1 y1).symm, (LawTup9D.evalY3d g n hg hg1 E x1 y1).symm,
    (LawTup9D.evalZ3d g n hg hg1 E x1 y1).symm,
    onc1 KR _ _ _ _ (AddLaw9TX.tan_x KR x1 y1 (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)) (kofIntK g n hg hg1 (aρ E 4))) h1,
    onc1 KR _ _ _ _ (AddLaw9TY.tan_y KR x1 y1 (kofIntK g n hg hg1 (aρ E 0)) (kofIntK g n hg hg1 (aρ E 1)) (kofIntK g n hg hg1 (aρ E 2)) (kofIntK g n hg hg1 (aρ E 3)) (kofIntK g n hg hg1 (aρ E 4))) h1⟩

end
end LawOn9T

#print axioms LawOn9T.onc1
#print axioms LawOn9T.tan9
