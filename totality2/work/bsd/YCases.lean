/-
  bsd/YCases.lean — BSD goal T39F-E1c-4 -3 and -4 (the case split of the affine, affine branch with equal x): two
  affine points (x, y1), (x, y2) of E over a number field K = Q[t]/(g) with the same x satisfy
    (y2 - y1) (y2 + y1 + a1 x + a3) = F(x, y2) - F(x, y1) = 0,
  so, K being a domain (bsd/KDom.dom), either y2 = y1 (the tangent branch) or y2 = -y1 - a1 x - a3 (the opposite
  point, bsd/Opp6.prop_opp). No decidable equality on Q is used.
    diff_id    F(x, y2) - F(x, y1) = (y2 - y1)(y2 + y1 + b0 x + b2), generic
    y_cases    the two branches
  Lean 4 core plus bsd/Z3Aff6, bsd/KDom, bsd/AffSplit. Proofs by hand.
-/
import bsd.Z3Aff6
import bsd.KDom
import bsd.AffSplit

namespace YCases
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt
  Z3Aff6

/-- **F(x, y2) - F(x, y1) factors.** -/
theorem diff_id {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x y1 y2 : R) :
    K.add (wF K b0 b1 b2 b3 b4 x y2) (K.neg (wF K b0 b1 b2 b3 b4 x y1))
      = K.mul (K.add y2 (K.neg y1)) (K.add (K.add (K.add y2 y1) (K.mul b0 x)) b2) := by
  unfold wF
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

/-- **Equal x: y2 = y1 or y2 = -y1 - a1 x - a3.** -/
theorem y_cases (hnf : NF g) (E : WCurve) (x y1 y2 : Kt g)
    (h1 : evalK g (eqE E) [x.1, y1.1, kone g] = []) (h2 : evalK g (eqE E) [x.1, y2.1, kone g] = []) :
    y2 = y1 ∨ y2 = CRing.add KR (CRing.add KR (CRing.neg KR y1)
      (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3)) := by
  have w1 := on_curve g n hg hg1 E x y1 h1
  have w2 := on_curve g n hg hg1 E x y2 h2
  have hp : CRing.mul KR (CRing.add KR y2 (CRing.neg KR y1))
      (CRing.add KR (CRing.add KR (CRing.add KR y2 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3)) = CRing.zero KR := by
    rw [← diff_id KR, w1, w2]
    lib_ring
  cases KDom.dom g n hg hg1 hnf _ _ hp with
  | inl h => exact Or.inl (AffSplit.eq_of_sub g n hg hg1 y1 y2 (Subtype.ext h))
  | inr h =>
    have hz : CRing.add KR (CRing.add KR (CRing.add KR y2 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3) = CRing.zero KR := Subtype.ext h
    refine Or.inr ?_
    calc y2 = CRing.add KR (CRing.add KR (CRing.add KR (CRing.add KR y2 y1) (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))
        (kofIntK g n hg hg1 E.a3)) (CRing.add KR (CRing.add KR (CRing.neg KR y1)
          (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))) := by
          lib_ring
      _ = CRing.add KR (CRing.zero KR) (CRing.add KR (CRing.add KR (CRing.neg KR y1)
          (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3))) := by
          rw [hz]
      _ = _ := by lib_ring

end

end YCases

#print axioms YCases.diff_id
#print axioms YCases.y_cases
