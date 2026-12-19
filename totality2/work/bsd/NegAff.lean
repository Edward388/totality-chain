/-
  bsd/NegAff.lean — BSD goal T39F-E1d-1 (the negative of an affine point is on the curve): over K = Q[t]/(g), if
  [x : u : 1] lies on E then so does [x : v : 1] with v = -u - a1 x - a3, the affine part of the inverse -P of
  the group law (wF(x, -y - b0 x - b2) = wF(x, y) over any commutative ring). Used for transitivity and freeness of
  the trivial torsor.
    wF_neg_g     the identity over any commutative ring
    neg_on       the statement
    neg_pt       [x : v : 1] is a point of E(K)
  Lean 4 core plus bsd/Z3Aff6, bsd/ChordPt. Proofs by hand.
-/
import bsd.Z3Aff6
import bsd.ChordPt

namespace NegAff
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr
  Z3Aff6

/-- **wF(x, -y - b0 x - b2) = wF(x, y)** (over any commutative ring). -/
theorem wF_neg_g {R : Type} (K : CRing R) (b0 b1 b2 b3 b4 x y : R) :
    wF K b0 b1 b2 b3 b4 x (K.add (K.add (K.neg y) (K.neg (K.mul b0 x))) (K.neg b2)) = wF K b0 b1 b2 b3 b4 x y := by
  unfold wF
  lib_ring

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem val_zero (z : Kt g) (hz : z = CRing.zero KR) : z.1 = [] := by
  rw [hz]
  rfl

/-- **The negative of an affine point of the curve is on the curve.** -/
theorem neg_on (E : WCurve) (x u : Kt g) (h : evalK g (eqE E) [x.1, u.1, kone g] = []) :
    evalK g (eqE E) [x.1, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)))
      (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g] = [] := by
  have e := eval_val g n hg hg1 (eqE E) [x, CRing.add KR (CRing.add KR (CRing.neg KR u)
    (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x))) (CRing.neg KR (kofIntK g n hg hg1 E.a3)), CRing.one KR]
  rw [eval_aff_g] at e
  rw [kofIntK_neg g n hg hg1 E.a2, kofIntK_neg g n hg hg1 E.a4, kofIntK_neg g n hg hg1 E.a6,
    kofIntK_neg g n hg hg1 1, kofIntK_one g n hg hg1] at e
  refine e.symm.trans (val_zero g n hg hg1 _ ?_)
  rw [← on_curve g n hg hg1 E x u h, ← wF_neg_g KR]
  unfold wF
  lib_ring

/-- **[x : -u - a1 x - a3 : 1] is a point of E(K).** -/
theorem neg_pt (hone : kone g ≠ []) (E : WCurve) (x u : Kt g) (h : evalK g (eqE E) [x.1, u.1, kone g] = []) :
    PtE g E [x.1, (CRing.add KR (CRing.add KR (CRing.neg KR u) (CRing.neg KR (CRing.mul KR (kofIntK g n hg hg1 E.a1) x)))
      (CRing.neg KR (kofIntK g n hg hg1 E.a3))).1, kone g] :=
  ChordPt.pt_aff g n hg hg1 hone E x _ (neg_on g n hg hg1 E x u h)

end

end NegAff

#print axioms NegAff.wF_neg_g
#print axioms NegAff.val_zero
#print axioms NegAff.neg_on
#print axioms NegAff.neg_pt
